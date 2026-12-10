"""Time consecutive fresh full-difficulty compact vault spends, validated and mined on regtest."""
import argparse
import hashlib
import json
import math
import statistics
import sys
import tempfile
import time
from pathlib import Path

APP = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(APP))
from qsb2 import check, cli, p2wsh_tags
from qsb2.tx import parse_tx


def run_one(node, solver, temp):
    vault = temp / 'vault.json'
    cli.main(['p2wsh', 'new', str(vault), '--network', 'regtest', '--profile', 'compact-88'])
    lock = p2wsh_tags.from_json(json.loads(vault.read_text()))
    fund_id = node.call('sendtoaddress', cli.p2wsh_address('regtest', lock.script), 0.001)
    fund_hex = node.call('gettransaction', fund_id)['hex']
    funding = parse_tx(bytes.fromhex(fund_hex))
    spk = b'\x00\x20' + hashlib.sha256(lock.script).digest()
    vout = next(i for i, out in enumerate(funding.outputs) if out == (100_000, spk))
    fund_file = temp / 'fund.hex'
    fund_file.write_text(fund_hex)
    node.call('generatetoaddress', 1, node.addr)
    args = ['p2wsh', 'spend', str(vault), '--amount', '100000', '--fee', '2000',
            '--to', node.call('getnewaddress', '', 'bech32'), '--outpoint', f'{fund_id}:{vout}',
            '--funding', str(fund_file), '--solver', solver, '--max-bytes', '3928']
    start = time.monotonic()
    cli.main(args)
    elapsed = time.monotonic() - start
    raw = vault.with_suffix('.spend.hex').read_text().strip()
    tx = parse_tx(bytes.fromhex(raw))
    result = node.call('testmempoolaccept', [raw])[0]
    if not result['allowed'] or tx.vsize() > 1044 or len(raw) // 2 > 3928:
        raise RuntimeError(f'size or relay gate failed: {result}')
    if check.consensus(raw, fund_hex, vout) is not True:
        raise RuntimeError('consensus verifier refused the spend')
    txid = node.call('sendrawtransaction', raw)
    block = node.call('generatetoaddress', 1, node.addr)[0]
    if txid not in node.call('getblock', block)['tx']:
        raise RuntimeError('transaction missing from block')
    return dict(txid=txid, seconds=round(elapsed, 6), raw_bytes=len(raw) // 2, vbytes=tx.vsize(),
                weight=tx.weight(), block=block)


def run(args):
    check.require_verifier()
    node = check.Node(args.rpc_port, ('-acceptnonstdtxn=0', '-networkactive=0'))
    samples = []
    try:
        # Keep each completed result if a later run is interrupted.
        with args.output.open('x') as out:
            for i in range(args.count):
                with tempfile.TemporaryDirectory() as directory:
                    row = run_one(node, str(args.solver.resolve()), Path(directory))
                row['sample'] = i + 1
                print(json.dumps(row), file=out, flush=True)
                samples.append(row['seconds'])
                print(f'Sample {i + 1}/{args.count}: {row["seconds"]:.3f}s', flush=True)
    finally:
        node.stop()
    print(f'Median {statistics.median(samples):.3f}s; nearest-rank p95 '
          f'{sorted(samples)[math.ceil(.95 * len(samples)) - 1]:.3f}s')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--solver', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--rpc-port', type=int, default=18770)
    p.add_argument('--count', type=int, default=30)
    args = p.parse_args()
    if args.count < 1:
        p.error('--count must be positive')
    run(args)
