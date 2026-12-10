"""Measure and mine one full-difficulty compact Legacy funding and spending pair on regtest."""
import argparse
import json
import sys
import time
from pathlib import Path

APP = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(APP))
from qsb2 import check, cli, legacy_four, model
from qsb2.tx import Input, Tx, parse_tx


def mine(node, raw):
    txid = parse_tx(bytes.fromhex(raw)).txid()
    block = node.call('generateblock', node.addr, [raw])['hash']
    if txid not in node.call('getblock', block)['tx']:
        raise RuntimeError(f'{txid} missing from mined block')
    return block


def run(node, profile, solver):
    lock = legacy_four.Lock.level(124, profile=profile)
    address = node.call('getnewaddress', '', 'bech32')
    source_id = node.call('sendtoaddress', address, 0.0203)
    source = parse_tx(bytes.fromhex(node.call('gettransaction', source_id)['hex']))
    source_vout = source.outputs.index((2_030_000, node.spk(address)))
    node.call('generatetoaddress', 1, node.addr)
    funding = Tx()
    funding.inputs = [Input(source_id, source_vout, 0xfffffffd)]
    funding.outputs = [(2_000_000, lock.script)]
    signed = node.call('signrawtransactionwithwallet', funding.serialize().hex())
    if not signed['complete']:
        raise RuntimeError('funding signature missing')
    fund_hex = signed['hex']
    funding = parse_tx(bytes.fromhex(fund_hex))
    funding_policy = node.call('testmempoolaccept', [fund_hex])[0]
    funding_block = mine(node, fund_hex)
    print(f'{profile}: funded {funding.txid()}:0, {len(fund_hex)//2} bytes', flush=True)
    outputs = [(1_980_000, node.spk(node.call('getnewaddress', '', 'bech32')))]
    start = time.monotonic()
    tx, _ = cli.legacy_build_spend(lock, (funding.txid(), 0), outputs, how=solver)
    seconds = time.monotonic() - start
    raw = tx.serialize().hex()
    good, reason, _ = model.run(lock.script, cli._scriptsig_stack(tx), tx, 0)
    if not good or check.consensus(raw, fund_hex, 0) is not True:
        raise RuntimeError(f'Legacy spend validation failed: {reason}')
    spend_policy = node.call('testmempoolaccept', [raw])[0]
    spend_block = mine(node, raw)
    return dict(profile=profile, seconds=seconds, figures=tx.search_figures, funding_hex=fund_hex,
                spending_hex=raw, funding_bytes=len(fund_hex)//2, spending_bytes=len(raw)//2,
                funding_vbytes=funding.vsize(), spending_vbytes=tx.vsize(), funding_block=funding_block,
                spending_block=spend_block, funding_policy=funding_policy, spending_policy=spend_policy)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--profile', choices=('compact-157', 'compact-110'), required=True)
    p.add_argument('--solver', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--rpc-port', type=int, default=18771)
    args = p.parse_args()
    check.require_verifier()
    node = check.Node(args.rpc_port, ('-acceptnonstdtxn=0', '-networkactive=0'))
    try:
        result = run(node, args.profile, str(args.solver.resolve()))
        with args.output.open('x') as out:
            json.dump(result, out, indent=2)
            out.write('\n')
        print(f'{args.profile}: {result["funding_bytes"]} + {result["spending_bytes"]} raw bytes')
    finally:
        node.stop()
