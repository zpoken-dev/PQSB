"""Pay 28 P2WPKH recipients with one compact-88 vault on two standard-policy regtest nodes.

Set BITCOIN_BIN to the Core binary directory. Run python3 tests/compact_relay.py --solver PATH.
The test uses fresh keys and full signing difficulty. All transactions and blocks stay on regtest.
"""
import argparse
import hashlib
import json
import socket
import sys
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from qsb2 import check, cli, p2wsh_tags
from qsb2.tx import parse_tx


def wait_for(predicate, description):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        if predicate():
            return
        time.sleep(0.2)
    raise RuntimeError(f'timed out waiting for {description}')


def free_ports(count):
    with ExitStack() as stack:
        ports = []
        for _ in range(count):
            sock = stack.enter_context(socket.socket())
            sock.bind(('127.0.0.1', 0))
            ports.append(sock.getsockname()[1])
        return ports


def expect_refusal(args, message):
    try:
        cli.main(args)
    except SystemExit as exc:
        if message in str(exc):
            return
        raise
    raise AssertionError(f'expected wallet refusal containing {message!r}')


def test_batch(solver):
    port1, port2, peer_port = free_ports(3)
    policy = ('-connect=0', '-acceptnonstdtxn=0', '-dnsseed=0')
    with ExitStack() as cleanup:
        directory = Path(cleanup.enter_context(tempfile.TemporaryDirectory()))
        first = check.Node(port1, (*policy, '-listen=1', f'-bind=127.0.0.1:{peer_port}'))
        cleanup.callback(first.stop)
        second = check.Node(port2, policy)
        cleanup.callback(second.stop)
        first.call('generatetoaddress', 4, first.addr)
        second.call('addnode', f'127.0.0.1:{peer_port}', 'onetry')
        def synchronized():
            return first.call('getbestblockhash') == second.call('getbestblockhash')
        wait_for(synchronized, 'initial synchronization')

        vault = directory / 'batch.json'
        cli.main(['p2wsh', 'new', str(vault), '--network', 'regtest', '--level', '80', '--profile', 'compact-88'])
        lock = p2wsh_tags.from_json(json.loads(vault.read_text()))
        funding_id = first.call('sendtoaddress', cli.p2wsh_address('regtest', lock.script), 0.001)
        funding_hex = first.call('gettransaction', funding_id)['hex']
        funding_file = directory / 'fund.hex'
        funding_file.write_text(funding_hex)
        script = b'\x00\x20' + hashlib.sha256(lock.script).digest()
        funding = parse_tx(bytes.fromhex(funding_hex))
        vout = next(i for i, out in enumerate(funding.outputs) if out == (100_000, script))
        first.call('generatetoaddress', 1, first.addr)
        wait_for(synchronized, 'both nodes to validate funding')

        args = ['p2wsh', 'spend', str(vault), '--outpoint', f'{funding_id}:{vout}', '--amount', '100000',
                '--fee', '4000', '--solver', solver, '--funding', str(funding_file)]
        for i in range(28):
            address = first.call('getnewaddress', '', 'bech32')
            args.extend(['--to', address + (':3000' if i < 27 else '')])
        expect_refusal(args + ['--max-bytes', '4764'], '4765 bytes exceeds')
        cli.main(args + ['--max-bytes', '4765'])
        expect_refusal(args, 'already has a spend')

        raw = vault.with_suffix('.spend.hex').read_text().strip()
        tx = parse_tx(bytes.fromhex(raw))
        assert [value for value, _ in tx.outputs] == [3000] * 27 + [15000]
        for node in (first, second):
            result = node.call('testmempoolaccept', [raw])[0]
            assert result['allowed'], result
        txid = first.call('sendrawtransaction', raw)
        wait_for(lambda: txid in second.call('getrawmempool'), 'relay to the second mempool')
        block = first.call('generatetoaddress', 1, first.addr)[0]
        wait_for(synchronized, 'confirmation of the relayed spend')
        assert txid in second.call('getblock', block)['tx']
        print(f'{txid} relayed and mined: {len(tx.serialize())} raw bytes, {tx.weight()} WU, {tx.vsize()} vB')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', required=True, help='path to the compiled PQSB solver')
    test_batch(parser.parse_args().solver)
