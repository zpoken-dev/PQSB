"""Verify the compact profiles, signed regtest fixtures, and serialized size ceilings."""
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qsb2 import cli, legacy_four, model, p2wsh, p2wsh_pins, p2wsh_tags
from qsb2.tx import parse_tx, segwit_address

P2WPKH = b'\x00\x14' + bytes(20)


class TransactionSizes(unittest.TestCase):
    def test_segwit_profiles(self):
        for profile, entries, ceiling in [('standard', 113, 4472), ('compact-88', 88, 3928)]:
            with self.subTest(profile=profile):
                lock = p2wsh_tags.TagLock.level(80, profile=profile)
                restored = p2wsh_tags.from_json(p2wsh_tags.to_json(lock, 'regtest'))
                self.assertEqual(restored.script, lock.script)
                self.assertEqual(restored.n, entries)
                self.assertEqual(restored.D, (56,) + (59,) * 7)
                sizes = restored.spend_sizes(P2WPKH)
                self.assertEqual(sizes['raw_bytes'], ceiling)
                self.assertEqual(restored.spend_vsize(P2WPKH), sizes['vbytes'])
                for count, extra in [(28, 27 * 31), (252, 251 * 31), (253, 252 * 31 + 2)]:
                    many = restored.spend_sizes([P2WPKH] * count)
                    self.assertEqual(many['raw_bytes'], sizes['raw_bytes'] + extra)
                    self.assertEqual(many['weight'], sizes['weight'] + 4 * extra)
                    self.assertEqual(many['vbytes'], sizes['vbytes'] + extra)
        with self.assertRaises(ValueError):
            p2wsh_tags.TagLock.level(85, profile='compact-88')

    def test_opening_estimate_is_independent_of_entry_order(self):
        for lock in [p2wsh.Lock.generate(), p2wsh_pins.PinLock.level(80),
                     p2wsh_tags.TagLock.level(80, profile='compact-88')]:
            before = lock.spend_sizes(P2WPKH)
            # Put a shorter opening first while leaving the longest eligible opening in the pool.
            lock.openings[0] = lock.openings[0][:-1]
            self.assertEqual(lock.spend_sizes(P2WPKH), before)

    def test_legacy_profiles(self):
        for profile, entries, lengths in [('standard', 206, (30, 37, 40, 43)),
                                          ('compact-157', 157, (18, 20, 21, 21)),
                                          ('compact-110', 110, (13, 13, 14, 14))]:
            with self.subTest(profile=profile):
                lock = legacy_four.Lock.level(124, profile=profile)
                restored = legacy_four.from_json(legacy_four.to_json(lock, 'regtest'))
                self.assertEqual(restored.script, lock.script)
                self.assertEqual((restored.K, restored.Ns), (entries, lengths))
        with self.assertRaises(ValueError):
            legacy_four.Lock.level(116, profile='compact-110')

    def test_budget_refusal_preserves_vault_before_search(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'lock.json'
            cli.main(['p2wsh', 'new', str(path), '--network', 'regtest', '--profile', 'compact-88'])
            original = path.read_bytes()
            args = ['p2wsh', 'spend', str(path), '--outpoint', '11' * 32 + ':0',
                    '--amount', '100000', '--fee', '2000', '--to', segwit_address('regtest', 0, bytes(20))]
            with patch.object(cli, 'p2wsh_build_spend', side_effect=AssertionError('solver entered')):
                with self.assertRaisesRegex(SystemExit, '3928 bytes exceeds'):
                    cli.main(args + ['--max-bytes', '3927'])
            self.assertEqual(path.read_bytes(), original)
            self.assertFalse(path.with_suffix('.spend.hex').exists())

    def test_saved_transactions(self):
        cases = json.loads((ROOT / 'docs/transaction-size-vectors.json').read_text())['cases']
        for case in cases:
            with self.subTest(case=case['name']):
                raw = bytes.fromhex(case['transaction_hex'])
                tx = parse_tx(raw)
                previous = parse_tx(bytes.fromhex(case['previous_tx_hex']))
                self.assertEqual(tx.serialize(), raw)
                self.assertEqual(tx.txid(), case['txid'])
                self.assertEqual((tx.inputs[0].txid, tx.inputs[0].vout), (previous.txid(), case['previous_vout']))
                self.assertEqual((len(raw), tx.weight(), tx.vsize(), len(tx.outputs)),
                                 (case['size_bytes'], case['weight'], case['vsize'], case['outputs']))
                if case['name'].startswith('segwit-'):
                    amount, script = previous.outputs[case['previous_vout']]
                    stack = tx.inputs[0].witness
                    self.assertEqual(script, b'\x00\x20' + hashlib.sha256(stack[-1]).digest())
                    self.assertTrue(model.run(stack[-1], stack[:-1], tx, 0, amount, legacy=False)[0])
                    self.assertFalse(model.p2wsh_relay_rules(stack))


if __name__ == '__main__':
    unittest.main()
