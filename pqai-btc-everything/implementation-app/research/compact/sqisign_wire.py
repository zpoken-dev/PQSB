"""Off-chain, single-input wire experiment with the SQIsign nist-v3 reference library.

This script uses a synthetic previous transaction. It creates no wallet address and has no
node or broadcast path. The witness program and verification rule are research conventions.
"""
import argparse
import ctypes
import hashlib
import json
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from qsb2.tx import Input, Tx, parse_tx, varint

DOMAIN = hashlib.sha256(b'PQSB/research/regtest/sqisign-p324_3/all/v1').digest()
PIN = '6d017708db403bf83977fa70770fc4f7f9e9ff21'


def digest(tx, prev):
    if len(tx.inputs) != 1 or tx.inputs[0].txid != prev.txid() or tx.inputs[0].script_sig:
        raise ValueError('prototype requires one native input spending the supplied prevout')
    amount, script = prev.outputs[tx.inputs[0].vout]
    return hashlib.sha256(DOMAIN * 2 + struct.pack('<Q', amount) + varint(len(script)) + script
                          + tx.serialize(witness=False)).digest()


def program(pk):
    return b'\x60\x20' + hashlib.sha256(pk).digest()


def function(lib, name, types):
    fn = getattr(lib, 'sqisign_p324_3_ref_crypto_sign_' + name)
    fn.argtypes, fn.restype = types, ctypes.c_int
    return fn


def valid(lib, tx, previous):
    if len(tx.inputs) != 1 or len(tx.inputs[0].witness) != 2 or tx.inputs[0].vout >= len(previous.outputs):
        return False
    key, signature = tx.inputs[0].witness
    if len(key) != 83 or len(signature) != 200 or program(key) != previous.outputs[tx.inputs[0].vout][1]:
        return False
    verify = function(lib, 'verify', [ctypes.c_char_p, ctypes.c_ulonglong, ctypes.c_char_p,
                                      ctypes.c_ulonglong, ctypes.c_char_p])
    message = digest(tx, previous)
    return verify(signature, len(signature), message, len(message), key) == 0


def experiment(lib):
    ptr, size = ctypes.c_char_p, ctypes.c_ulonglong
    keypair = function(lib, 'keypair', [ptr, ptr])
    sign = function(lib, 'signature', [ptr, ctypes.POINTER(size), ptr, size, ptr])
    pk, sk, sig = (ctypes.create_string_buffer(n) for n in (83, 270, 200))
    if keypair(pk, sk) != 0:
        raise RuntimeError('key generation failed')
    previous = Tx()
    previous.inputs = [Input('11' * 32, 0)]
    previous.outputs = [(100_000, program(pk.raw))]
    spend = Tx()
    spend.inputs = [Input(previous.txid(), 0, 0xfffffffd)]
    spend.outputs = [(98_000, b'\x00\x14' + bytes.fromhex('22' * 20))]
    msg = digest(spend, previous)
    length = size()
    try:
        if sign(sig, ctypes.byref(length), msg, len(msg), sk) != 0 or length.value != len(sig):
            raise RuntimeError('signing failed')
    finally:
        ctypes.memset(sk, 0, len(sk))
    spend.inputs[0].witness = [pk.raw, sig.raw]
    decoded = parse_tx(spend.serialize())
    if not valid(lib, decoded, previous):
        raise RuntimeError('round-trip verification failed')
    decoded.outputs[0] = (97_999, decoded.outputs[0][1])
    if valid(lib, decoded, previous):
        raise RuntimeError('signature did not bind the payout')
    return dict(construction='off-chain research witness, synthetic prevout', sqisign_commit=PIN,
                public_key_bytes=len(pk), signature_bytes=len(sig), previous_hex=previous.serialize().hex(),
                transaction_hex=spend.serialize().hex(), raw_bytes=len(spend.serialize()),
                stripped_bytes=len(spend.serialize(False)), weight=spend.weight(), vbytes=spend.vsize())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('library', type=Path, help='nist-v3 ref build, libsqisign_p324_3_nistapi')
    parser.add_argument('--verify', type=Path, help='replay a public JSON vector')
    args = parser.parse_args()
    library = ctypes.CDLL(str(args.library.resolve()))
    if args.verify:
        vector = json.loads(args.verify.read_text())
        previous = parse_tx(bytes.fromhex(vector['previous_hex']))
        tx = parse_tx(bytes.fromhex(vector['transaction_hex']))
        if not valid(library, tx, previous):
            raise SystemExit('signature verification failed')
        print(f'{len(tx.serialize())} raw bytes, {tx.weight()} WU, {tx.vsize()} vB, signature verified')
    else:
        print(json.dumps(experiment(library), indent=2))
