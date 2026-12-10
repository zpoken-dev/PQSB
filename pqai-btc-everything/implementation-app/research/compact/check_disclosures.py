"""Recover the disclosed pool entries from the signed fixtures and recount every allowed ordering."""
from hashlib import new, sha256
from itertools import permutations
import json
from pathlib import Path
import sys

APP = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(APP))
from qsb2 import script
from qsb2.tx import parse_tx

DEPTHS = [118, 94, 90, 130, 90, 92, 109, 95, 124, 95, 102, 98, 120, 98, 100, 102, 104, 106, 107]
OP_ABS, OP_SUB = 0x90, 0x94
ABOVE = (2, 1, 2, 3, 2, 1, 0, 0)


def inspect_witness(stack):
    ops = list(script.parse(stack[-1]))
    assert len(stack) == 45 and all(code == 20 for code, _ in ops[:88])
    pool = [item[1:] for _, item in reversed(ops[:88])]
    assert len(set(pool)) == 88
    # Compare the selection depths in the actual on-chain script with the symbolic layout.
    split = next(i for i, (op, _) in enumerate(ops[88:], 88) if op == script.OP_2DROP)
    depths = [script.decode_num(item[1:]) for op, item in ops[88:split] if 1 <= op <= 2]
    assert depths == DEPTHS
    def fetch(depth, opcode):
        return script.num(depth) + bytes([opcode])
    def pin(numbers, join_ops, tag):
        return (b''.join(fetch(d, script.OP_ROLL) for d in numbers) + bytes(join_ops)
                + bytes([script.OP_ROLL]) + fetch(tag, script.OP_ROLL)
                + bytes([script.OP_RIPEMD160, script.OP_EQUALVERIFY]))
    def position(depth):
        return bytes([script.OP_ROLL]) + fetch(depth, script.OP_PICK) + bytes([script.OP_HASH160, script.OP_EQUALVERIFY])
    triple = [script.OP_3DUP, OP_SUB, OP_SUB]
    double = [script.OP_2DUP, OP_SUB, OP_ABS]
    expected = (pin([118, 94, 90], triple, 130) + position(90) + position(92)
                + pin([109, 95], double, 124) + position(95) + pin([102, 98], double, 120)
                + b''.join(position(d) for d in [98, 100, 102, 104])
                + fetch(106, script.OP_ROLL) + position(107))
    assert len(expected) == 100 and b''.join(item for _, item in ops[88:split]) == expected

    assert [op for op, _ in ops[split:split + 39]] == [script.OP_2DROP] * 38 + [script.OP_DROP]
    groups = list(reversed([stack[i:i + 5] for i in range(4, 44, 5)]))
    entries = [pool.index(new('ripemd160', sha256(group[2]).digest()).digest()) for group in groups]
    tags = [pool.index(new('ripemd160', tag).digest()) for tag in stack[1:4]]
    assert len(set(entries + tags)) == 11
    return entries, tags, [script.decode_num(group[4]) for group in groups]


def match(order, tags):
    # Simulate the eleven removals from the original pool, recording each rank before
    # removal. The witness indices add the live stack items above each commitment.
    pool = list(range(88))
    schedule = (tags[0], order[0], order[1], tags[1], order[2], tags[2], *order[3:])
    ranks = []
    for entry in schedule:
        rank = pool.index(entry)
        ranks.append(rank)
        pool.pop(rank)
    w = [ranks[j] + u for j, u in zip((1, 2, 4, 6, 7, 8, 9, 10), ABOVE)]
    if (ranks[0] == w[6] - w[1] + w[0] - 3 and ranks[3] == abs(w[5] - w[2]) - 3
            and ranks[5] == abs(w[4] - w[3]) - 4):
        return w
    return None


def audit(case):
    entries, tags, witness_numbers = inspect_witness(parse_tx(bytes.fromhex(case['transaction_hex'])).inputs[0].witness)
    assert match(entries, tags) == witness_numbers
    allowed = sum(match(order, aim) is not None
                  for order in permutations(entries) for aim in permutations(tags))
    assert allowed == 1, f'{case["name"]}: {allowed} arrangements'
    return dict(case=case['name'], entries=entries, tags=tags, witness_numbers=witness_numbers, arrangements=allowed)


if __name__ == '__main__':
    cases = json.loads((APP / 'docs/transaction-size-vectors.json').read_text())['cases']
    for case in cases:
        if case['name'].startswith('segwit-80-pool-88'):
            print(json.dumps(audit(case)))
