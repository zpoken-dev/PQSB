# Compact transaction validation

## Current Bitcoin rules

Thirty consecutive, newly generated level-80 `compact-88` vaults each funded one input and paid one P2WPKH output on an isolated Bitcoin Core 32.1 regtest chain. Each spend passed the wallet’s Script model, the separately built Bitcoin consensus library, standard mempool policy, and block inclusion. The wallet enforced a 3,928-byte ceiling before signing. [All 30 observations](../research/compact/m1-signing.json) · [Benchmark runner](../research/compact/bench_segwit.py)

| Apple M1, ARM SHA CPU solver | Result |
|---|---:|
| Successful spends / fresh vaults | 30 / 30 |
| Median end-to-end signing time | 25.985 s |
| p95, nearest rank (29th observation) | 138.422 s |
| Fastest / slowest | 1.808 s / 170.175 s |
| Signed raw bytes | 3,926–3,927 |
| Signed weight / fee size | 4,172–4,173 WU / 1,043–1,044 vB |

Time starts when the spending CLI is called and includes reading the funded vault, nonce search, witness construction, model and library checks, and publication of the signed file. Funding and block generation are outside the timer. The samples ran sequentially. A Legacy GPU trial and dependency downloads overlapped part of the run. Search time varies with the randomly generated vault. Other CPUs and GPUs need their own latency measurements. [Benchmark method and data](../research/compact/m1-signing.json)

### Disclosures and arrangement counts

An independent enumeration reads the two signed compact fixtures directly. It recovers the eight openings and three tags from the actual witness, checks the script’s fixed depths and odd-pool cleanup, and tries all 8! × 3! = 241,920 possible orderings per disclosure. Each fixture admits exactly one arrangement. Both recovered witness-number lists match the serialized transaction. This checks the cap that appears in the conditional security bound for these disclosures. [Enumeration](../research/compact/check_disclosures.py) · [Signed fixtures](transaction-size-vectors.json)

### Machine-checked layout and conditional bound

The pinned Lean 4.36.0 toolchain built the entire `pqsb-lean` library, including the original 113-entry model and the new 88-entry instance. The compact theorems check all 19 fixed selection depths, the stack shape at 11 variable rolls, the residual ECDSA stack, 189 counted operations, the 2,142-byte locking script, and the one-output size arithmetic. Each of the two published disclosures has a Lean certificate for its witness numbers and exactly one arrangement. Under the upstream curve and digest model, the cap-one instance gives a per-trial probability below 2^−79.999. The checked declarations depend only on ordinary Lean axioms, with no admitted proof. [Compact certificates](../../../pqsb-lean/PQSB/Compact88.lean) · [Shared symbolic interpreter](../../../pqsb-lean/PQSB/MultiPins113.lean)

The symbolic interpreter assumes the digest checks and the upstream exclusion of out-of-pool selections described in the paper. It does not interpret arbitrary Bitcoin Script or prove SHA-256, secp256k1, Bitcoin Core, or the wallet implementation sound. The Python check matches the 100 selection-code bytes and cleanup instructions of both real witnesses against the modeled layout. Independent cryptographic review remains a release gate for changing the default. To reproduce the formal check, run `lake exe cache get` and `lake build` inside `pqsb-lean` with its pinned toolchain. [Scope of the upstream proof](../../../pqsb-lean/PQSB/MultiPins113.lean) · [Witness checks](../research/compact/check_disclosures.py)

## A smaller standalone payment with a different verifier

A research prototype signed and verified a synthetic one-input payment with the **round-three SQIsign Level I** parameter set. The 83-byte public key and 200-byte signature occupy two witness items. A separate replay of the saved bytes passed the reference verifier. Changing the payout by one satoshi invalidated the signature. Bitcoin would need a consensus rule to enforce this verifier. The example uses a synthetic prevout, never funds a witness address, and has no broadcast path. [Signed off-chain vector](../research/compact/sqisign-wire.json) · [Pinned reference implementation and encoded sizes](https://github.com/SQISign/the-sqisign/blob/6d017708db403bf83977fa70770fc4f7f9e9ff21/src/nistapi/p324_3/api.h)

| One input paying one P2WPKH output | Raw bytes | Weight | Fee size |
|---|---:|---:|---:|
| Ordinary P2WPKH, signed regtest fixture | 191 | 437 WU | 110 vB |
| Compact PQSB, signed regtest fixture | 3,926 | 4,172 WU | 1,043 vB |
| SQIsign, signed off-chain prototype | 370 | 616 WU | 154 vB |
| ML-DSA-44, same proposed two-item format, calculated | 3,823 | 4,069 WU | 1,018 vB |

The SQIsign serialization has 82 base bytes plus 288 witness bytes. Those 288 consist of the two-byte marker and flag, a one-byte item count, two one-byte length fields, the 83-byte key and the 200-byte signature. At the same sat/vB rate, this shape is 44 vB above the ordinary fixture. A 110-vB budget permits at most 112 witness bytes at an 82-byte base. Even putting the verification key in the funding output would leave the 200-byte signature over budget. ML-DSA-44 uses a 1,312-byte public key and 2,420-byte signature, each requiring a three-byte length field. [Bitcoin weight rules](https://bips.dev/141/) · [FIPS 204, Table 2](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.204.pdf)

The experimental prevout commits to SHA-256 of a freshly generated public key. Once the key is revealed, security would rely on SQIsign’s signature assumptions, parameter selection, implementation, and byte encoding. The prototype signs a domain-separated digest of the spent amount, previous script, and full stripped transaction. It defines only the one-input, all-outputs case. A Bitcoin proposal would need consensus test vectors, a reviewed sighash specification, resource limits for verification, independent cryptanalysis and an activation process. SQIsign is a NIST third-round candidate. BIP 360 discusses protection against long exposure and the separate need for post-quantum signatures against short exposure. [NIST evaluation](https://csrc.nist.gov/pubs/ir/8610/final) · [BIP 360](https://bips.dev/360/)

### Reproduce

From `pqai-btc-everything/implementation-app`, run the first two commands below after building the repository solver and the independent verifier (`cargo build --release --locked` in `verifier`). Set `BITCOIN_BIN` to the directory containing `bitcoind`. The timing run writes one observation per successful spend to a new file.

```sh
python3 research/compact/check_disclosures.py
python3 research/compact/bench_segwit.py --solver solver/search_armsha_cpu --output samples.jsonl
```

Build the experimental signature library from the pinned third-round submission. On Linux the library suffix is `.so`. Supplying `--verify` replays the saved fixture. Omitting it generates a fresh, locally signed fixture and checks that the signature binds the payment amount.

```sh
git clone https://github.com/SQISign/the-sqisign.git sqisign
git -C sqisign checkout --detach 6d017708db403bf83977fa70770fc4f7f9e9ff21
cmake -S sqisign -B sqi-build -DCMAKE_BUILD_TYPE=Release -DSQISIGN_BUILD_TYPE=ref -DBUILD_SHARED_LIBS=ON
cmake --build sqi-build --target sqisign_p324_3_nistapi
python3 research/compact/sqisign_wire.py sqi-build/src/libsqisign_p324_3_nistapi.dylib --verify research/compact/sqisign-wire.json
```
