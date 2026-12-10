# PQSB transaction size and optimization plan

9 December 2026 · EspressoSystems/PQSB at [3580b12](https://github.com/EspressoSystems/PQSB/tree/3580b122962cca4089b92ae11cbd0ab1791682c5)

**The compact SegWit profile spent one funded vault in 3,926 raw bytes (1,043 vB).** Stock used 4,471 bytes (1,180 vB) for the same payment shape. The compact profile also paid 28 recipients in one 4,764-byte transaction. Two Bitcoin Core 32.1 nodes accepted it under standard policy, the second received the broadcast from its peer, and both validated the block. The published raw transactions allow independent decoding. [Signed vectors](transaction-size-vectors.json)

## Use the fork

From `pqai-btc-everything/implementation-app`, run the profile and size tests with Python 3. The second command creates a new, unfunded regtest vault.

```sh
python3 tests/transaction_sizes.py
python3 -m qsb2 p2wsh new compact.json --network regtest --level 80 --profile compact-88
```

For a funded vault, `p2wsh spend` accepts repeated `--to ADDRESS:SATS` options. One bare `--to ADDRESS` can receive the balance after the fee. Add `--max-bytes 7699` for a strict sub-7,700 limit. The wallet checks a conservative serialized ceiling before starting the solver and checks the signed transaction before recording the spend. On regtest the compact batch passed a 4,765-byte budget, while a 4,764-byte budget stopped before signing. An estimate can exceed the eventual transaction by a byte. A recorded spend continues to prevent a second signature. [Spending CLI](../qsb2/cli.py) · [Batching contribution](https://github.com/zpoken-dev/PQSB/pull/1)

## What goes on chain

All rows below are signed transactions. Each spend has one input, one P2WPKH payment output per recipient, and no change. “Level” is the authors’ approximate **classical in-flight forgery target**. It describes a different property from protection before spending or the cost of a quantum search. The 88-commitment experiment uses the stock level-80 lengths and cap. Its security argument needs review for the changed script. [Security assumptions](security.md)

| Transaction | Source | Raw bytes | Weight units | Fee size (vB) |
|---|---|---:|---:|---:|
| Ordinary P2WPKH payment, one recipient | Local regtest | 191 | 437 | 110 |
| Stock SegWit level 80, 113 commitments | Local regtest | 4,471 | 4,717 | 1,180 |
| Experimental SegWit, 88 commitments, same lengths | Local regtest | 3,926 | 4,172 | 1,043 |
| Stock SegWit level 80, 28 recipients | Local regtest | 5,308 | 8,065 | 2,017 |
| Compact SegWit level 80, 28 recipients | Two-node regtest | 4,764 | 7,521 | 1,881 |
| Ordinary P2WPKH, 28 recipients | Local regtest | 1,028 | 3,785 | 947 |
| Earlier SegWit level 80, without tags | Upstream mainnet fixture | 4,272 | 4,518 | 1,130 |
| Earlier SegWit level 88, with pins | Upstream mainnet fixture | 3,992 | 4,238 | 1,060 |
| Legacy level 124 spend | Upstream mainnet fixture | 1,749 | 6,996 | 1,749 |

Bitcoin Core 32.1 accepted all six local payments into the mempool with standardness enforced and mined them on an isolated regtest chain. Size counts use binary serialization, including the witness. Weight is three times the stripped size plus the full size. Fee size rounds weight divided by four up to a whole vB. The one-recipient transactions above have 82 stripped bytes except for the non-witness Legacy spend. P2WPKH is an ordinary payout destination. To keep the payment in PQSB, use a fresh P2WSH vault for each recipient or change output and budget 12 extra base bytes and 12 vB per replacement, before any signature-length variation. [Raw test vectors](transaction-size-vectors.json) · [Earlier level-80 spend](../../implementation-main/mainnet/p2wsh-80-spend.hex) · [Other mainnet fixtures](../mainnet) · [BIP 141](https://bips.dev/141/)

The compact batch averaged **170.1 raw bytes and 67.2 vB per payment**. Stock averaged 189.6 raw bytes and 72.0 vB. The ordinary 28-output batch averaged 36.7 raw bytes and 33.8 vB. Each batch spent one input with 28 P2WPKH payouts. The compact and ordinary transactions paid the same 27 × 3,000 sats plus 15,000 sats, with a 4,000-sat fee. At a common sat/vB rate, the compact spend costs about 1.99× the ordinary batch. Funding adds another 165 vB for the measured compact batch, bringing funding plus spending to 5,010 raw bytes and 2,046 vB (73.1 vB per recipient). Funding size varies with the wallet's choice of inputs and change. [Signed transactions and their funding transactions](transaction-size-vectors.json)

## The cost of a single SegWit spend

In the 4,471-byte stock spend, 2,686 bytes are the revealed witness script. Of those, 2,373 bytes are 113 commitments at 21 bytes each, including the push instruction. The other 313 bytes encode the selection logic, cleanup, signature checks and final key. Outside the script there are 1,703 bytes for witness data and framing, plus the 82-byte base. This explains why optimizing the nonce search alone saves zero serialized bytes. [Script construction and witness assembly](../qsb2/p2wsh_tags.py) · [Transaction serializer](../qsb2/tx.py)

The eight positions alone carry sixteen 33-byte compressed public keys and 469 bytes of short signatures. Those fields total **997 bytes** before openings, tags, script, indices or transaction overhead. With the 82-byte base, those fields alone already imply at least 332 vB. A 191-byte, 110-vB single payment therefore requires a different verification construction. This is a lower bound for this eight-position layout. [Witness assembly](../qsb2/p2wsh_tags.py) · [Signature and public-key encoding](../qsb2/predicate.py)

### Commitment pool experiments

The experiment varies only pool size in the stock eight-position layout, keeping the three groups, schedule `AllBlCllllf`, joins `422`, cap of one, and lengths of 56 followed by seven 59s. The size ceilings below serialize a conservative 73-byte final signature, maximum 60-byte openings and full index widths. Signer work uses the repository counter with 8,000 draws per pool, seed 42, followed by `TagLock.owner_tries(kept)`. These estimates include draws discarded by the tag filter. [Parameter and work formulas](../qsb2/p2wsh_tags.py) · [Sampling code](../research/tagfirst/count.cc)

| Commitments | Script bytes | Counted ops | Raw ceiling | vB ceiling | Draws kept at cap one | Expected signer trials |
|---:|---:|---:|---:|---:|---:|---:|
| 113 (stock) | 2,686 | 201 | 4,472 | 1,180 | 2,579 / 8,000 | 2^27.48 |
| 88 | 2,142 | 189 | 3,928 | 1,044 | 1,818 / 8,000 | 2^30.98 |
| 64 | 1,625 | 177 | 3,411 | 915 | 841 / 8,000 | 2^35.95 |
| 48 | 1,281 | 169 | 3,067 | 829 | 306 / 8,000 | 2^40.96 |
| 32 | 937 | 161 | 2,723 | 743 | 44 / 8,000 | 2^48.93 |

The 88-entry spend saved **545 raw bytes and 137 vB** in the signed examples. Expected signing work rose about 11×. The 64-entry candidate buys another 129 vB against the modeled ceilings and costs about 31× more trials than 88. Only the 113- and 88-entry rows have signed full-length spends in this experiment. Smaller pools retain the same numerical in-flight formula at cap one, but change stack depths and commitment selection. The upstream 113-entry model and a passing transaction do not establish soundness of the smaller scripts. The stock nine-position level-85 layout is also worth benchmarking as a ready-made alternative at about 1,065 vB and 2^32.90 expected trials. [Upstream profile comparisons and proof coverage](tags.md)

## When 124-bit Legacy funding must fit

Legacy publishes its entire locking script in the funding output. All three profiles below use four length-56 gates and three four-opening subsets. Each signed funding transaction spent one P2WPKH input into one bare Legacy output, with no change. Core rejected all three from its standard mempool with reason `scriptpubkey` and accepted all three when supplied directly to a private regtest block. The shorter profiles solve a byte limit for this funding shape and still require miner cooperation under ordinary policy. [Legacy builder](../qsb2/legacy_four.py) · [Parameter table and projected search times](../../../Paper/introspection-pqsb.tex) · [Signed funding vectors](transaction-size-vectors.json)

| List size K | Scalar vector lengths | Lock script bytes | Signed funding bytes | Funding vB | Expected signer trials | Paper’s projected RTX 5090 search |
|---:|---|---:|---:|---:|---:|---:|
| 206 (stock) | 30, 37, 40, 43 | 9,987 | 10,158 | 10,077 | 2^28.71 | 0.45 s |
| 157 | 18, 20, 21, 21 | 6,998 | 7,169 | 7,088 | 2^34.32 | 10.4 s |
| 110 | 13, 13, 14, 14 | 4,992 | 5,163 | 5,082 | 2^42.40 | 27 min |

Choose K=157 if **each transaction** must fit. Its funding leaves 531 raw bytes of headroom for the measured shape. Choose K=110 if **funding plus spending together** must fit. The builder estimates a 1,734-byte one-output spend, giving about 6,897 bytes combined. For K=157 the estimate is 7,169 + 1,750 = 8,919. Compact funding was signed and mined here. Compact Legacy spending and the two projected signing times remain to be verified at full difficulty. For standard SegWit, the corresponding measured stock pair was 246 funding bytes plus 4,471 spending bytes, or 4,717 bytes combined, with wallet-selected funding inputs and change. [Legacy spend estimator](../qsb2/legacy_four.py) · [Mainnet stock funding and spending](mainnet.md)

## Engineering strategy and release gates

**10 December validation.** All 30 full-difficulty M1 spends met the size gate and mined. Median signing time was 25.985 seconds and p95 was 138.422 seconds. The Lean build now includes the 88-commitment layout and cap-one certificates for both signed disclosures. A separately signed SQIsign prototype measures 154 vB with a proposed verifier. Independent review remains open. [Results, scope and reproduction](compact-release-results.md)

1. **Use batching for payout workloads today.** The fork incorporates watersnake1’s multi-output builder and change-to-fresh-vault support. All recipients are committed before solving. The new shared estimator accounts for every output, CompactSize count changes at 253 outputs and the longest eligible opening in each lock family. The single-output interface remains available. The regression checks cover published signed transactions, multiple lock formats, budget refusal, and the 252/253 boundary. [Batching commit](https://github.com/zpoken-dev/PQSB/commit/278c748b07ee8da7f9c6b96a43a3683b77407f9b) · [Shared estimator](../qsb2/p2wsh.py) · [Regression tests](../tests/transaction_sizes.py)
2. **Keep the 88-commitment layout opt-in.** The CLI exposes the compact profile for new tagged level-80 vaults. Existing lock files still select their original layout. Acceptance measurements cover one payment and a full-difficulty 28-payment batch, including independent validation by two networked Core nodes for the batch. Before considering a default change, extend the layout-specific proof to 88, review stack selection and arrangement counts independently, and record median and p95 end-to-end signing time over at least 30 fresh vaults on each target machine. Gate a one-input, one-P2WPKH-output size regression at 3,928 raw bytes and 1,044 vB. [Profiles](../qsb2/p2wsh_tags.py) · [Upstream Lean model](../../../pqsb-lean/PQSB/MultiPins113.lean)
3. **Choose Legacy by funding budget and miner access.** The CLI exposes `legacy new --level 124 --profile compact-157` and `compact-110` for the paper’s two alternatives. The signed funding samples fit the target. Next, benchmark a full-difficulty spend for each profile and mine the complete pair before advertising a combined limit. Record actual funding inputs and change. [Legacy profiles](../qsb2/legacy_four.py) · [Solver](../qsb2/legacy_four_solver.py)
4. **Treat normal-size standalone spends as a separate research target.** The 64-commitment candidate projects 915 vB and about 31× the signer work of 88. It still carries the eight positions. A proposal targeting roughly 110 vB must specify a different proof or verification construction, give a byte-by-byte witness budget, document any Bitcoin consensus changes, and compare at-rest protection and in-flight forgery assumptions before implementation. [Construction and assumptions](../../../Paper/introspection-pqsb.tex)

## Public forks and downstream work

Before the zpoken-dev fork was created on 9 December 2026, the GitHub REST API returned **41 public direct forks** and an empty second page. GitHub’s repository traffic API exposes aggregate total and unique clone counts over 14 days to authorized users. Its response contains timestamps and counts, without account identities. The available upstream access was read-only. Public forks, reported checkouts and independently published implementations are the attributable evidence. [Fork enumeration](https://api.github.com/repos/EspressoSystems/PQSB/forks?per_page=100&sort=oldest) · [GitHub traffic API](https://docs.github.com/en/rest/metrics/traffic#get-repository-clones)

| Public account | Evidence relevant to this work |
|---|---|
| Hashflower | Benchmarked the CPU solver in a local checkout. This addresses signing time. [PR 4](https://github.com/EspressoSystems/PQSB/pull/4) |
| robtmil | Proposed estimating the longest opening in a spend. [PR 43](https://github.com/EspressoSystems/PQSB/pull/43) |
| watersnake1 | Proposed multi-output SegWit spends and change to a new vault. [PR 55](https://github.com/EspressoSystems/PQSB/pull/55) |
| mjamiv and STRML | Published two-peer relay tests and SegWit Script proof work, respectively. [PR 9](https://github.com/EspressoSystems/PQSB/pull/9) · [PR 41](https://github.com/EspressoSystems/PQSB/pull/41) |
| CITGuru and victorsala | Published a Rust PQSB implementation and a PQSB wallet, respectively. These are downstream projects with their own repositories. [Rust implementation](https://github.com/CITGuru/pqsb-rs) · [Wallet](https://github.com/victorsala/pqsb-wallet) |

The 41 forks advertised **143 branch heads** pointing to **65 distinct commits**. Forty default branches pointed to commits in the pinned upstream main history. The remaining default, orangepillz, added hardware-wallet work. Across all 65 tips, the application’s tagged SegWit module appeared at 24 tips in two distinct file versions. None of the 21 distinct CLI file versions at those tips exposed the `compact-88` option. A branch-name and code survey cannot rank every fork on security, signing speed, or payment size. [orangepillz default at review](https://github.com/orangepillz/PQSB/commit/9c1ce3377684ed201f8484942a4f521a90852c14)

One non-default branch at jianmliu contains a Lean model of a **57-commitment shared two-lock layout** with a reported 80.093-bit target. It uses pinned collateral across two locks. Comparing it with a standalone payment requires a signed funding-and-settlement pair, identical payout scripts, and an accounting of both locked outputs. The study also found robtmil’s proposal to charge the longest opening and watersnake1’s payout batching implementation. [Shared two-lock model](https://github.com/jianmliu/PQSB/commit/99d0aea4101d0200f4f44ef512ae65d4aab3e93d) · [Estimator change](https://github.com/robtmil/PQSB/commit/d5b3c060ea2be27888d25ebf34fabc3f9a1fb767) · [Multi-output implementation](https://github.com/watersnake1/PQSB/commit/278c748b07ee8da7f9c6b96a43a3683b77407f9b)

| Public fork | Default commit at review | Branch heads |
|---|---|---:|
| [aaron-recompile/PQSB](https://github.com/aaron-recompile/PQSB) | [`944bc932`](https://github.com/aaron-recompile/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 3 |
| [akinrinmade/PQSB](https://github.com/akinrinmade/PQSB) | [`944bc932`](https://github.com/akinrinmade/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [antonioarchaga156-creator/PQSB](https://github.com/antonioarchaga156-creator/PQSB) | [`d021ad90`](https://github.com/antonioarchaga156-creator/PQSB/commit/d021ad902931f606430276268941856df11f1415) | 5 |
| [AxelBcr/PQSB](https://github.com/AxelBcr/PQSB) | [`bf36c865`](https://github.com/AxelBcr/PQSB/commit/bf36c8656804c32bbe71fdcc39058737c7160a44) | 6 |
| [BlackcoinDev/PQSB](https://github.com/BlackcoinDev/PQSB) | [`944bc932`](https://github.com/BlackcoinDev/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [christophertrip/PQSB](https://github.com/christophertrip/PQSB) | [`bf36c865`](https://github.com/christophertrip/PQSB/commit/bf36c8656804c32bbe71fdcc39058737c7160a44) | 3 |
| [coreyphillips/PQSB](https://github.com/coreyphillips/PQSB) | [`3580b122`](https://github.com/coreyphillips/PQSB/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 10 |
| [dual1208/PQSB](https://github.com/dual1208/PQSB) | [`944bc932`](https://github.com/dual1208/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [Frostbite1536/PQSB](https://github.com/Frostbite1536/PQSB) | [`944bc932`](https://github.com/Frostbite1536/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [GabrielCapobianco/PQSB](https://github.com/GabrielCapobianco/PQSB) | [`bf36c865`](https://github.com/GabrielCapobianco/PQSB/commit/bf36c8656804c32bbe71fdcc39058737c7160a44) | 2 |
| [harsh-github007/PQSB](https://github.com/harsh-github007/PQSB) | [`df1bedb5`](https://github.com/harsh-github007/PQSB/commit/df1bedb5642dce57ab7b9702262a134912ab3481) | 4 |
| [Hashflower/PQSB](https://github.com/Hashflower/PQSB) | [`944bc932`](https://github.com/Hashflower/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 2 |
| [jianmliu/PQSB](https://github.com/jianmliu/PQSB) | [`d021ad90`](https://github.com/jianmliu/PQSB/commit/d021ad902931f606430276268941856df11f1415) | 6 |
| [leanderdulac/QL_PQSB](https://github.com/leanderdulac/QL_PQSB) | [`d021ad90`](https://github.com/leanderdulac/QL_PQSB/commit/d021ad902931f606430276268941856df11f1415) | 1 |
| [loon3/PQSB](https://github.com/loon3/PQSB) | [`4fac166e`](https://github.com/loon3/PQSB/commit/4fac166eaac22ac97fdf49d3242f35451c57f1d9) | 1 |
| [mickeyjoes/PQSB](https://github.com/mickeyjoes/PQSB) | [`4fac166e`](https://github.com/mickeyjoes/PQSB/commit/4fac166eaac22ac97fdf49d3242f35451c57f1d9) | 2 |
| [mjamiv/PQSB](https://github.com/mjamiv/PQSB) | [`944bc932`](https://github.com/mjamiv/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 7 |
| [neeboo/PQSB](https://github.com/neeboo/PQSB) | [`bf36c865`](https://github.com/neeboo/PQSB/commit/bf36c8656804c32bbe71fdcc39058737c7160a44) | 1 |
| [nghuubaotrung/PQSB](https://github.com/nghuubaotrung/PQSB) | [`d021ad90`](https://github.com/nghuubaotrung/PQSB/commit/d021ad902931f606430276268941856df11f1415) | 1 |
| [Nick-1979/PQSB](https://github.com/Nick-1979/PQSB) | [`944bc932`](https://github.com/Nick-1979/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [ohxiyu/PQSB](https://github.com/ohxiyu/PQSB) | [`944bc932`](https://github.com/ohxiyu/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [orangepillz/PQSB](https://github.com/orangepillz/PQSB) | [`9c1ce337`](https://github.com/orangepillz/PQSB/commit/9c1ce3377684ed201f8484942a4f521a90852c14) | 8 |
| [paratoxicdev/PQSB](https://github.com/paratoxicdev/PQSB) | [`944bc932`](https://github.com/paratoxicdev/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [paul256776/PQSB](https://github.com/paul256776/PQSB) | [`944bc932`](https://github.com/paul256776/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [Powerstart1223/PQSB](https://github.com/Powerstart1223/PQSB) | [`3580b122`](https://github.com/Powerstart1223/PQSB/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 1 |
| [r0st0v4/PQSB](https://github.com/r0st0v4/PQSB) | [`bf36c865`](https://github.com/r0st0v4/PQSB/commit/bf36c8656804c32bbe71fdcc39058737c7160a44) | 5 |
| [RandyMcMillan/PQSB](https://github.com/RandyMcMillan/PQSB) | [`944bc932`](https://github.com/RandyMcMillan/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [readygo67/PQSB](https://github.com/readygo67/PQSB) | [`944bc932`](https://github.com/readygo67/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [rencryptofish/PQSB](https://github.com/rencryptofish/PQSB) | [`4fac166e`](https://github.com/rencryptofish/PQSB/commit/4fac166eaac22ac97fdf49d3242f35451c57f1d9) | 1 |
| [robang74/PQSB](https://github.com/robang74/PQSB) | [`944bc932`](https://github.com/robang74/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [robtmil/PQSB](https://github.com/robtmil/PQSB) | [`3580b122`](https://github.com/robtmil/PQSB/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 6 |
| [rsgrokai/PQSB](https://github.com/rsgrokai/PQSB) | [`944bc932`](https://github.com/rsgrokai/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |
| [ScrapenX/PQSB](https://github.com/ScrapenX/PQSB) | [`d021ad90`](https://github.com/ScrapenX/PQSB/commit/d021ad902931f606430276268941856df11f1415) | 5 |
| [Solizardking/PQSB](https://github.com/Solizardking/PQSB) | [`4fac166e`](https://github.com/Solizardking/PQSB/commit/4fac166eaac22ac97fdf49d3242f35451c57f1d9) | 1 |
| [STRML/PQSB](https://github.com/STRML/PQSB) | [`3580b122`](https://github.com/STRML/PQSB/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 11 |
| [SurmountSystems/PQSB](https://github.com/SurmountSystems/PQSB) | [`3580b122`](https://github.com/SurmountSystems/PQSB/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 1 |
| [syncyberg/PQSB2](https://github.com/syncyberg/PQSB2) | [`3580b122`](https://github.com/syncyberg/PQSB2/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 17 |
| [TheSmokeDev/PQSB](https://github.com/TheSmokeDev/PQSB) | [`944bc932`](https://github.com/TheSmokeDev/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 2 |
| [watersnake1/PQSB](https://github.com/watersnake1/PQSB) | [`3580b122`](https://github.com/watersnake1/PQSB/commit/3580b122962cca4089b92ae11cbd0ab1791682c5) | 10 |
| [winchxyz/PQSB](https://github.com/winchxyz/PQSB) | [`4fac166e`](https://github.com/winchxyz/PQSB/commit/4fac166eaac22ac97fdf49d3242f35451c57f1d9) | 8 |
| [zqzqzq68/PQSB](https://github.com/zqzqzq68/PQSB) | [`944bc932`](https://github.com/zqzqzq68/PQSB/commit/944bc932151ea61bfd4774b6855a36a2b96b62bb) | 1 |

The fork named `QL_PQSB` belongs to leanderdulac. The direct fork named `PQSB2` belongs to syncyberg, who also publishes a separate research repository. [QL_PQSB](https://github.com/leanderdulac/QL_PQSB) · [PQSB2](https://github.com/syncyberg/PQSB2) · [Research repository](https://github.com/syncyberg/PQSB)

## Reproduce the byte counts

To repeat the full-difficulty network test, set `BITCOIN_BIN` to the directory containing `bitcoind`. Build the repository’s solver for your platform and pass its executable path. The test funds one compact vault on a private chain, checks the byte budget, signs 28 outputs, confirms the second node receives the transaction, and mines it. A fresh signature may move the result slightly within the 4,765-byte ceiling. [Two-node test](../tests/compact_relay.py)

```sh
python3 tests/compact_relay.py --solver /path/to/solver-executable
```

Run this from `pqai-btc-everything/implementation-app`. The vectors include the full signed transactions and their previous transactions. For an independent decoder, pass any `transaction_hex` to Bitcoin Core’s `decoderawtransaction` and compare `size`, `weight` and `vsize`. For the sampling table, compile `research/tagfirst/count.cc` with C++17 and run the resulting executable as `./count AllBlCllllf 422 88 8000 42 1`, substituting each pool size.

```python
import json
from pathlib import Path
from qsb2.tx import parse_tx

cases = json.loads(Path("docs/transaction-size-vectors.json").read_text())["cases"]
for case in cases:
    raw = bytes.fromhex(case["transaction_hex"])
    tx = parse_tx(raw)
    previous = parse_tx(bytes.fromhex(case["previous_tx_hex"]))
    assert tx.inputs[0].txid == previous.txid()
    assert tx.inputs[0].vout == case["previous_vout"]
    assert tx.serialize() == raw and tx.txid() == case["txid"]
    assert (len(raw), tx.weight(), tx.vsize()) == (
        case["size_bytes"], case["weight"], case["vsize"]
    )
    print(case["name"], len(raw), tx.weight(), tx.vsize())
```
