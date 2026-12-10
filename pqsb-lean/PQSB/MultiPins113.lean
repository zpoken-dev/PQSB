/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

PQSB-segwit with tags over groups: the 113-commitment lock of the paper (Section 7, Appendix D)
and the implementation (`qsb2/p2wsh_tags.py`, schedule `AllBlCllllf`, joins `422`, levels 64,
72, 80 and 88; `docs/tags.md`). This file states for that lock what `MultiPins.lean` states for
an earlier 105-commitment layout, which no code implements.

The lock uses `N = 113` commitments, `h = 8` positions and `c = 3` pins. The script pushes
`C_113, …, C_1`, so `C_1` is at pool depth 0. The witness, bottom to top, has 44 items:
`sig_ord, tag_1, tag_2, tag_3`, then for `ℓ = 8, 7, …, 1` the group `T_ℓ A_ℓ Σ_ℓ B_ℓ w_ℓ`.

The pool loses, in this order: pin 1, position 1, position 2, pin 2, position 3, pin 3,
positions 4 to 8. A pin leaves the pool before the positions it binds:
* pin 1 binds positions `{1, 2, 7}` and removes pool depth `p_1 = (w_7 - w_2 + w_1) - 3`;
* pin 2 binds positions `{3, 6}` and removes pool depth `p_2 = |w_6 - w_3| - 3`;
* pin 3 binds positions `{4, 5}` and removes pool depth `p_3 = |w_5 - w_4| - 4`;
* position 8 is unpinned.
The witness number `w_ℓ` is a raw stack depth: `w_ℓ = j_ℓ + u_ℓ`, where `j_ℓ` is the pool depth
of position `ℓ`'s commitment when it is removed and `u = (2, 1, 2, 3, 2, 1, 0, 0)` counts the
numbers that still lie above the pool at that moment. The constants `3, 3, 4` count the numbers
above the pool when each pin's joined number is used.

In Lean, positions and pins are numbered from 0: position `ℓ` of the paper is `Fin 8` index
`ℓ - 1`, and pin `k` is `Fin 3` index `k - 1`.

This file formalizes:
1. The pool rule as a check on entries and tags (`tagPoolRun`, mirroring `run` of
   `p2wsh_tags.py`), the depth-driven rule of the script as a function of the eight witness
   numbers (`tagPoolRunDepth`), their equivalence on a pool without duplicates
   (`tagPoolRun_of_depth`, `tagPoolRunDepth_of_tagPoolRun`), and the permutation, length,
   distinctness and disjointness facts.
2. Arrangements as pairs (order of the openings, aim of the tags) (`IsTagArrangement`,
   `tagArrangementCount`), the bound of the number of orders by the number of pairs
   (`tagOrderCount_le`), invariance under exposing the tags of opened entries
   (`isTagArrangement_iff_union`), and a concrete disclosure with exactly one pair
   (`tagArrangementCount_example`).
3. The forgery bound with the pair count in place of `h!` (`relaxed_alpha_tagged`), its
   probability form, and the secp256k1 rows at 64, 72, 80, 88, 95 (`μ = 2`) and 96 bits.
4. The packing condition, `(113)_8`, raw nonce counts, operation and byte counts, sizes and
   fees, and a symbolic run of the script's 19 fixed depths.
5. Agreement with `run`, `solve_tags` and `arrangements` of `p2wsh_tags.py` on 21 vectors.
-/
module

public import PQSB.MultiPins

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### The pool rule of the 113-commitment lock -/

section TagPoolRule

variable {α : Type*} [DecidableEq α]

/-- `u_ℓ`: the numbers that lie above the pool when position `ℓ`'s variable `OP_ROLL` runs,
`u = (2, 1, 2, 3, 2, 1, 0, 0)`. -/
def tagAbove : Fin 8 → ℕ := ![2, 1, 2, 3, 2, 1, 0, 0]

/-- The pool depth `j_ℓ = w_ℓ - u_ℓ` that position `ℓ`'s witness number reaches. -/
def tagDepth (w : Fin 8 → ℕ) (ℓ : Fin 8) : ℤ := (w ℓ : ℤ) - tagAbove ℓ

/-- Pin 1's pool depth: `(w_7 - w_2 + w_1) - 3`. -/
def tagJoin1 (w : Fin 8 → ℕ) : ℤ := ((w 6 : ℤ) - w 1 + w 0) - 3

/-- Pin 2's pool depth: `|w_6 - w_3| - 3`. -/
def tagJoin2 (w : Fin 8 → ℕ) : ℤ := (((w 5 : ℤ) - w 2).natAbs : ℤ) - 3

/-- Pin 3's pool depth: `|w_5 - w_4| - 4`. -/
def tagJoin3 (w : Fin 8 → ℕ) : ℤ := (((w 4 : ℤ) - w 3).natAbs : ℤ) - 4

/-- The witness numbers `w_ℓ = j_ℓ + u_ℓ` of the pool depths `j`. -/
def tagNumbers (j : Fin 8 → ℕ) : Fin 8 → ℕ := fun ℓ => j ℓ + tagAbove ℓ

/-- **The pool rule as a check** (`run` of `p2wsh_tags.py`). Given the pool, the eight opened
entries by position `es` and the three tag entries by pin `ts`, remove pin 1, positions 1 and 2,
pin 2, position 3, pin 3 and positions 4 to 8, in that order, and accept when every pin's
joined number points at its tag. Returns the eight witness numbers and the surviving pool, or
`none` when an entry is not in the pool when it is wanted or a join misses its tag. -/
def tagPoolRun (pool : List α) (es : Fin 8 → α) (ts : Fin 3 → α) :
    Option ((Fin 8 → ℕ) × List α) :=
  (takeEntry pool (ts 0)).bind fun rt1 =>
  (takeEntry rt1.2 (es 0)).bind fun r0 =>
  (takeEntry r0.2 (es 1)).bind fun r1 =>
  (takeEntry r1.2 (ts 1)).bind fun rt2 =>
  (takeEntry rt2.2 (es 2)).bind fun r2 =>
  (takeEntry r2.2 (ts 2)).bind fun rt3 =>
  (takeEntry rt3.2 (es 3)).bind fun r3 =>
  (takeEntry r3.2 (es 4)).bind fun r4 =>
  (takeEntry r4.2 (es 5)).bind fun r5 =>
  (takeEntry r5.2 (es 6)).bind fun r6 =>
  (takeEntry r6.2 (es 7)).bind fun r7 =>
  let w := tagNumbers ![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1]
  if (rt1.1 : ℤ) = tagJoin1 w ∧ (rt2.1 : ℤ) = tagJoin2 w ∧ (rt3.1 : ℤ) = tagJoin3 w then
    some (w, r7.2)
  else none

/-- **The depth-driven pool rule of the script.** Given the eight witness numbers `w`, run the
eleven pool `OP_ROLL`s in the script's order: the pins at their joined numbers less `3, 3, 4`,
the positions at `w_ℓ - u_ℓ`. Returns the entries by position, the tag entries by pin and the
surviving pool. A negative pool depth fails: in the script that argument lands on one of the
numbers above the pool (see the section on stack depths). -/
def tagPoolRunDepth (pool : List α) (w : Fin 8 → ℕ) :
    Option ((Fin 8 → α) × (Fin 3 → α) × List α) :=
  (takeAtIdx pool (tagJoin1 w)).bind fun rt1 =>
  (takeAtIdx rt1.2 (tagDepth w 0)).bind fun r0 =>
  (takeAtIdx r0.2 (tagDepth w 1)).bind fun r1 =>
  (takeAtIdx r1.2 (tagJoin2 w)).bind fun rt2 =>
  (takeAtIdx rt2.2 (tagDepth w 2)).bind fun r2 =>
  (takeAtIdx r2.2 (tagJoin3 w)).bind fun rt3 =>
  (takeAtIdx rt3.2 (tagDepth w 3)).bind fun r3 =>
  (takeAtIdx r3.2 (tagDepth w 4)).bind fun r4 =>
  (takeAtIdx r4.2 (tagDepth w 5)).bind fun r5 =>
  (takeAtIdx r5.2 (tagDepth w 6)).bind fun r6 =>
  (takeAtIdx r6.2 (tagDepth w 7)).map fun r7 =>
  (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], ![rt1.1, rt2.1, rt3.1], r7.2)

theorem takeAtIdx_of_takeEntry {pool : List α} {e : α} {j : ℕ} {rest : List α}
    (h : takeEntry pool e = some (j, rest)) :
    takeAtIdx pool (j : ℤ) = some (e, rest) := by
  have hd := takeAtDepth_of_takeEntry h
  unfold takeAtDepth at hd
  unfold takeAtIdx
  simp only [Int.natCast_nonneg j, ↓reduceDIte, Int.toNat_natCast]
  exact hd

theorem takeEntry_of_takeAtIdx {pool : List α} {idx : ℤ} {e : α} {rest : List α}
    (hnd : pool.Nodup) (h : takeAtIdx pool idx = some (e, rest)) :
    0 ≤ idx ∧ takeEntry pool e = some (idx.toNat, rest) ∧ rest.Nodup := by
  unfold takeAtIdx at h
  split_ifs at h with hnn
  have hd : takeAtDepth pool idx.toNat = some (e, rest) := by
    unfold takeAtDepth; exact h
  exact ⟨hnn, takeEntry_of_takeAtDepth hnd hd⟩

/-- Unfolded form of an accepted `tagPoolRun`. -/
theorem tagPoolRun_eq_some_iff {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} :
    tagPoolRun pool es ts = some (w, rest) ↔
      ∃ p1 rt1 j0 p2 j1 p3 p4 rt2 j2 p5 p6 rt3 j3 p7 j4 p8 j5 p9 j6 p10 j7,
        takeEntry pool (ts 0) = some (rt1, p1) ∧
        takeEntry p1 (es 0) = some (j0, p2) ∧
        takeEntry p2 (es 1) = some (j1, p3) ∧
        takeEntry p3 (ts 1) = some (rt2, p4) ∧
        takeEntry p4 (es 2) = some (j2, p5) ∧
        takeEntry p5 (ts 2) = some (rt3, p6) ∧
        takeEntry p6 (es 3) = some (j3, p7) ∧
        takeEntry p7 (es 4) = some (j4, p8) ∧
        takeEntry p8 (es 5) = some (j5, p9) ∧
        takeEntry p9 (es 6) = some (j6, p10) ∧
        takeEntry p10 (es 7) = some (j7, rest) ∧
        w = tagNumbers ![j0, j1, j2, j3, j4, j5, j6, j7] ∧
        (rt1 : ℤ) = tagJoin1 w ∧ (rt2 : ℤ) = tagJoin2 w ∧ (rt3 : ℤ) = tagJoin3 w := by
  constructor
  · intro h
    unfold tagPoolRun at h
    obtain ⟨⟨rt1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j0, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j1, p3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt2, p4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j2, p5⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rt3, p6⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j3, p7⟩, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j4, p8⟩, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j5, p9⟩, h9, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j6, p10⟩, h10, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j7, r⟩, h11, hc⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hc
    split_ifs at hc with hck
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    exact ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8, j5, p9, j6, p10, j7,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, hck⟩
  · rintro ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8, j5, p9, j6, p10, j7,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, hck⟩
    unfold tagPoolRun
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, h8, Option.bind_some,
      h9, Option.bind_some, h10, Option.bind_some, h11, Option.bind_some]
    simp only [hck, and_self, ↓reduceIte]

/-- **Permutation invariant.** The eight opened entries, the three tag entries and the
surviving pool form a permutation of the initial pool, so no commitment is used twice. -/
theorem tagPoolRun_perm {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagPoolRun pool es ts = some (w, rest)) :
    (List.ofFn es ++ List.ofFn ts ++ rest).Perm pool := by
  obtain ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8, j5, p9, j6, p10, j7,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := tagPoolRun_eq_some_iff.mp h
  have hcomb : (ts 0 :: es 0 :: es 1 :: ts 1 :: es 2 :: ts 2 :: es 3 :: es 4 :: es 5 :: es 6 ::
      es 7 :: rest).Perm pool := by
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h1)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h2)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h3)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h4)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h5)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h6)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h7)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h8)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h9)
    refine (List.Perm.cons _ ?_).trans (takeEntry_perm h10)
    exact takeEntry_perm h11
  have hof : List.ofFn es ++ List.ofFn ts ++ rest
      = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] ++ [ts 0, ts 1, ts 2] ++ rest := by
    simp [List.ofFn_succ]
  rw [hof]
  refine List.Perm.trans ?_ hcomb
  simp only [List.cons_append, List.nil_append]
  -- move `ts 0` to the front, then `ts 1` after `es 1`, then `ts 2` after `es 2`
  refine (List.perm_middle (l₁ := [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7])).trans
    (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
  refine (List.perm_middle (l₁ := [es 2, es 3, es 4, es 5, es 6, es 7])).trans
    (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact (List.perm_middle (l₁ := [es 3, es 4, es 5, es 6, es 7]))

/-- An accepted run removes 11 commitments: `pool.length - 11` remain. -/
theorem tagPoolRun_length {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagPoolRun pool es ts = some (w, rest)) :
    rest.length = pool.length - 11 := by
  have hlen := (tagPoolRun_perm h).length_eq
  simp only [List.length_append, List.length_ofFn] at hlen
  omega

/-- **The depth-driven rule gives the check (forward).** On a pool without duplicates, any run
of the script's eleven pool `OP_ROLL`s from witness numbers `w` gives entries and tags that the
check accepts, with the same numbers `w` and the same surviving pool. -/
theorem tagPoolRun_of_depth {pool : List α} (hnd : pool.Nodup) {w : Fin 8 → ℕ}
    {es : Fin 8 → α} {ts : Fin 3 → α} {rest : List α}
    (h : tagPoolRunDepth pool w = some (es, ts, rest)) :
    tagPoolRun pool es ts = some (w, rest) := by
  unfold tagPoolRunDepth at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨t1, p1⟩, ht1, ⟨e0, p2⟩, h0, ⟨e1, p3⟩, h1, ⟨t2, p4⟩, ht2, ⟨e2, p5⟩, h2,
    ⟨t3, p6⟩, ht3, ⟨e3, p7⟩, h3, ⟨e4, p8⟩, h4, ⟨e5, p9⟩, h5, ⟨e6, p10⟩, h6,
    ⟨e7, r⟩, h7, rfl, rfl, rfl⟩ := h
  obtain ⟨n1, k1, d1⟩ := takeEntry_of_takeAtIdx hnd ht1
  obtain ⟨n0', k0, d0⟩ := takeEntry_of_takeAtIdx d1 h0
  obtain ⟨n1', k1', d1'⟩ := takeEntry_of_takeAtIdx d0 h1
  obtain ⟨n2, k2, d2⟩ := takeEntry_of_takeAtIdx d1' ht2
  obtain ⟨n2', k2', d2'⟩ := takeEntry_of_takeAtIdx d2 h2
  obtain ⟨n3, k3, d3⟩ := takeEntry_of_takeAtIdx d2' ht3
  obtain ⟨n3', k3', d3'⟩ := takeEntry_of_takeAtIdx d3 h3
  obtain ⟨n4', k4', d4'⟩ := takeEntry_of_takeAtIdx d3' h4
  obtain ⟨n5', k5', d5'⟩ := takeEntry_of_takeAtIdx d4' h5
  obtain ⟨n6', k6', d6'⟩ := takeEntry_of_takeAtIdx d5' h6
  obtain ⟨n7', k7', -⟩ := takeEntry_of_takeAtIdx d6' h7
  have hw : tagNumbers ![(tagDepth w 0).toNat, (tagDepth w 1).toNat, (tagDepth w 2).toNat,
      (tagDepth w 3).toNat, (tagDepth w 4).toNat, (tagDepth w 5).toNat, (tagDepth w 6).toNat,
      (tagDepth w 7).toNat] = w := by
    funext ℓ
    fin_cases ℓ <;>
      simp [tagNumbers, tagDepth, tagAbove] at * <;> omega
  refine tagPoolRun_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    k1, k0, k1', k2, k2', k3, k3', k4', k5', k6', k7', hw.symm, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg n1]
  · rw [Int.toNat_of_nonneg n2]
  · rw [Int.toNat_of_nonneg n3]

/-- **The check gives the depth-driven rule (converse).** Any entries and tags the check accepts
are reached by the script's `OP_ROLL`s from the witness numbers the check returns. -/
theorem tagPoolRunDepth_of_tagPoolRun {pool : List α} {es : Fin 8 → α} {ts : Fin 3 → α}
    {w : Fin 8 → ℕ} {rest : List α} (h : tagPoolRun pool es ts = some (w, rest)) :
    tagPoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8, j5, p9, j6, p10, j7,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, c1, c2, c3⟩ := tagPoolRun_eq_some_iff.mp h
  have hd : ∀ ℓ : Fin 8, tagDepth (tagNumbers ![j0, j1, j2, j3, j4, j5, j6, j7]) ℓ
      = ((![j0, j1, j2, j3, j4, j5, j6, j7] ℓ : ℕ) : ℤ) := by
    intro ℓ; simp [tagDepth, tagNumbers]
  have hes : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] = es := by
    funext i; fin_cases i <;> rfl
  have hts : ![ts 0, ts 1, ts 2] = ts := by
    funext i; fin_cases i <;> rfl
  unfold tagPoolRunDepth
  rw [← c1, takeAtIdx_of_takeEntry h1, Option.bind_some, hd 0]
  simp only [Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h2, Option.bind_some, hd 1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [takeAtIdx_of_takeEntry h3, Option.bind_some, ← c2, takeAtIdx_of_takeEntry h4,
    Option.bind_some, hd 2]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h5, Option.bind_some, ← c3, takeAtIdx_of_takeEntry h6,
    Option.bind_some, hd 3]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h7, Option.bind_some, hd 4]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h8, Option.bind_some, hd 5]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h9, Option.bind_some, hd 6]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h10, Option.bind_some, hd 7]
  simp only [Matrix.cons_val]
  rw [takeAtIdx_of_takeEntry h11, Option.map_some, hes, hts]

end TagPoolRule

/-! ### The pool in closed form

The full pool `C_1, …, C_N` is `List.finRange N`, in increasing order. After the entries of a
list `R` (without duplicates) have left it, the pool is the increasing list of the others, and
the pool depth of an entry `x` still in it is `x - #{r ∈ R | r < x}` (`nIdx`). This turns a run
into arithmetic on at most ten numbers, which keeps the kernel checks below small. -/

section ClosedForm

/-- The pool depth of `x` once the entries `R` have left the full pool: `x - #{r ∈ R | r < x}`. -/
def nIdx (R : List ℕ) (x : ℕ) : ℕ := x - (R.filter (· < x)).length

theorem nIdx_perm {R R' : List ℕ} (h : R.Perm R') (x : ℕ) : nIdx R x = nIdx R' x := by
  unfold nIdx; rw [(h.filter _).length_eq]

/-- The pool of `N` commitments after the entries of `R` have left it. -/
def poolMinus (N : ℕ) (R : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter fun y => decide (y ∉ R)

theorem poolMinus_nil (N : ℕ) : poolMinus N [] = List.finRange N := by
  simp [poolMinus]

theorem mem_poolMinus {N : ℕ} {R : List (Fin N)} {x : Fin N} : x ∈ poolMinus N R ↔ x ∉ R := by
  simp [poolMinus]

theorem nodup_poolMinus (N : ℕ) (R : List (Fin N)) : (poolMinus N R).Nodup :=
  (List.nodup_finRange N).filter _

theorem pairwise_poolMinus (N : ℕ) (R : List (Fin N)) : (poolMinus N R).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange N).filter _

theorem erase_poolMinus {N : ℕ} (R : List (Fin N)) (x : Fin N) :
    (poolMinus N R).erase x = poolMinus N (x :: R) := by
  rw [List.Nodup.erase_eq_filter (nodup_poolMinus N R), poolMinus, poolMinus, List.filter_filter]
  congr 1
  funext y
  by_cases h : y = x <;> simp [h]

/-- In a list increasing for `<`, the index of a member is the number of entries below it. -/
theorem idxOf_eq_length_filter_lt {N : ℕ} {l : List (Fin N)} (hl : l.Pairwise (· < ·))
    {x : Fin N} (hx : x ∈ l) : l.idxOf x = (l.filter (· < x)).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hax : a = x
    · subst hax
      have hnil : l.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simpa using (hl.1 b hb).le
      simp [List.idxOf_cons_self, hnil]
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hlt : a < x := hl.1 x hx'
      rw [List.idxOf_cons_ne _ (by simpa using hax), ih hl.2 hx']
      simp [hlt]

theorem length_filter_lt_finRange {N : ℕ} (x : Fin N) :
    ((List.finRange N).filter (· < x)).length = x.val := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  have : (univ.filter fun y : Fin N => decide (y < x) = true) = Iio x := by
    ext y; simp
  rw [this, Fin.card_Iio]

theorem idxOf_poolMinus {N : ℕ} {R : List (Fin N)} (hR : R.Nodup) {x : Fin N} (hx : x ∉ R) :
    (poolMinus N R).idxOf x = nIdx (R.map Fin.val) x.val := by
  rw [idxOf_eq_length_filter_lt (pairwise_poolMinus N R) (mem_poolMinus.mpr hx), nIdx]
  have hsplit := List.length_eq_length_filter_add (l := (List.finRange N).filter (· < x))
    (fun y => decide (y ∉ R))
  rw [length_filter_lt_finRange] at hsplit
  have h1 : (poolMinus N R).filter (· < x)
      = ((List.finRange N).filter (· < x)).filter (fun y => decide (y ∉ R)) := by
    unfold poolMinus
    rw [List.filter_filter, List.filter_filter]
    congr 1; funext y; exact Bool.and_comm _ _
  have h2 : (((List.finRange N).filter (· < x)).filter (fun y => !decide (y ∉ R))).length
      = ((R.map Fin.val).filter (· < x.val)).length := by
    rw [List.filter_map, List.length_map]
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (((List.nodup_finRange N).filter _).filter _) (hR.filter _)]
    intro y
    simp
  rw [h1]
  omega

/-- **One removal in closed form.** Taking `x` from the pool without the entries `R` succeeds
exactly when `x ∉ R`, at depth `nIdx R x`, and leaves the pool without `x :: R`. -/
theorem takeEntry_poolMinus {N : ℕ} {R : List (Fin N)} (hR : R.Nodup) {x : Fin N} {j : ℕ}
    {p : List (Fin N)} (h : takeEntry (poolMinus N R) x = some (j, p)) :
    x ∉ R ∧ j = nIdx (R.map Fin.val) x.val ∧ p = poolMinus N (x :: R) ∧ (x :: R).Nodup := by
  unfold takeEntry at h
  split_ifs at h with hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hx := mem_poolMinus.mp hm
  exact ⟨hx, idxOf_poolMinus hR hx, erase_poolMinus R x, List.nodup_cons.mpr ⟨hx, hR⟩⟩

end ClosedForm


/-! ### Disclosure properties and arrangements -/

section TagDisclosure

variable {N : ℕ} {es : Fin 8 → Fin N} {ts : Fin 3 → Fin N}

/-- The lock's check accepts the openings `es` (by position) and the tags `ts` (by pin) on the
full pool `C_1, …, C_N`. -/
def TagAccepts (N : ℕ) (es : Fin 8 → Fin N) (ts : Fin 3 → Fin N) : Prop :=
  (tagPoolRun (List.finRange N) es ts).isSome

instance (N : ℕ) (es : Fin 8 → Fin N) (ts : Fin 3 → Fin N) : Decidable (TagAccepts N es ts) := by
  unfold TagAccepts; infer_instance

theorem tagAccepts_iff :
    TagAccepts N es ts ↔ ∃ w rest, tagPoolRun (List.finRange N) es ts = some (w, rest) := by
  unfold TagAccepts
  constructor
  · intro h
    obtain ⟨⟨w, rest⟩, hw⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, rest, hw⟩
  · rintro ⟨w, rest, h⟩
    rw [h]; rfl

theorem nodup_of_tagAccepts (h : TagAccepts N es ts) :
    (List.ofFn es ++ List.ofFn ts).Nodup := by
  obtain ⟨w, rest, hrun⟩ := tagAccepts_iff.mp h
  have hnd := (tagPoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  exact (List.nodup_append.mp hnd).1

/-- Every accepted run opens 8 pairwise distinct entries. -/
theorem injective_of_tagAccepts (h : TagAccepts N es ts) : Function.Injective es :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tagAccepts h)).1

/-- Every accepted run takes 3 pairwise distinct tag entries. -/
theorem injective_tags_of_tagAccepts (h : TagAccepts N es ts) : Function.Injective ts :=
  List.nodup_ofFn.mp (List.nodup_append.mp (nodup_of_tagAccepts h)).2.1

/-- No pin takes an entry that is opened at a position. -/
theorem disjoint_of_tagAccepts (h : TagAccepts N es ts) :
    Disjoint (univ.image es) (univ.image ts) := by
  have hnd := List.nodup_append.mp (nodup_of_tagAccepts h)
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨k, -, hk⟩ := mem_image.mp hb
  exact hnd.2.2 (es i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (es i) (List.mem_ofFn.mpr ⟨k, hk⟩) rfl

/-- The 8 opened entries form a set of cardinality 8. -/
theorem card_gates_of_tagAccepts (h : TagAccepts N es ts) : (univ.image es).card = 8 := by
  rw [card_image_of_injective _ (injective_of_tagAccepts h), card_univ, Fintype.card_fin]

/-- The 3 tag entries form a set of cardinality 3. -/
theorem card_tags_of_tagAccepts (h : TagAccepts N es ts) : (univ.image ts).card = 3 := by
  rw [card_image_of_injective _ (injective_tags_of_tagAccepts h), card_univ, Fintype.card_fin]

/-- A valid run removes 11 distinct commitments from the pool. -/
theorem card_used_of_tagAccepts (h : TagAccepts N es ts) :
    (univ.image es ∪ univ.image ts).card = 11 := by
  rw [card_union_of_disjoint (disjoint_of_tagAccepts h), card_gates_of_tagAccepts h,
    card_tags_of_tagAccepts h]

/-- A valid run leaves `N - 11` commitments in the pool (102 for `N = 113`). -/
theorem rest_length_of_tagAccepts {w : Fin 8 → ℕ} {rest : List (Fin N)}
    (h : tagPoolRun (List.finRange N) es ts = some (w, rest)) : rest.length = N - 11 := by
  rw [tagPoolRun_length h, List.length_finRange]

theorem takeEntry_lt {α : Type*} [DecidableEq α] {pool : List α} {e : α} {j : ℕ}
    {rest : List α} (h : takeEntry pool e = some (j, rest)) :
    j < pool.length ∧ rest.length + 1 = pool.length := by
  have hl := (takeEntry_perm h).length_eq
  unfold takeEntry at h
  split_ifs at h with he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  simp only [List.length_cons] at hl
  exact ⟨List.idxOf_lt_length_of_mem he, hl⟩

/-- **The witness numbers are small.** In an accepted run on a pool of `n` entries every
witness number is at most `n`: `w_1 ≤ n`, and the others are smaller. For `n = 113` every number
is below 128, so it is encoded in one byte. -/
theorem tagPoolRun_numbers_le {α : Type*} [DecidableEq α] {pool : List α} {es : Fin 8 → α}
    {ts : Fin 3 → α} {w : Fin 8 → ℕ} {rest : List α}
    (h : tagPoolRun pool es ts = some (w, rest)) (ℓ : Fin 8) : w ℓ ≤ pool.length := by
  obtain ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8, j5, p9, j6, p10, j7,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, -⟩ := tagPoolRun_eq_some_iff.mp h
  have := takeEntry_lt h1; have := takeEntry_lt h2; have := takeEntry_lt h3
  have := takeEntry_lt h4; have := takeEntry_lt h5; have := takeEntry_lt h6
  have := takeEntry_lt h7; have := takeEntry_lt h8; have := takeEntry_lt h9
  have := takeEntry_lt h10; have := takeEntry_lt h11
  fin_cases ℓ <;> simp [tagNumbers, tagAbove] <;> omega

/-- **An arrangement of a disclosure** `(G, Tg)`: an injective order `f` of the disclosed
openings over the positions and an injective aim `g` of disclosed tags at the pins that the
check accepts. This is what `arrangements` of `p2wsh_tags.py` counts. -/
def IsTagArrangement (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 8 → Fin N) (g : Fin 3 → Fin N) :
    Prop :=
  Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ Tg) ∧
    TagAccepts N f g

instance (N : ℕ) (G Tg : Finset (Fin N)) (f : Fin 8 → Fin N) (g : Fin 3 → Fin N) :
    Decidable (IsTagArrangement N G Tg f g) := by
  unfold IsTagArrangement; infer_instance

/-- The number of arrangements (pairs of an order and an aim) of a disclosure `(G, Tg)`. -/
def tagArrangementCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun p : (Fin 8 → Fin N) × (Fin 3 → Fin N) => IsTagArrangement N G Tg p.1 p.2).card

/-- The number of orders of the openings for which some aim of the tags is accepted. -/
def tagOrderCount (N : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTagArrangement N G Tg f g).card

/-- **The orders are at most the pairs.** Several aims may go with one order, never the
converse. -/
theorem tagOrderCount_le (G Tg : Finset (Fin N)) :
    tagOrderCount N G Tg ≤ tagArrangementCount N G Tg := by
  unfold tagOrderCount tagArrangementCount
  refine le_trans (card_le_card (t := (univ.filter fun p : (Fin 8 → Fin N) × (Fin 3 → Fin N) =>
      IsTagArrangement N G Tg p.1 p.2).image Prod.fst) ?_) card_image_le
  intro f hf
  obtain ⟨g, hg⟩ := (mem_filter.mp hf).2
  exact mem_image.mpr ⟨(f, g), mem_filter.mpr ⟨mem_univ _, hg⟩, rfl⟩

/-- The released pair is an arrangement of its own disclosure. -/
theorem isTagArrangement_self (h : TagAccepts N es ts) :
    IsTagArrangement N (univ.image es) (univ.image ts) es ts :=
  ⟨injective_of_tagAccepts h, rfl, injective_tags_of_tagAccepts h,
    fun k => mem_image_of_mem ts (mem_univ k), h⟩

/-- Every valid signature leaves at least one arrangement. -/
theorem one_le_tagArrangementCount (h : TagAccepts N es ts) :
    1 ≤ tagArrangementCount N (univ.image es) (univ.image ts) :=
  card_pos.mpr ⟨(es, ts), mem_filter.mpr ⟨mem_univ _, isTagArrangement_self h⟩⟩

/-- Every valid signature leaves at least one order. -/
theorem one_le_tagOrderCount (h : TagAccepts N es ts) :
    1 ≤ tagOrderCount N (univ.image es) (univ.image ts) :=
  card_pos.mpr ⟨es, mem_filter.mpr ⟨mem_univ _, ts, isTagArrangement_self h⟩⟩

/-- **Hashing opened scalars forward creates no extra arrangements.** A forger can compute the
tag `SHA256` of every opened entry in `G`, but each commitment leaves the pool once and all eight
openings are needed at positions, so letting the pins aim at `G ∪ Tg` admits the same pairs. -/
theorem isTagArrangement_iff_union {G Tg : Finset (Fin N)} (f : Fin 8 → Fin N)
    (g : Fin 3 → Fin N) :
    IsTagArrangement N G Tg f g ↔
      Function.Injective f ∧ univ.image f = G ∧ Function.Injective g ∧ (∀ k, g k ∈ G ∪ Tg) ∧
        TagAccepts N f g := by
  constructor
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    exact ⟨hf, himg, hg, fun k => mem_union_right _ (hT k), hacc⟩
  · rintro ⟨hf, himg, hg, hT, hacc⟩
    refine ⟨hf, himg, hg, fun k => ?_, hacc⟩
    rcases mem_union.mp (hT k) with hG | hk
    · exact absurd (mem_image_of_mem g (mem_univ k))
        (disjoint_left.mp (disjoint_of_tagAccepts hacc) (himg ▸ hG))
    · exact hk

end TagDisclosure


/-! ### An accepted run in closed form -/

section Closed

/-- `|a - b|` on naturals. -/
def absDiff (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem natAbs_sub_eq_absDiff (a b : ℕ) : ((a : ℤ) - b).natAbs = absDiff a b := by
  unfold absDiff; omega

/-- **An accepted run in closed form**, on the values `a` of the openings by position and `b` of
the tags by pin: each entry is still in the pool when it is taken (it is not among the entries
taken before it), and the three joins hold with every pool depth written as `nIdx`. -/
def TagClosed (a : Fin 8 → ℕ) (b : Fin 3 → ℕ) : Prop :=
  a 0 ∉ [b 0] ∧ a 1 ∉ [a 0, b 0] ∧ b 1 ∉ [a 1, a 0, b 0] ∧ a 2 ∉ [b 1, a 1, a 0, b 0] ∧
  b 2 ∉ [a 2, b 1, a 1, a 0, b 0] ∧ a 3 ∉ [b 2, a 2, b 1, a 1, a 0, b 0] ∧
  a 4 ∉ [a 3, b 2, a 2, b 1, a 1, a 0, b 0] ∧ a 5 ∉ [a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0] ∧
  a 6 ∉ [a 5, a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0] ∧
  a 7 ∉ [a 6, a 5, a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0] ∧
  -- pin 1: `t_1 = w_7 - w_2 + w_1 - 3`
  b 0 + 3 + (nIdx [a 0, b 0] (a 1) + 1)
    = nIdx [a 5, a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0] (a 6) + (nIdx [b 0] (a 0) + 2) ∧
  -- pin 2: `p_2 = |w_6 - w_3| - 3`
  nIdx [a 1, a 0, b 0] (b 1) + 3
    = absDiff (nIdx [a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0] (a 5) + 1)
        (nIdx [b 1, a 1, a 0, b 0] (a 2) + 2) ∧
  -- pin 3: `p_3 = |w_5 - w_4| - 4`
  nIdx [a 2, b 1, a 1, a 0, b 0] (b 2) + 4
    = absDiff (nIdx [a 3, b 2, a 2, b 1, a 1, a 0, b 0] (a 4) + 2)
        (nIdx [b 2, a 2, b 1, a 1, a 0, b 0] (a 3) + 3)

theorem val_not_mem {N : ℕ} {x : Fin N} {R : List (Fin N)} (h : x ∉ R) :
    x.val ∉ R.map Fin.val := by
  intro hm
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
  exact h (Fin.ext hyx ▸ hy)

/-- **An accepted run satisfies the closed form.** -/
theorem tagClosed_of_run {N : ℕ} {f : Fin 8 → Fin N} {g : Fin 3 → Fin N} {w : Fin 8 → ℕ}
    {rest : List (Fin N)} (h : tagPoolRun (List.finRange N) f g = some (w, rest)) :
    TagClosed (fun i => (f i).val) (fun k => (g k).val) := by
  obtain ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8, j5, p9, j6, p10, j7,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, c1, c2, c3⟩ := tagPoolRun_eq_some_iff.mp h
  rw [← poolMinus_nil] at h1
  obtain ⟨-, rfl, rfl, d1⟩ := takeEntry_poolMinus List.nodup_nil h1
  obtain ⟨n2, rfl, rfl, d2⟩ := takeEntry_poolMinus d1 h2
  obtain ⟨n3, rfl, rfl, d3⟩ := takeEntry_poolMinus d2 h3
  obtain ⟨n4, rfl, rfl, d4⟩ := takeEntry_poolMinus d3 h4
  obtain ⟨n5, rfl, rfl, d5⟩ := takeEntry_poolMinus d4 h5
  obtain ⟨n6, rfl, rfl, d6⟩ := takeEntry_poolMinus d5 h6
  obtain ⟨n7, rfl, rfl, d7⟩ := takeEntry_poolMinus d6 h7
  obtain ⟨n8, rfl, rfl, d8⟩ := takeEntry_poolMinus d7 h8
  obtain ⟨n9, rfl, rfl, d9⟩ := takeEntry_poolMinus d8 h9
  obtain ⟨n10, rfl, rfl, d10⟩ := takeEntry_poolMinus d9 h10
  obtain ⟨n11, rfl, rfl, -⟩ := takeEntry_poolMinus d10 h11
  simp only [tagJoin1, tagJoin2, tagJoin3, tagNumbers, tagAbove, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil] at c1 c2 c3
  rw [natAbs_sub_eq_absDiff] at c2 c3
  unfold TagClosed
  beta_reduce
  refine ⟨val_not_mem n2, val_not_mem n3, val_not_mem n4, val_not_mem n5, val_not_mem n6,
    val_not_mem n7, val_not_mem n8, val_not_mem n9, val_not_mem n10, val_not_mem n11, ?_, ?_, ?_⟩
  · have e : nIdx [] (g 0).val = (g 0).val := by simp [nIdx]
    rw [e] at c1
    omega
  · omega
  · omega

end Closed


/-! ### Counting arrangements in the kernel

There are `8! · 3! = 241,920` pairs of an order and an aim. A search that tries them in the
order of the script checks pin 3 after five earlier removals, about 40,000 times, and needs
several gigabytes in the kernel. `tagSearch` uses that the pool depths depend on the set of
earlier removals only (`nIdx_perm`): it first picks the two tags and three openings removed
before pin 3 as sublists (in any order), checks pin 3 once for each such set and the next two
openings, and only then orders the sets and checks pins 2 and 1. Its soundness
(`tagSearch_sound`) is proved once; the kernel then evaluates it on each disclosure. -/

section Search

/-- One removal of `x` after the entries `R`: vacuous when `x` was removed already, else go on
with its pool depth. -/
def stepN (R : List ℕ) (x : ℕ) (k : ℕ → Bool) : Bool := R.contains x || k (nIdx R x)

theorem stepN_elim {R : List ℕ} {x : ℕ} {k : ℕ → Bool} (h : stepN R x k = true) (hx : x ∉ R) :
    k (nIdx R x) = true := by
  unfold stepN at h
  simpa [hx] using h

theorem guard_elim {a b : ℕ} {k : Bool} (h : (a != b || k) = true) (hab : a = b) : k = true := by
  simpa [hab] using h

/-- **The search over arrangements**, on the values `Gl` of the disclosed openings and `Tl` of
the disclosed tags: `true` when every accepted pair (as lists of values by position and by pin)
satisfies `leaf`. -/
def tagSearch (Gl Tl : List ℕ) (leaf : List ℕ → List ℕ → Bool) : Bool :=
  (Tl.sublistsLen 2).all fun T2 => (Gl.sublistsLen 3).all fun E3 =>
  Tl.all fun t3 => stepN (T2 ++ E3) t3 fun r3 =>
  Gl.all fun e3 => stepN (t3 :: (T2 ++ E3)) e3 fun j3 =>
  Gl.all fun e4 => stepN (e3 :: t3 :: (T2 ++ E3)) e4 fun j4 =>
  (r3 + 4 != absDiff (j4 + 2) (j3 + 3)) ||
  T2.all fun t1 => stepN [] t1 fun r1 =>
  E3.all fun e0 => stepN [t1] e0 fun j0 =>
  E3.all fun e1 => stepN [e0, t1] e1 fun j1 =>
  T2.all fun t2 => stepN [e1, e0, t1] t2 fun r2 =>
  E3.all fun e2 => stepN [t2, e1, e0, t1] e2 fun j2 =>
  Gl.all fun e5 => stepN (e4 :: e3 :: t3 :: (T2 ++ E3)) e5 fun j5 =>
  (r2 + 3 != absDiff (j5 + 1) (j2 + 2)) ||
  Gl.all fun e6 => stepN (e5 :: e4 :: e3 :: t3 :: (T2 ++ E3)) e6 fun j6 =>
  (r1 + 3 + (j1 + 1) != j6 + (j0 + 2)) ||
  Gl.all fun e7 => stepN (e6 :: e5 :: e4 :: e3 :: t3 :: (T2 ++ E3)) e7 fun _ =>
  leaf [e0, e1, e2, e3, e4, e5, e6, e7] [t1, t2, t3]

theorem nIdx_nil (x : ℕ) : nIdx [] x = x := by simp [nIdx]

/-- **Soundness of the search.** If the search returns `true`, every pair in closed form whose
openings lie in `Gl` and whose tags lie in `Tl` satisfies `leaf`. -/
theorem tagSearch_sound {Gl Tl : List ℕ} {leaf : List ℕ → List ℕ → Bool}
    (hS : tagSearch Gl Tl leaf = true) {a : Fin 8 → ℕ} {b : Fin 3 → ℕ} (ha : ∀ i, a i ∈ Gl)
    (hb : ∀ k, b k ∈ Tl) (hc : TagClosed a b) :
    leaf [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7] [b 0, b 1, b 2] = true := by
  obtain ⟨n0, n1, nb1, n2, nb2, n3, n4, n5, n6, n7, cA, cB, cC⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n0 n1 nb1 n2
  have hTn : [b 0, b 1].Nodup := by simp [Ne.symm nb1.2.2]
  have hEn : [a 0, a 1, a 2].Nodup := by
    have h01 : a 0 ≠ a 1 := Ne.symm n1.1
    have h02 : a 0 ≠ a 2 := Ne.symm n2.2.2.1
    have h12 : a 1 ≠ a 2 := Ne.symm n2.2.1
    simp [h01, h02, h12]
  obtain ⟨T2, hT2p, hT2s⟩ := List.subperm_of_subset hTn (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hb _)
  obtain ⟨E3, hE3p, hE3s⟩ := List.subperm_of_subset hEn (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact ha _)
  have hT2 : T2 ∈ Tl.sublistsLen 2 := List.mem_sublistsLen.mpr ⟨hT2s, by simp [hT2p.length_eq]⟩
  have hE3 : E3 ∈ Gl.sublistsLen 3 := List.mem_sublistsLen.mpr ⟨hE3s, by simp [hE3p.length_eq]⟩
  have hP : (T2 ++ E3).Perm [a 2, b 1, a 1, a 0, b 0] := by
    refine (hT2p.append hE3p).trans ?_
    refine List.Perm.trans ?_ (List.reverse_perm [a 2, b 1, a 1, a 0, b 0])
    exact List.Perm.cons _ (List.perm_middle (l₁ := [a 0, a 1]) (a := b 1) (l₂ := [a 2])).symm
  have hP1 := hP.cons (b 2)
  have hP2 := hP1.cons (a 3)
  have hP3 := hP2.cons (a 4)
  have hP4 := hP3.cons (a 5)
  have hP5 := hP4.cons (a 6)
  have s1 := List.all_eq_true.mp hS T2 hT2
  have s2 := List.all_eq_true.mp s1 E3 hE3
  have s3 := stepN_elim (List.all_eq_true.mp s2 (b 2) (hb 2)) (by rw [hP.mem_iff]; exact nb2)
  have s4 := stepN_elim (List.all_eq_true.mp s3 (a 3) (ha 3)) (by rw [hP1.mem_iff]; exact n3)
  have s5 := stepN_elim (List.all_eq_true.mp s4 (a 4) (ha 4)) (by rw [hP2.mem_iff]; exact n4)
  have s6 := guard_elim s5 (by rw [nIdx_perm hP, nIdx_perm hP1, nIdx_perm hP2]; exact cC)
  have s7 := stepN_elim (List.all_eq_true.mp s6 (b 0) (hT2p.mem_iff.mpr (by simp)))
    List.not_mem_nil
  have s8 := stepN_elim (List.all_eq_true.mp s7 (a 0) (hE3p.mem_iff.mpr (by simp)))
    (by simpa using n0)
  have s9 := stepN_elim (List.all_eq_true.mp s8 (a 1) (hE3p.mem_iff.mpr (by simp)))
    (by simpa using n1)
  have s10 := stepN_elim (List.all_eq_true.mp s9 (b 1) (hT2p.mem_iff.mpr (by simp)))
    (by simpa using nb1)
  have s11 := stepN_elim (List.all_eq_true.mp s10 (a 2) (hE3p.mem_iff.mpr (by simp)))
    (by simpa using n2)
  have s12 := stepN_elim (List.all_eq_true.mp s11 (a 5) (ha 5)) (by rw [hP3.mem_iff]; exact n5)
  have s13 := guard_elim s12 (by rw [nIdx_perm hP3]; exact cB)
  have s14 := stepN_elim (List.all_eq_true.mp s13 (a 6) (ha 6)) (by rw [hP4.mem_iff]; exact n6)
  have s15 := guard_elim s14 (by rw [nIdx_perm hP4, nIdx_nil]; exact cA)
  exact stepN_elim (List.all_eq_true.mp s15 (a 7) (ha 7)) (by rw [hP5.mem_iff]; exact n7)

/-- The values of a pair, as lists by position and by pin. -/
def pairVals {N : ℕ} (p : (Fin 8 → Fin N) × (Fin 3 → Fin N)) : List ℕ × List ℕ :=
  (List.ofFn fun i => (p.1 i).val, List.ofFn fun k => (p.2 k).val)

theorem pairVals_injective {N : ℕ} : Function.Injective (pairVals (N := N)) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  exact Prod.ext (funext fun i => Fin.ext (congrFun e1 i)) (funext fun k => Fin.ext (congrFun e2 k))

/-- **The count of a disclosure from the search.** If the search finds no accepted pair outside
the list `L`, and every pair of `L` is an arrangement, the count is the length of `L`. -/
theorem tagArrangementCount_eq_of_search {N : ℕ} {G Tg : Finset (Fin N)} (Gl Tl : List ℕ)
    (L : List ((Fin 8 → Fin N) × (Fin 3 → Fin N)))
    (hG : ∀ x ∈ G, x.val ∈ Gl) (hT : ∀ x ∈ Tg, x.val ∈ Tl)
    (hS : tagSearch Gl Tl (fun es ts => (L.map pairVals).contains (es, ts)) = true)
    (hL : ∀ p ∈ L, IsTagArrangement N G Tg p.1 p.2) (hnd : (L.map pairVals).Nodup) :
    tagArrangementCount N G Tg = L.length := by
  have hset : (univ.filter fun p : (Fin 8 → Fin N) × (Fin 3 → Fin N) =>
      IsTagArrangement N G Tg p.1 p.2) = L.toFinset := by
    ext p
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨-, himg, -, hTg, hacc⟩
      obtain ⟨w, rest, hrun⟩ := tagAccepts_iff.mp hacc
      have hs := tagSearch_sound hS
        (fun i => hG _ (himg ▸ mem_image_of_mem _ (mem_univ i))) (fun k => hT _ (hTg k))
        (tagClosed_of_run hrun)
      have hm : pairVals p ∈ L.map pairVals := by
        simpa [pairVals, List.ofFn_succ] using hs
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
      exact pairVals_injective hqp ▸ hq
    · exact hL p
  rw [tagArrangementCount, hset, List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]

end Search

/-! ### The tags of an order

`tagSolve` finds every tag triple the check accepts for a given order of the openings. It runs
over `b_1`, then `b_2`, then `b_3` in `range N`, and prunes with pins 1 and 2 before the later
tags are known. The pool depth of `a_7` in pin 1 counts the two later tags among the entries
removed before it, and the depth of `a_6` in pin 2 counts the last tag. Each of them lowers that
depth by 0 or 1, so the pruning tries every such lowering (`δ ≤ 2` and `δ ≤ 1`). Soundness
(`tagSolve_sound`) is proved once; the kernel then evaluates the search on each order. -/

section TagSolve

/-- The number of entries of `R` below `x`; `nIdx R x = x - tagBelow R x`. -/
def tagBelow (R : List ℕ) (x : ℕ) : ℕ := (R.filter (· < x)).length

theorem tagBelow_perm_cons {R R' : List ℕ} {y : ℕ} (h : R.Perm (y :: R')) (x : ℕ) :
    tagBelow R x = tagBelow R' x + if y < x then 1 else 0 := by
  unfold tagBelow
  rw [(h.filter _).length_eq, List.filter_cons]
  split <;> simp_all

instance (a : Fin 8 → ℕ) (b : Fin 3 → ℕ) : Decidable (TagClosed a b) := by
  unfold TagClosed; infer_instance

/-- Pin 1 with the two later tags left out of the depth of `a 6` (they lower it by `δ ≤ 2`). -/
def tagPre1 (a : Fin 8 → ℕ) (b0 : ℕ) : Bool :=
  (List.range 3).any fun δ => b0 + 3 + (nIdx [a 0, b0] (a 1) + 1)
    == a 6 - (tagBelow [a 5, a 4, a 3, a 2, a 1, a 0, b0] (a 6) + δ) + (nIdx [b0] (a 0) + 2)

/-- Pin 2 with the last tag left out of the depth of `a 5` (it lowers it by `δ ≤ 1`). -/
def tagPre2 (a : Fin 8 → ℕ) (b0 b1 : ℕ) : Bool :=
  (List.range 2).any fun δ => nIdx [a 1, a 0, b0] b1 + 3
    == absDiff (a 5 - (tagBelow [a 4, a 3, a 2, b1, a 1, a 0, b0] (a 5) + δ) + 1)
        (nIdx [b1, a 1, a 0, b0] (a 2) + 2)

/-- **The search over tags** for the openings `a` by position: `true` when every tag triple
below `N` in closed form satisfies `leaf`. -/
def tagSolve (N : ℕ) (a : Fin 8 → ℕ) (leaf : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range N).all fun b0 => !tagPre1 a b0 ||
  (List.range N).all fun b1 => !tagPre2 a b0 b1 ||
  (List.range N).all fun b2 => !decide (TagClosed a ![b0, b1, b2]) || leaf b0 b1 b2

theorem tagSolve_sound {N : ℕ} {a : Fin 8 → ℕ} {leaf : ℕ → ℕ → ℕ → Bool}
    (hS : tagSolve N a leaf = true) {b : Fin 3 → ℕ} (hb : ∀ k, b k < N) (hc : TagClosed a b) :
    leaf (b 0) (b 1) (b 2) = true := by
  have hbb : b = ![b 0, b 1, b 2] := by
    funext k; fin_cases k <;> rfl
  have hc' := hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cA, cB, -⟩ := hc
  have p1 : tagPre1 a (b 0) = true := by
    have e := tagBelow_perm_cons (R := [a 5, a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0])
      (R' := [a 5, a 4, a 3, a 2, b 1, a 1, a 0, b 0]) (y := b 2)
      (List.perm_middle (l₁ := [a 5, a 4, a 3]) (l₂ := [a 2, b 1, a 1, a 0, b 0])) (a 6)
    have e' := tagBelow_perm_cons (R := [a 5, a 4, a 3, a 2, b 1, a 1, a 0, b 0])
      (R' := [a 5, a 4, a 3, a 2, a 1, a 0, b 0]) (y := b 1)
      (List.perm_middle (l₁ := [a 5, a 4, a 3, a 2]) (l₂ := [a 1, a 0, b 0])) (a 6)
    unfold tagPre1
    rw [List.any_eq_true]
    refine ⟨(if b 2 < a 6 then 1 else 0) + (if b 1 < a 6 then 1 else 0), ?_, ?_⟩
    · simp only [List.mem_range]; split <;> split <;> omega
    · unfold nIdx at cA ⊢; unfold tagBelow at e e' ⊢
      simp only [beq_iff_eq]
      omega
  have p2 : tagPre2 a (b 0) (b 1) = true := by
    have e := tagBelow_perm_cons (R := [a 4, a 3, b 2, a 2, b 1, a 1, a 0, b 0])
      (R' := [a 4, a 3, a 2, b 1, a 1, a 0, b 0]) (y := b 2)
      (List.perm_middle (l₁ := [a 4, a 3]) (l₂ := [a 2, b 1, a 1, a 0, b 0])) (a 5)
    unfold tagPre2
    rw [List.any_eq_true]
    refine ⟨if b 2 < a 5 then 1 else 0, ?_, ?_⟩
    · simp only [List.mem_range]; split <;> omega
    · unfold nIdx at cB ⊢; unfold tagBelow at e ⊢
      simp only [beq_iff_eq]
      rw [cB]; congr 2; omega
  have s1 := List.all_eq_true.mp hS (b 0) (List.mem_range.mpr (hb 0))
  simp only [p1, Bool.not_true, Bool.false_or] at s1
  have s2 := List.all_eq_true.mp s1 (b 1) (List.mem_range.mpr (hb 1))
  simp only [p2, Bool.not_true, Bool.false_or] at s2
  have s3 := List.all_eq_true.mp s2 (b 2) (List.mem_range.mpr (hb 2))
  rw [← hbb] at s3
  simpa [hc'] using s3

theorem tagVals_injective {N : ℕ} {g h : Fin 3 → Fin N}
    (e : [(g 0).val, (g 1).val, (g 2).val] = [(h 0).val, (h 1).val, (h 2).val]) : g = h := by
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e0, e1, e2⟩ := e
  funext k; fin_cases k
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2

/-- **The tags of an order from the search.** If the search finds no tag triple outside the list
`L`, and the check accepts every triple of `L`, the triples the check accepts for the openings
`es` (in this order) are exactly those of `L`. -/
theorem tagAccepts_filter_of_solve {N : ℕ} {es : Fin 8 → Fin N} (L : List (Fin 3 → Fin N))
    (hS : tagSolve N (fun i => (es i).val) (fun b0 b1 b2 =>
      (L.map fun g => [(g 0).val, (g 1).val, (g 2).val]).contains [b0, b1, b2]) = true)
    (hL : ∀ g ∈ L, TagAccepts N es g) :
    univ.filter (fun g => TagAccepts N es g) = L.toFinset := by
  ext g
  simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
  refine ⟨fun hacc => ?_, hL g⟩
  obtain ⟨w, rest, hrun⟩ := tagAccepts_iff.mp hacc
  have hs := tagSolve_sound hS (b := fun k => (g k).val) (fun k => (g k).isLt)
    (tagClosed_of_run hrun)
  obtain ⟨h, hh, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp hs)
  exact tagVals_injective e ▸ hh


end TagSolve


/-! ### A concrete disclosure with one arrangement (`μ = 1`)

Found with `p2wsh_tags.py`: random 8-tuples from `range(113)` (`random.Random(2026)`), kept when
`solve_tags` finds tags and `arrangements` returns 1. The first such tuple is used. -/

section ConcreteUnique

/-- The openings of the example, by position (pool places: place 0 is `C_1`). -/
def tagExample : Fin 8 → Fin 113 := ![58, 18, 112, 82, 90, 91, 73, 39]

/-- The tags of the example, by pin, as `solve_tags` returns them. -/
def tagExampleTags : Fin 3 → Fin 113 := ![107, 22, 2]

/-- The check accepts the example with the witness numbers `run` returns. -/
theorem tagPoolRun_example :
    (tagPoolRun (List.finRange 113) tagExample tagExampleTags).map (fun r => List.ofFn r.1)
      = some [60, 19, 110, 81, 87, 86, 69, 36] := by decide +kernel

theorem tagAccepts_example : TagAccepts 113 tagExample tagExampleTags := by decide +kernel

/-- **A released signature with one arrangement (`μ = 1`) exists.** For the disclosure of the
example, the released pair is the only pair of an order of the eight openings and an aim of the
three tags that the lock accepts. -/
theorem tagArrangementCount_example :
    tagArrangementCount 113 (univ.image tagExample) (univ.image tagExampleTags) = 1 :=
  tagArrangementCount_eq_of_search [58, 18, 112, 82, 90, 91, 73, 39] [107, 22, 2]
    [(tagExample, tagExampleTags)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simpa using isTagArrangement_self tagAccepts_example) (by simp)

/-- The example's tags are the only tag triple the check accepts for its order: `solve_tags`
has one answer. -/
theorem tagExample_tags :
    univ.filter (fun g => TagAccepts 113 tagExample g) = {tagExampleTags} :=
  tagAccepts_filter_of_solve [tagExampleTags] (by decide +kernel)
    (by simpa using tagAccepts_example)

/-- The example also has exactly one order. -/
theorem tagOrderCount_example :
    tagOrderCount 113 (univ.image tagExample) (univ.image tagExampleTags) = 1 :=
  le_antisymm (tagArrangementCount_example ▸ tagOrderCount_le _ _)
    (one_le_tagOrderCount tagAccepts_example)

end ConcreteUnique

/-! ### Cross-check against `p2wsh_tags.py`

Vectors exported from `qsb2/p2wsh_tags.py` (`N = 113`, schedule `'AllBlCllllf'`, joins `'422'`).
Vectors 1 to 20 are the first 20 draws of `random.Random(113).sample(range(113), 8)`. Vector 21
is selected: the first draw from `random.Random(7)` for which `solve_tags` finds tags and
`arrangements` returns three or more. Among 20,000 draws from `random.Random(7)`, no order had
two or more consistent tag triples, so no vector has that property. The script
`scripts/tag113_vectors.py` draws the vectors and writes the body of this section.

For each vector the Lean model gives the same answers as the script.

* `run`: for a vector with tags, `tagPoolRun` accepts the order and the tags `solve_tags`
  returns, with the witness numbers `run` returns (`_run`). For a vector without tags, it
  rejects the order with the first three values not in it, as `run` does (`_run`).
* `solve_tags`: the tag triples the check accepts for the order are exactly those found by
  the script's search (`_tags`): none, or the one `solve_tags` returns. The script searches
  with the enumeration of `tagSolve` and checks each candidate with `run`. The Lean statement
  is about every triple, so it would fail if the script's search missed one.
* `arrangements`: the number of pairs of an order of the eight openings and an aim of the three
  tags that the check accepts is the count `arrangements` returns (`_count`), and the pairs
  are those the script's search keeps. Vectors 3, 7, 13 and 19 have two arrangements, and
  vector 21 has three. -/

section CrossCheck

/-- Vector 1: `solve_tags` finds no tags. -/
def tagVec01 : Fin 8 → Fin 113 := ![3, 83, 111, 103, 92, 35, 2, 61]

theorem tagVec01_run : tagPoolRun (List.finRange 113) tagVec01 ![0, 1, 4] = none := by
  decide +kernel

theorem tagVec01_tags : univ.filter (fun g => TagAccepts 113 tagVec01 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 2: `solve_tags` finds no tags. -/
def tagVec02 : Fin 8 → Fin 113 := ![70, 44, 30, 55, 112, 3, 109, 8]

theorem tagVec02_run : tagPoolRun (List.finRange 113) tagVec02 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec02_tags : univ.filter (fun g => TagAccepts 113 tagVec02 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 3: tags `(58, 21, 24)`, 2 arrangements, witness numbers
`(40, 17, 74, 61, 35, 51, 38, 44)`. -/
def tagVec03 : Fin 8 → Fin 113 := ![38, 16, 76, 63, 36, 55, 43, 50]

/-- The tags of vector 3. -/
def tagVec03Tags : Fin 3 → Fin 113 := ![58, 21, 24]

theorem tagVec03_run :
    (tagPoolRun (List.finRange 113) tagVec03 tagVec03Tags).map (fun r => List.ofFn r.1)
      = some [40, 17, 74, 61, 35, 51, 38, 44] := by decide +kernel

theorem tagVec03_accepts : TagAccepts 113 tagVec03 tagVec03Tags := by decide +kernel

theorem tagVec03_tags : univ.filter (fun g => TagAccepts 113 tagVec03 g) = {tagVec03Tags} :=
  tagAccepts_filter_of_solve [tagVec03Tags] (by decide +kernel) (by simpa using tagVec03_accepts)

theorem tagVec03_count :
    tagArrangementCount 113 (univ.image tagVec03) (univ.image tagVec03Tags) = 2 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec03) (univ.image tagVec03Tags)
      ![38, 16, 76, 63, 36, 55, 43, 50] ![58, 21, 24] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagArrangement 113 (univ.image tagVec03) (univ.image tagVec03Tags)
      ![50, 38, 63, 43, 16, 36, 55, 76] ![58, 24, 21] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [38, 16, 76, 63, 36, 55, 43, 50] [58, 21, 24]
    [(![38, 16, 76, 63, 36, 55, 43, 50], ![58, 21, 24]),
    (![50, 38, 63, 43, 16, 36, 55, 76], ![58, 24, 21])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 4: `solve_tags` finds no tags. -/
def tagVec04 : Fin 8 → Fin 113 := ![24, 59, 49, 39, 93, 109, 4, 66]

theorem tagVec04_run : tagPoolRun (List.finRange 113) tagVec04 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec04_tags : univ.filter (fun g => TagAccepts 113 tagVec04 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 5: tags `(52, 2, 66)`, 1 arrangement, witness numbers
`(47, 23, 77, 94, 28, 72, 31, 73)`. -/
def tagVec05 : Fin 8 → Fin 113 := ![45, 22, 79, 97, 28, 77, 34, 82]

/-- The tags of vector 5. -/
def tagVec05Tags : Fin 3 → Fin 113 := ![52, 2, 66]

theorem tagVec05_run :
    (tagPoolRun (List.finRange 113) tagVec05 tagVec05Tags).map (fun r => List.ofFn r.1)
      = some [47, 23, 77, 94, 28, 72, 31, 73] := by decide +kernel

theorem tagVec05_accepts : TagAccepts 113 tagVec05 tagVec05Tags := by decide +kernel

theorem tagVec05_tags : univ.filter (fun g => TagAccepts 113 tagVec05 g) = {tagVec05Tags} :=
  tagAccepts_filter_of_solve [tagVec05Tags] (by decide +kernel) (by simpa using tagVec05_accepts)

theorem tagVec05_count :
    tagArrangementCount 113 (univ.image tagVec05) (univ.image tagVec05Tags) = 1 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec05) (univ.image tagVec05Tags)
      ![45, 22, 79, 97, 28, 77, 34, 82] ![52, 2, 66] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [45, 22, 79, 97, 28, 77, 34, 82] [52, 2, 66]
    [(![45, 22, 79, 97, 28, 77, 34, 82], ![52, 2, 66])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Vector 6: `solve_tags` finds no tags. -/
def tagVec06 : Fin 8 → Fin 113 := ![63, 87, 59, 21, 35, 52, 85, 24]

theorem tagVec06_run : tagPoolRun (List.finRange 113) tagVec06 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec06_tags : univ.filter (fun g => TagAccepts 113 tagVec06 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 7: tags `(16, 12, 47)`, 2 arrangements, witness numbers
`(25, 87, 4, 6, 53, 19, 81, 64)`. -/
def tagVec07 : Fin 8 → Fin 113 := ![24, 88, 2, 4, 57, 22, 90, 72]

/-- The tags of vector 7. -/
def tagVec07Tags : Fin 3 → Fin 113 := ![16, 12, 47]

theorem tagVec07_run :
    (tagPoolRun (List.finRange 113) tagVec07 tagVec07Tags).map (fun r => List.ofFn r.1)
      = some [25, 87, 4, 6, 53, 19, 81, 64] := by decide +kernel

theorem tagVec07_accepts : TagAccepts 113 tagVec07 tagVec07Tags := by decide +kernel

theorem tagVec07_tags : univ.filter (fun g => TagAccepts 113 tagVec07 g) = {tagVec07Tags} :=
  tagAccepts_filter_of_solve [tagVec07Tags] (by decide +kernel) (by simpa using tagVec07_accepts)

theorem tagVec07_count :
    tagArrangementCount 113 (univ.image tagVec07) (univ.image tagVec07Tags) = 2 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec07) (univ.image tagVec07Tags)
      ![24, 88, 2, 4, 57, 22, 90, 72] ![16, 12, 47] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagArrangement 113 (univ.image tagVec07) (univ.image tagVec07Tags)
      ![88, 90, 2, 4, 57, 22, 24, 72] ![16, 12, 47] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [24, 88, 2, 4, 57, 22, 90, 72] [16, 12, 47]
    [(![24, 88, 2, 4, 57, 22, 90, 72], ![16, 12, 47]),
    (![88, 90, 2, 4, 57, 22, 24, 72], ![16, 12, 47])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 8: tags `(70, 30, 27)`, 1 arrangement, witness numbers
`(96, 39, 67, 106, 75, 100, 16, 18)`. -/
def tagVec08 : Fin 8 → Fin 113 := ![95, 38, 67, 109, 78, 106, 16, 19]

/-- The tags of vector 8. -/
def tagVec08Tags : Fin 3 → Fin 113 := ![70, 30, 27]

theorem tagVec08_run :
    (tagPoolRun (List.finRange 113) tagVec08 tagVec08Tags).map (fun r => List.ofFn r.1)
      = some [96, 39, 67, 106, 75, 100, 16, 18] := by decide +kernel

theorem tagVec08_accepts : TagAccepts 113 tagVec08 tagVec08Tags := by decide +kernel

theorem tagVec08_tags : univ.filter (fun g => TagAccepts 113 tagVec08 g) = {tagVec08Tags} :=
  tagAccepts_filter_of_solve [tagVec08Tags] (by decide +kernel) (by simpa using tagVec08_accepts)

theorem tagVec08_count :
    tagArrangementCount 113 (univ.image tagVec08) (univ.image tagVec08Tags) = 1 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec08) (univ.image tagVec08Tags)
      ![95, 38, 67, 109, 78, 106, 16, 19] ![70, 30, 27] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [95, 38, 67, 109, 78, 106, 16, 19] [70, 30, 27]
    [(![95, 38, 67, 109, 78, 106, 16, 19], ![70, 30, 27])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Vector 9: `solve_tags` finds no tags. -/
def tagVec09 : Fin 8 → Fin 113 := ![3, 107, 21, 96, 60, 101, 10, 66]

theorem tagVec09_run : tagPoolRun (List.finRange 113) tagVec09 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec09_tags : univ.filter (fun g => TagAccepts 113 tagVec09 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 10: `solve_tags` finds no tags. -/
def tagVec10 : Fin 8 → Fin 113 := ![12, 66, 84, 77, 107, 100, 14, 27]

theorem tagVec10_run : tagPoolRun (List.finRange 113) tagVec10 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec10_tags : univ.filter (fun g => TagAccepts 113 tagVec10 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 11: `solve_tags` finds no tags. -/
def tagVec11 : Fin 8 → Fin 113 := ![41, 69, 78, 111, 76, 39, 17, 6]

theorem tagVec11_run : tagPoolRun (List.finRange 113) tagVec11 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec11_tags : univ.filter (fun g => TagAccepts 113 tagVec11 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 12: tags `(55, 63, 7)`, 1 arrangement, witness numbers
`(89, 59, 15, 83, 72, 79, 28, 72)`. -/
def tagVec12 : Fin 8 → Fin 113 := ![88, 59, 13, 85, 75, 84, 30, 79]

/-- The tags of vector 12. -/
def tagVec12Tags : Fin 3 → Fin 113 := ![55, 63, 7]

theorem tagVec12_run :
    (tagPoolRun (List.finRange 113) tagVec12 tagVec12Tags).map (fun r => List.ofFn r.1)
      = some [89, 59, 15, 83, 72, 79, 28, 72] := by decide +kernel

theorem tagVec12_accepts : TagAccepts 113 tagVec12 tagVec12Tags := by decide +kernel

theorem tagVec12_tags : univ.filter (fun g => TagAccepts 113 tagVec12 g) = {tagVec12Tags} :=
  tagAccepts_filter_of_solve [tagVec12Tags] (by decide +kernel) (by simpa using tagVec12_accepts)

theorem tagVec12_count :
    tagArrangementCount 113 (univ.image tagVec12) (univ.image tagVec12Tags) = 1 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec12) (univ.image tagVec12Tags)
      ![88, 59, 13, 85, 75, 84, 30, 79] ![55, 63, 7] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [88, 59, 13, 85, 75, 84, 30, 79] [55, 63, 7]
    [(![88, 59, 13, 85, 75, 84, 30, 79], ![55, 63, 7])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Vector 13: tags `(58, 69, 57)`, 2 arrangements, witness numbers
`(32, 59, 27, 16, 75, 96, 88, 18)`. -/
def tagVec13 : Fin 8 → Fin 113 := ![30, 60, 25, 13, 80, 103, 96, 19]

/-- The tags of vector 13. -/
def tagVec13Tags : Fin 3 → Fin 113 := ![58, 69, 57]

theorem tagVec13_run :
    (tagPoolRun (List.finRange 113) tagVec13 tagVec13Tags).map (fun r => List.ofFn r.1)
      = some [32, 59, 27, 16, 75, 96, 88, 18] := by decide +kernel

theorem tagVec13_accepts : TagAccepts 113 tagVec13 tagVec13Tags := by decide +kernel

theorem tagVec13_tags : univ.filter (fun g => TagAccepts 113 tagVec13 g) = {tagVec13Tags} :=
  tagAccepts_filter_of_solve [tagVec13Tags] (by decide +kernel) (by simpa using tagVec13_accepts)

theorem tagVec13_count :
    tagArrangementCount 113 (univ.image tagVec13) (univ.image tagVec13Tags) = 2 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec13) (univ.image tagVec13Tags)
      ![30, 60, 25, 13, 80, 103, 96, 19] ![58, 69, 57] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagArrangement 113 (univ.image tagVec13) (univ.image tagVec13Tags)
      ![96, 60, 13, 103, 30, 80, 25, 19] ![58, 57, 69] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [30, 60, 25, 13, 80, 103, 96, 19] [58, 69, 57]
    [(![30, 60, 25, 13, 80, 103, 96, 19], ![58, 69, 57]),
    (![96, 60, 13, 103, 30, 80, 25, 19], ![58, 57, 69])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 14: `solve_tags` finds no tags. -/
def tagVec14 : Fin 8 → Fin 113 := ![101, 35, 77, 39, 46, 30, 100, 8]

theorem tagVec14_run : tagPoolRun (List.finRange 113) tagVec14 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec14_tags : univ.filter (fun g => TagAccepts 113 tagVec14 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 15: `solve_tags` finds no tags. -/
def tagVec15 : Fin 8 → Fin 113 := ![81, 17, 112, 22, 96, 30, 62, 20]

theorem tagVec15_run : tagPoolRun (List.finRange 113) tagVec15 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec15_tags : univ.filter (fun g => TagAccepts 113 tagVec15 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 16: tags `(92, 12, 0)`, 1 arrangement, witness numbers
`(84, 77, 27, 39, 35, 42, 88, 28)`. -/
def tagVec16 : Fin 8 → Fin 113 := ![82, 76, 26, 39, 36, 46, 97, 31]

/-- The tags of vector 16. -/
def tagVec16Tags : Fin 3 → Fin 113 := ![92, 12, 0]

theorem tagVec16_run :
    (tagPoolRun (List.finRange 113) tagVec16 tagVec16Tags).map (fun r => List.ofFn r.1)
      = some [84, 77, 27, 39, 35, 42, 88, 28] := by decide +kernel

theorem tagVec16_accepts : TagAccepts 113 tagVec16 tagVec16Tags := by decide +kernel

theorem tagVec16_tags : univ.filter (fun g => TagAccepts 113 tagVec16 g) = {tagVec16Tags} :=
  tagAccepts_filter_of_solve [tagVec16Tags] (by decide +kernel) (by simpa using tagVec16_accepts)

theorem tagVec16_count :
    tagArrangementCount 113 (univ.image tagVec16) (univ.image tagVec16Tags) = 1 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec16) (univ.image tagVec16Tags)
      ![82, 76, 26, 39, 36, 46, 97, 31] ![92, 12, 0] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [82, 76, 26, 39, 36, 46, 97, 31] [92, 12, 0]
    [(![82, 76, 26, 39, 36, 46, 97, 31], ![92, 12, 0])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Vector 17: `solve_tags` finds no tags. -/
def tagVec17 : Fin 8 → Fin 113 := ![90, 1, 3, 52, 26, 75, 53, 73]

theorem tagVec17_run : tagPoolRun (List.finRange 113) tagVec17 ![0, 2, 4] = none := by
  decide +kernel

theorem tagVec17_tags : univ.filter (fun g => TagAccepts 113 tagVec17 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 18: tags `(20, 75, 38)`, 1 arrangement, witness numbers
`(24, 43, 27, 45, 6, 102, 42, 49)`. -/
def tagVec18 : Fin 8 → Fin 113 := ![23, 44, 27, 47, 4, 109, 49, 57]

/-- The tags of vector 18. -/
def tagVec18Tags : Fin 3 → Fin 113 := ![20, 75, 38]

theorem tagVec18_run :
    (tagPoolRun (List.finRange 113) tagVec18 tagVec18Tags).map (fun r => List.ofFn r.1)
      = some [24, 43, 27, 45, 6, 102, 42, 49] := by decide +kernel

theorem tagVec18_accepts : TagAccepts 113 tagVec18 tagVec18Tags := by decide +kernel

theorem tagVec18_tags : univ.filter (fun g => TagAccepts 113 tagVec18 g) = {tagVec18Tags} :=
  tagAccepts_filter_of_solve [tagVec18Tags] (by decide +kernel) (by simpa using tagVec18_accepts)

theorem tagVec18_count :
    tagArrangementCount 113 (univ.image tagVec18) (univ.image tagVec18Tags) = 1 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec18) (univ.image tagVec18Tags)
      ![23, 44, 27, 47, 4, 109, 49, 57] ![20, 75, 38] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [23, 44, 27, 47, 4, 109, 49, 57] [20, 75, 38]
    [(![23, 44, 27, 47, 4, 109, 49, 57], ![20, 75, 38])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Vector 19: tags `(7, 20, 2)`, 2 arrangements, witness numbers
`(57, 75, 41, 70, 64, 19, 28, 98)`. -/
def tagVec19 : Fin 8 → Fin 113 := ![56, 76, 41, 72, 67, 21, 32, 108]

/-- The tags of vector 19. -/
def tagVec19Tags : Fin 3 → Fin 113 := ![7, 20, 2]

theorem tagVec19_run :
    (tagPoolRun (List.finRange 113) tagVec19 tagVec19Tags).map (fun r => List.ofFn r.1)
      = some [57, 75, 41, 70, 64, 19, 28, 98] := by decide +kernel

theorem tagVec19_accepts : TagAccepts 113 tagVec19 tagVec19Tags := by decide +kernel

theorem tagVec19_tags : univ.filter (fun g => TagAccepts 113 tagVec19 g) = {tagVec19Tags} :=
  tagAccepts_filter_of_solve [tagVec19Tags] (by decide +kernel) (by simpa using tagVec19_accepts)

theorem tagVec19_count :
    tagArrangementCount 113 (univ.image tagVec19) (univ.image tagVec19Tags) = 2 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec19) (univ.image tagVec19Tags)
      ![56, 76, 41, 72, 67, 21, 32, 108] ![7, 20, 2] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagArrangement 113 (univ.image tagVec19) (univ.image tagVec19Tags)
      ![21, 41, 76, 72, 67, 56, 32, 108] ![7, 20, 2] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [56, 76, 41, 72, 67, 21, 32, 108] [7, 20, 2]
    [(![56, 76, 41, 72, 67, 21, 32, 108], ![7, 20, 2]),
    (![21, 41, 76, 72, 67, 56, 32, 108], ![7, 20, 2])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- Vector 20: `solve_tags` finds no tags. -/
def tagVec20 : Fin 8 → Fin 113 := ![59, 105, 99, 30, 20, 79, 25, 61]

theorem tagVec20_run : tagPoolRun (List.finRange 113) tagVec20 ![0, 1, 2] = none := by
  decide +kernel

theorem tagVec20_tags : univ.filter (fun g => TagAccepts 113 tagVec20 g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)

/-- Vector 21: tags `(47, 51, 16)`, 3 arrangements, witness numbers
`(56, 53, 10, 31, 12, 63, 47, 7)`.
Selected: the first draw from `random.Random(7)` with three or more arrangements. -/
def tagVec21 : Fin 8 → Fin 113 := ![55, 53, 8, 30, 11, 70, 54, 7]

/-- The tags of vector 21. -/
def tagVec21Tags : Fin 3 → Fin 113 := ![47, 51, 16]

theorem tagVec21_run :
    (tagPoolRun (List.finRange 113) tagVec21 tagVec21Tags).map (fun r => List.ofFn r.1)
      = some [56, 53, 10, 31, 12, 63, 47, 7] := by decide +kernel

theorem tagVec21_accepts : TagAccepts 113 tagVec21 tagVec21Tags := by decide +kernel

theorem tagVec21_tags : univ.filter (fun g => TagAccepts 113 tagVec21 g) = {tagVec21Tags} :=
  tagAccepts_filter_of_solve [tagVec21Tags] (by decide +kernel) (by simpa using tagVec21_accepts)

theorem tagVec21_count :
    tagArrangementCount 113 (univ.image tagVec21) (univ.image tagVec21Tags) = 3 := by
  have p1 : IsTagArrangement 113 (univ.image tagVec21) (univ.image tagVec21Tags)
      ![55, 53, 8, 30, 11, 70, 54, 7] ![47, 51, 16] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p2 : IsTagArrangement 113 (univ.image tagVec21) (univ.image tagVec21Tags)
      ![55, 53, 8, 7, 30, 70, 54, 11] ![47, 51, 16] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  have p3 : IsTagArrangement 113 (univ.image tagVec21) (univ.image tagVec21Tags)
      ![55, 53, 7, 11, 70, 30, 54, 8] ![47, 16, 51] :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  refine tagArrangementCount_eq_of_search [55, 53, 8, 30, 11, 70, 54, 7] [47, 51, 16]
    [(![55, 53, 8, 30, 11, 70, 54, 7], ![47, 51, 16]),
    (![55, 53, 8, 7, 30, 70, 54, 11], ![47, 51, 16]),
    (![55, 53, 7, 11, 70, 30, 54, 8], ![47, 16, 51])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

end CrossCheck


/-! ### The forgery bound with pairs in place of `h!` -/

section ForgeryBound

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
variable (C : CurveData q E)

open scoped Classical in
/-- **The chained-digest bound over orders.** For a disclosure `(G, Tg)`, the digest vectors out
of `q^9` that some arrangement accepts number at most
`(orders) (∏ 4 L_i) q + ∑_i (8)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(7 - i)`. It is
`relaxed_alpha_assign` applied to the orders `f` that have an accepted aim `g`. -/
theorem relaxed_alpha_tagged_orders (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTagArrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ tagOrderCount N G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 8, Nat.descFactorial 8 ((i : ℕ) + 1)
            * (∏ j : Fin 8, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (8 - 1 - (i : ℕ)) := by
  by_cases hG : G.card = 8
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin 8 → Fin N => ∃ g, IsTagArrangement N G Tg f g)
      (fun f hf => by
        obtain ⟨g, hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (card_le_card ?_) h1
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, g, hf, hacc⟩ := hz.2
    exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, g, hf⟩, hacc⟩
  · have hempty : (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTagArrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, g, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- **Chained-digest forgery bound of the 113-commitment lock** (form of Appendix B, last
paragraph): with `μ = tagArrangementCount N G Tg` pairs, the accepted digest vectors out of `q^9`
number at most `μ (∏ 4 L_i) q + ∑_i (8)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(7 - i)`. -/
theorem relaxed_alpha_tagged (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTagArrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ tagArrangementCount N G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 8, Nat.descFactorial 8 ((i : ℕ) + 1)
            * (∏ j : Fin 8, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (8 - 1 - (i : ℕ)) := by
  refine le_trans (relaxed_alpha_tagged_orders C hq hfr hneg D hL s y0 y1 G Tg) ?_
  have := tagOrderCount_le G Tg
  gcongr

open scoped Classical in
/-- Probability form of `relaxed_alpha_tagged`:
`α ≤ μ ∏ p_i + ∑_i (8)_{i+1} (∏_{j<i} p_j) Δ_i`. -/
theorem relaxed_alpha_tagged_prob (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    ((univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTagArrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (q : ℚ) ^ 9
      ≤ tagArrangementCount N G Tg * ∏ i, pD C (D i)
        + ∑ i : Fin 8, (Nat.descFactorial 8 ((i : ℕ) + 1) : ℚ)
            * (∏ j : Fin 8, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  rw [← arranged_count_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast relaxed_alpha_tagged C hq hfr hneg D hL s y0 y1 G Tg) (by positivity)

end ForgeryBound

/-! ### secp256k1 forgery targets

The certificates `ppt_target_80`, `ppt_target_88`, `ppt_target_95` and `ppt_target_96` of
`MultiPins.lean` depend only on `μ` and the lengths, so they serve this lock unchanged. The
64- and 72-bit rows (`D_1 = 58` and `57`, `μ = 1`) are added here. -/

/-- The 64-bit lengths: `D = (58, 59, …, 59)`. -/
def tag113D64 : Fin 8 → ℕ := ![58, 59, 59, 59, 59, 59, 59, 59]

/-- The 72-bit lengths: `D = (57, 59, …, 59)`. -/
def tag113D72 : Fin 8 → ℕ := ![57, 59, 59, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **The 64.00-bit forgery target.** With `μ = 1` and `D = (58, 59, …, 59)`,
`α ≈ 2^(-63.99999984)`, certified as `2^(-64.000) < α-bound < 2^(-63.999)`. -/
theorem tag113_target_64 :
    arrNum 1 tag113D64 ^ 1000 * 2 ^ 63999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 tag113D64 ^ 1000 * 2 ^ 64000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The 72.00-bit forgery target.** With `μ = 1` and `D = (57, 59, …, 59)`,
`α ≈ 2^(-71.99999983)`, certified as `2^(-72.000) < α-bound < 2^(-71.999)`. -/
theorem tag113_target_72 :
    arrNum 1 tag113D72 ^ 1000 * 2 ^ 71999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 tag113D72 ^ 1000 * 2 ^ 72000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The exceptional terms at 64 and 72 bits: `2^(-87.123) < exc(D64) < 2^(-87.122)` and
`2^(-95.028) < exc(D72) < 2^(-95.027)`. -/
theorem tag113_exc_terms :
    (arrExc tag113D64 ^ 1000 * 2 ^ 87122 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrExc tag113D64 ^ 1000 * 2 ^ 87123)
    ∧ (arrExc tag113D72 ^ 1000 * 2 ^ 95027 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrExc tag113D72 ^ 1000 * 2 ^ 95028) := by decide +kernel

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- secp256k1 forgery bound for the 113-commitment lock. -/
theorem tagged_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTagArrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrNum (tagArrangementCount N G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_tagged C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
theorem tagged_forgery_lt (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N))
    (A : ℕ) (hA : tagArrangementCount N G Tg ≤ A) (k e : ℕ)
    (hnum : arrNum A D ^ k * 2 ^ e < (secpQ ^ 9) ^ k) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, ∃ g : Fin 3 → Fin N, IsTagArrangement N G Tg f g ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ k * 2 ^ e < 1 := by
  have hb : 0 < secpQ ^ 9 := pow_pos secpQ_pos _
  have e' : ((secpQ ^ 9 : ℕ) : ℚ) = (secpQ : ℚ) ^ 9 := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := tagged_secp C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (tagArrangementCount N G Tg) D ≤ arrNum A D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) k)

open scoped Classical in
/-- **64 bits:** any `μ = 1` disclosure of the 113-commitment lock at `D = (58, 59, …, 59)` has
per-trial forgery probability `α < 2^(-63.999)`. -/
theorem tag113_forgery_64 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tag113D64 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 63999 < 1 :=
  tagged_forgery_lt C hr hc tag113D64 (by decide) s y0 y1 G Tg 1 hA 1000 63999
    tag113_target_64.1

open scoped Classical in
/-- **72 bits:** any `μ = 1` disclosure of the 113-commitment lock at `D = (57, 59, …, 59)` has
per-trial forgery probability `α < 2^(-71.999)`. -/
theorem tag113_forgery_72 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts C (tag113D72 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 71999 < 1 :=
  tagged_forgery_lt C hr hc tag113D72 (by decide) s y0 y1 G Tg 1 hA 1000 71999
    tag113_target_72.1

open scoped Classical in
/-- **80 bits:** any `μ = 1` disclosure of the 113-commitment lock at `D = (56, 59, …, 59)` has
per-trial forgery probability `α < 2^(-79.999)`. -/
theorem tag113_forgery_80 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts C (pptD80 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tagged_forgery_lt C hr hc pptD80 (by decide) s y0 y1 G Tg 1 hA 1000 79999 ppt_target_80.1

open scoped Classical in
/-- **88 bits:** any `μ = 1` disclosure of the 113-commitment lock at `D = (55, 59, …, 59)` has
per-trial forgery probability `α < 2^(-87.999)`. -/
theorem tag113_forgery_88 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts C (pptD88 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 87999 < 1 :=
  tagged_forgery_lt C hr hc pptD88 (by decide) s y0 y1 G Tg 1 hA 1000 87999 ppt_target_88.1

open scoped Classical in
/-- **95 bits:** any `μ ≤ 2` disclosure of the 113-commitment lock at `D = (54, 59, …, 59)` has
per-trial forgery probability `α < 2^(-94.999)`. -/
theorem tag113_forgery_95 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 2) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts C (pptD96 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 94999 < 1 :=
  tagged_forgery_lt C hr hc pptD96 (by decide) s y0 y1 G Tg 2 hA 1000 94999 ppt_target_95.1

open scoped Classical in
/-- **96 bits:** any `μ = 1` disclosure of the 113-commitment lock at `D = (54, 59, …, 59)` has
per-trial forgery probability `α < 2^(-95.999)`. -/
theorem tag113_forgery_96 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 113 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 113))
    (hA : tagArrangementCount 113 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, IsTagArrangement 113 G Tg f g ∧
          ∀ i, RelaxedAccepts C (pptD96 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 95999 < 1 :=
  tagged_forgery_lt C hr hc pptD96 (by decide) s y0 y1 G Tg 1 hA 1000 95999 ppt_target_96.1

end Model

/-! ### Packing condition, `(113)_8`, and raw nonce counts -/

/-- The sufficient packing condition `4 N (L + 1) < q` holds for `N = 113` and `L = L_31`
(`D = 59`), with `0.179` to `0.180` bits of room: `2^0.179 < q / (4 · 113 · 2^247) < 2^0.180`. -/
theorem tag113_packing_condition :
    4 * 113 * (Lmax 31 + 1) < secpQ ∧ 4 * 113 * (Lmax 31 + 1) = 4 * 113 * 2 ^ 247
    ∧ (4 * 113 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 179 < secpQ ^ 1000
    ∧ secpQ ^ 1000 < (4 * 113 * (Lmax 31 + 1)) ^ 1000 * 2 ^ 180 := by
  decide +kernel

/-- `(113)_8 = 20632508204394240 ≈ 2^54.20` (`2^54.19 < (113)_8 < 2^54.20`). -/
theorem tag113_falling_factorial :
    Nat.descFactorial 113 8 = 20632508204394240
    ∧ 2 ^ 5419 < Nat.descFactorial 113 8 ^ 100
    ∧ Nat.descFactorial 113 8 ^ 100 < 2 ^ 5420 := by decide +kernel

/-- `(113)_8 ∏_i a_i`, times `q^8`, before the empirical factor `p_tot`. -/
def tag113RawThetaNum (D : Fin 8 → ℕ) : ℕ :=
  Nat.descFactorial 113 8 * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

set_option maxRecDepth 100000 in
/-- **Raw nonce counts before the empirical factor `p_tot`:** `1 / ((113)_8 ∏ a_i)` lies in
`(2^9.849, 2^9.850)`, `(2^17.849, 2^17.850)`, `(2^25.849, 2^25.850)`, `(2^33.849, 2^33.850)` and
`(2^41.849, 2^41.850)` at `D_1 = 58, 57, 56, 55, 54`. Dividing by the simulated part kept
(`p_tot ≈ 0.3274` at `μ = 1`, 60,000 draws, not proved) gives the signer's tries of
`docs/tags.md` (`2^11.46`, `2^19.46`, `2^27.46`, `2^35.46`). -/
theorem tag113_raw_nonce_counts :
    (tag113RawThetaNum tag113D64 ^ 1000 * 2 ^ 9849 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < tag113RawThetaNum tag113D64 ^ 1000 * 2 ^ 9850)
    ∧ (tag113RawThetaNum tag113D72 ^ 1000 * 2 ^ 17849 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < tag113RawThetaNum tag113D72 ^ 1000 * 2 ^ 17850)
    ∧ (tag113RawThetaNum pptD80 ^ 1000 * 2 ^ 25849 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < tag113RawThetaNum pptD80 ^ 1000 * 2 ^ 25850)
    ∧ (tag113RawThetaNum pptD88 ^ 1000 * 2 ^ 33849 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < tag113RawThetaNum pptD88 ^ 1000 * 2 ^ 33850)
    ∧ (tag113RawThetaNum pptD96 ^ 1000 * 2 ^ 41849 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < tag113RawThetaNum pptD96 ^ 1000 * 2 ^ 41850) := by decide +kernel


/-! ### Resource counts, sizes and fees

Every figure below was recomputed from the script that `script_of` of `p2wsh_tags.py` builds at
levels 64, 72, 80 and 88 (2,686 bytes, 201 counted operations). -/

/-- Bytes of the push of a depth `d` (`1 ≤ d < 2^15`): `OP_1`–`OP_16` take 1 byte, a one-byte
`CScriptNum` (below 128) 2 bytes, a two-byte one 3 bytes. -/
def pushNumLen (d : ℕ) : ℕ := if d ≤ 16 then 1 else if d < 128 then 2 else 3

/-- The pick code after the 113 pushes, block by block in the script's order: the fixed depths of
the block and its counted operations (each one byte). Pin 1 is
`<143> OP_ROLL <119> OP_ROLL <115> OP_ROLL OP_3DUP OP_SUB OP_SUB OP_ROLL <155> OP_ROLL OP_RIPEMD160
OP_EQUALVERIFY`; pins 2 and 3 have `OP_2DUP OP_SUB OP_ABS` and two fetches; a position is
`OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`; position 8 fetches its own number first. -/
def tag113Blocks : List (List ℕ × ℕ) :=
  [([143, 119, 115, 155], 10), ([115], 4), ([117], 4), ([134, 120, 149], 9), ([120], 4),
   ([127, 123, 145], 9), ([123], 4), ([125], 4), ([127], 4), ([129], 4), ([131, 132], 5)]

/-- Bytes of one block: its pushes and its operations. -/
def blockBytes (b : List ℕ × ℕ) : ℕ := (b.1.map pushNumLen).sum + b.2

/-- **The 19 fixed depths, 61 operations and 107 bytes of the pick code.** Pins take
`10 + 9 + 9 = 28` operations and `20 + 17 + 16 = 53` bytes; the eight positions take
`7 · 4 + 5 = 33` operations and `6 · 6 + 7 + 11 = 54` bytes. -/
theorem tag113_blocks :
    (tag113Blocks.map (·.1)).flatten
      = [143, 119, 115, 155, 115, 117, 134, 120, 149, 120, 127, 123, 145, 123, 125, 127, 129,
        131, 132]
    ∧ tag113Blocks.map (·.2) = [10, 4, 4, 9, 4, 9, 4, 4, 4, 4, 5]
    ∧ (tag113Blocks.map (·.2)).sum = 61
    ∧ tag113Blocks.map blockBytes = [20, 6, 6, 17, 6, 16, 6, 6, 6, 7, 11]
    ∧ (tag113Blocks.map blockBytes).sum = 107 := by decide

/-- Counted operations for 8 positions (33), 3 pins (28), a pool of `N` commitments
(`⌈(N - 11)/2⌉` drops), 8 ECDSA blocks (88) and the final `OP_CHECKSIG`. -/
def tag113Ops (N : ℕ) : ℕ := (7 * 4 + 5) + (10 + 9 + 9) + (N - 11 + 1) / 2 + 8 * 11 + 1

/-- Operation breakdown: selections `7 · 4 + 5 = 33`, pins `10 + 9 + 9 = 28`, 51 `OP_2DROP`s for
the `113 - 11 = 102` commitments left, 8 ECDSA blocks of 11 (88), and `OP_CHECKSIG` (1): 201. -/
theorem tag113_ops_table :
    7 * 4 + 5 = 33
    ∧ 10 + 9 + 9 = 28
    ∧ 113 - 8 - 3 = 102 ∧ (102 + 1) / 2 = 51
    ∧ 8 * 11 = 88
    ∧ 33 + 28 + 51 + 88 + 1 = 201 := by norm_num

/-- `N = 113` is the largest pool within the 201-operation limit for this layout, hitting 201
exactly. -/
theorem tag113_max_commitments (N : ℕ) (hN : 11 ≤ N) :
    (tag113Ops N ≤ 201 ↔ N ≤ 113) ∧ tag113Ops 113 = 201 := by
  unfold tag113Ops
  omega

/-- Script bytes: 113 pushes of 21 bytes (2,373), the pick code (107), 51 `OP_2DROP`s (51),
8 ECDSA blocks of 15 bytes (120), and the pubkey push and final check (35): 2,686 bytes. -/
theorem tag113_bytes :
    113 * 21 = 2373
    ∧ 6 * 6 + 7 + 11 = 54
    ∧ 20 + 17 + 16 = 53
    ∧ 54 + 53 = 107
    ∧ 8 * 15 = 120
    ∧ 2373 + 107 + 51 + 120 + 35 = 2686 := by norm_num

/-- Witness items (`1 + 3 + 5 · 8 = 44`) and ECDSA signature checks (`4 · 8 + 1 = 33`). -/
theorem tag113_witness_items :
    1 + 3 + 5 * 8 = 44 ∧ 4 * 8 + 1 = 33 := by norm_num

/-- On the 113-commitment pool every witness number of an accepted run is below 128, so it takes
one byte (and its length byte one more). -/
theorem tag113_numbers_lt {es : Fin 8 → Fin 113} {ts : Fin 3 → Fin 113} {w : Fin 8 → ℕ}
    {rest : List (Fin 113)} (h : tagPoolRun (List.finRange 113) es ts = some (w, rest))
    (ℓ : Fin 8) : w ℓ < 128 := by
  have := tagPoolRun_numbers_le h ℓ
  rw [List.length_finRange] at this
  omega

/-- **Transaction sizes.** A group `T A Σ B w` takes `1 + (33 + 1) + (60 + 1) + (33 + 1) + (1 + 1)
= 132` bytes besides the `D_ℓ` bytes of `T` (the openings are 60 bytes, the numbers one byte by
`tag113_numbers_lt`), and a tag 33. At `D_1 = 54, 55, 56, 57, 58`: groups and tags 1,622 to
1,626 bytes, witness at most 4,385 to 4,389, weight at most 4,887 to 4,891, and 1,222, 1,222,
1,223, 1,223 and 1,223 vbytes. Without the 43-byte `OP_RETURN` output at `D_1 = 54`: weight
4,715, 1,179 vbytes. -/
theorem tag113_witness_sizes :
    1 + (33 + 1) + (60 + 1) + (33 + 1) + (1 + 1) = 132
    -- 95/96-bit rows (D_1 = 54)
    ∧ (54 + 7 * 59 + 8 * 132 + 3 * 33 = 1622
      ∧ 1 + 73 + 1622 + (3 + 2686) = 4385
      ∧ 4 * 125 + 2 + 4385 = 4887
      ∧ (4887 + 3) / 4 = 1222)
    -- 88-bit row (D_1 = 55)
    ∧ (55 + 7 * 59 + 8 * 132 + 3 * 33 = 1623
      ∧ 1 + 73 + 1623 + (3 + 2686) = 4386
      ∧ 4 * 125 + 2 + 4386 = 4888
      ∧ (4888 + 3) / 4 = 1222)
    -- 80-bit row (D_1 = 56)
    ∧ (56 + 7 * 59 + 8 * 132 + 3 * 33 = 1624
      ∧ 1 + 73 + 1624 + (3 + 2686) = 4387
      ∧ 4 * 125 + 2 + 4387 = 4889
      ∧ (4889 + 3) / 4 = 1223)
    -- 72-bit row (D_1 = 57)
    ∧ (57 + 7 * 59 + 8 * 132 + 3 * 33 = 1625
      ∧ 1 + 73 + 1625 + (3 + 2686) = 4388
      ∧ 4 * 125 + 2 + 4388 = 4890
      ∧ (4890 + 3) / 4 = 1223)
    -- 64-bit row (D_1 = 58)
    ∧ (58 + 7 * 59 + 8 * 132 + 3 * 33 = 1626
      ∧ 1 + 73 + 1626 + (3 + 2686) = 4389
      ∧ 4 * 125 + 2 + 4389 = 4891
      ∧ (4891 + 3) / 4 = 1223)
    -- D_1 = 54 without the 43-byte OP_RETURN output
    ∧ (4 * (125 - 43) + 2 + 4385 = 4715
      ∧ (4715 + 3) / 4 = 1179) := by norm_num

/-- **Fees at 2.3 sat/vbyte, rounded up:** 99 satoshis for the 43-byte P2WSH funding output
(unchanged), 2,811 satoshis for 1,222 vbytes (`D_1 = 54, 55`) and 2,813 for 1,223 vbytes
(`D_1 = 56, 57, 58`). -/
theorem tag113_fees :
    (23 * 43 + 9) / 10 = 99
    ∧ (23 * 1222 + 9) / 10 = 2811
    ∧ (23 * 1223 + 9) / 10 = 2813 := by norm_num

/-! ### Stack depths: a symbolic run of the pick code

The witness and the pool are run through the 19 fixed fetches, the joins and the 11 variable
`OP_ROLL`s on symbolic items. Pool entries are all the same item `pool`, so one symbolic run
stands for every choice of pool depths: a variable `OP_ROLL` with an argument in the pool gives
the same stack whichever entry it takes (`tag113_rolls_shape`, part 2).

**What the arithmetic model proves, and what it does not.** At each variable `OP_ROLL` exactly
`u_ℓ` numbers lie above the pool for a position and `3, 3, 4` for the pins
(`tag113_symbolic_depths`), and they are the copies of witness numbers and nothing else. So an
argument `x` reaches pool depth `x - u` when `u ≤ x < u + P`; `tagPoolRunDepth` takes exactly this
depth. An argument `x < u` brings one of those numbers to the top (`tag113_rolls_shape`, part 1):
the model rejects it (a negative depth in `takeAtIdx`), and the script rejects it because the
next `OP_EQUALVERIFY` compares that number, at most four bytes, with the 20-byte output of
`OP_RIPEMD160` or `OP_HASH160`. That byte-length argument is not proved here: Script numbers
and digests are not modelled in this file, and the argument is the paper's (Appendix D). Likewise
an argument `x ≥ u + P` lands on a witness item under the pool (part 3); the model rejects it (out
of range in `takeAtIdx`), and its exclusion in the script is again argued in the paper and not
formalized. -/

section StackLayout

/-- Symbolic stack items of the 113-commitment lock. `num ℓ` is the witness number `w_ℓ` (and
its copies), `joined k` pin `k`'s joined number, `pool` an entry of the pool, `taken` a commitment
rolled out of the pool and waiting for its digest check. -/
inductive TagItem : Type
  | sigOrd
  | tag (k : ℕ)
  | shortSig (ℓ : ℕ)
  | pubA (ℓ : ℕ)
  | opening (ℓ : ℕ)
  | pubB (ℓ : ℕ)
  | num (ℓ : ℕ)
  | joined (k : ℕ)
  | pool
  | taken
  deriving DecidableEq

/-- Numbers: the witness numbers and the joined numbers. -/
def TagItem.isNum : TagItem → Bool
  | .num _ => true
  | .joined _ => true
  | _ => false

/-- The 44-item witness, top of stack first: for `ℓ = 1, …, 8` the group `w_ℓ B_ℓ Σ_ℓ A_ℓ T_ℓ`,
then `tag_3, tag_2, tag_1, sig_ord` (bottom). -/
def tag113Witness : List TagItem :=
  let grp (ℓ : ℕ) : List TagItem := [.num ℓ, .pubB ℓ, .opening ℓ, .pubA ℓ, .shortSig ℓ]
  grp 1 ++ grp 2 ++ grp 3 ++ grp 4 ++ grp 5 ++ grp 6 ++ grp 7 ++ grp 8 ++
    [.tag 3, .tag 2, .tag 1, .sigOrd]

/-- The stack after the 113 pushes `C_113, …, C_1`. -/
def tag113InitStack : List TagItem := List.replicate 113 .pool ++ tag113Witness

/-- The 33 items the eight ECDSA blocks and the final `OP_CHECKSIG` expect. -/
def tag113EcdsaStack : List TagItem :=
  let egrp (ℓ : ℕ) : List TagItem := [.pubB ℓ, .opening ℓ, .pubA ℓ, .shortSig ℓ]
  egrp 1 ++ egrp 2 ++ egrp 3 ++ egrp 4 ++ egrp 5 ++ egrp 6 ++ egrp 7 ++ egrp 8 ++ [.sigOrd]

/-- Items above the pool. -/
def aboveOf (st : List TagItem) : List TagItem := st.takeWhile (· != .pool)

/-- What the run records: for each fixed fetch `(d, t, n, P)` (its depth, the items and the
numbers above the pool, the pool's size), and the stack at each variable `OP_ROLL` once its
argument is popped. -/
structure TagLog where
  fetches : List (ℕ × ℕ × ℕ × ℕ)
  rolls : List (List TagItem)

/-- A fixed fetch `<d> OP_ROLL` (or `OP_PICK`) that must find `want`. -/
def symFetch (want : TagItem) (pick : Bool) (d : ℕ) (s : TagLog × List TagItem) :
    Option (TagLog × List TagItem) :=
  match s.2[d]? with
  | none => none
  | some x =>
    if x = want then
      some ({ s.1 with fetches := s.1.fetches ++
          [(d, (aboveOf s.2).length, ((aboveOf s.2).filter TagItem.isNum).length,
            s.2.count .pool)] },
        x :: if pick then s.2 else s.2.eraseIdx d)
    else none

/-- A variable `OP_ROLL` whose argument `arg` is on top: the argument is popped, and the first
pool entry (at depth `u`, the items above the pool) is rolled to the top as `taken`. -/
def symVar (arg : TagItem) (s : TagLog × List TagItem) : Option (TagLog × List TagItem) :=
  match s.2 with
  | x :: rest =>
    if x = arg ∧ rest[(aboveOf rest).length]? = some .pool then
      some ({ s.1 with rolls := s.1.rolls ++ [rest] },
        .taken :: rest.eraseIdx (aboveOf rest).length)
    else none
  | [] => none

/-- `OP_RIPEMD160 OP_EQUALVERIFY` or `OP_HASH160 OP_EQUALVERIFY`: the digest of the top item is
compared with the rolled-out commitment under it; both leave. -/
def symDigest (s : TagLog × List TagItem) : Option (TagLog × List TagItem) :=
  match s.2 with
  | _ :: .taken :: rest => some (s.1, rest)
  | _ => none

/-- `OP_3DUP OP_SUB OP_SUB` (pin 1) or `OP_2DUP OP_SUB OP_ABS` (pins 2 and 3): the copies stay,
the joined number goes on top. -/
def symJoin (k copies : ℕ) (s : TagLog × List TagItem) : Option (TagLog × List TagItem) :=
  if (s.2.take copies).all TagItem.isNum ∧ copies ≤ s.2.length then
    some (s.1, .joined k :: s.2)
  else none

/-- A position's lookup `OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. -/
def symLookup (ℓ d : ℕ) (s : TagLog × List TagItem) : Option (TagLog × List TagItem) :=
  (symVar (.num ℓ) s).bind (symFetch (.opening ℓ) true d) |>.bind symDigest

/-- Symbolic execution of the shared eight-position layout. The depth below the commitments
is fixed at each fetch, so the script builder adds that offset to the initial pool size.
Cleanup emits one OP_2DROP per pair and an OP_DROP if one commitment remains. -/
def tagLayoutSymRun (poolSize : ℕ) : Option (TagLog × List TagItem) := do
  let s : TagLog × List TagItem := (⟨[], []⟩, List.replicate poolSize .pool ++ tag113Witness)
  -- pin 1
  let s ← symFetch (.num 7) false (poolSize + 30) s
  let s ← symFetch (.num 2) false (poolSize + 6) s
  let s ← symFetch (.num 1) false (poolSize + 2) s
  let s ← symJoin 1 3 s
  let s ← symVar (.joined 1) s
  let s ← symFetch (.tag 1) false (poolSize + 42) s
  let s ← symDigest s
  -- positions 1, 2
  let s ← symLookup 1 (poolSize + 2) s
  let s ← symLookup 2 (poolSize + 4) s
  -- pin 2
  let s ← symFetch (.num 6) false (poolSize + 21) s
  let s ← symFetch (.num 3) false (poolSize + 7) s
  let s ← symJoin 2 2 s
  let s ← symVar (.joined 2) s
  let s ← symFetch (.tag 2) false (poolSize + 36) s
  let s ← symDigest s
  -- position 3
  let s ← symLookup 3 (poolSize + 7) s
  -- pin 3
  let s ← symFetch (.num 5) false (poolSize + 14) s
  let s ← symFetch (.num 4) false (poolSize + 10) s
  let s ← symJoin 3 2 s
  let s ← symVar (.joined 3) s
  let s ← symFetch (.tag 3) false (poolSize + 32) s
  let s ← symDigest s
  -- positions 4 to 7
  let s ← symLookup 4 (poolSize + 10) s
  let s ← symLookup 5 (poolSize + 12) s
  let s ← symLookup 6 (poolSize + 14) s
  let s ← symLookup 7 (poolSize + 16) s
  -- position 8: its own number first
  let s ← symFetch (.num 8) false (poolSize + 18) s
  let s ← symLookup 8 (poolSize + 19) s
  let remaining := poolSize - 11
  if (s.2.take remaining).all (· == .pool) ∧ remaining ≤ s.2.length then
    some (s.1, s.2.drop remaining)
  else
    none

/-- The upstream 113-entry instance, with 51 OP_2DROPs at cleanup. -/
def tag113SymRun : Option (TagLog × List TagItem) := tagLayoutSymRun 113

/-- The 19 fixed fetches as `(d, t, n, P)`: depth, items above the pool, numbers above the pool,
pool size. -/
def tag113Fetches : List (ℕ × ℕ × ℕ × ℕ) :=
  [(143, 0, 0, 113), (119, 1, 1, 113), (115, 2, 2, 113), (155, 4, 3, 112), (115, 3, 2, 111),
   (117, 2, 1, 110), (134, 1, 1, 110), (120, 2, 2, 110), (149, 4, 3, 109), (120, 3, 2, 108),
   (127, 2, 2, 108), (123, 3, 3, 108), (145, 5, 4, 107), (123, 4, 3, 106), (125, 3, 2, 105),
   (127, 2, 1, 104), (129, 1, 0, 103), (131, 0, 0, 103), (132, 1, 0, 102)]

/-- **All 19 fixed depths fetch their intended witness item**, the 11 variable `OP_ROLL`s find
in turn `3, 2, 1, 3, 2, 4, 3, 2, 1, 0, 0` numbers above the pool (pin 1, positions 1–2, pin 2,
position 3, pin 3, positions 4–8: the constants `3, 3, 4` and `u = (2, 1, 2, 3, 2, 1, 0, 0)`),
with pools of `113, …, 103` entries, those numbers are exactly the copies listed, and the run
leaves the 33 items the ECDSA blocks expect. -/
theorem tag113_symbolic_depths :
    tag113Witness.length = 44
    ∧ (tag113SymRun.map fun r => r.1.fetches) = some tag113Fetches
    ∧ (tag113SymRun.map fun r => r.1.rolls.map fun st => (aboveOf st).length)
        = some [3, 2, 1, 3, 2, 4, 3, 2, 1, 0, 0]
    ∧ (tag113SymRun.map fun r => r.1.rolls.map fun st => st.count .pool)
        = some [113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103]
    ∧ (tag113SymRun.map fun r => r.1.rolls.map aboveOf)
        = some [[.num 1, .num 2, .num 7], [.num 2, .num 7], [.num 7],
          [.num 3, .num 6, .num 7], [.num 6, .num 7], [.num 4, .num 5, .num 6, .num 7],
          [.num 5, .num 6, .num 7], [.num 6, .num 7], [.num 7], [], []]
    ∧ (tag113SymRun.map Prod.snd) = some tag113EcdsaStack := by decide +kernel

/-- The shape of the stack at a variable `OP_ROLL` with `u` items above the pool and `P` pool
entries: (1) every argument `x < u` reaches a number; (2) every argument in `[u, u + P)` reaches
a pool entry and leaves the same stack as `x = u`; (3) every argument in `[u + P, length)` reaches
a witness item under the pool, never a pool entry or a rolled-out commitment. -/
def RollShape (st : List TagItem) : Prop :=
  (∀ x : Fin st.length, x.val < (aboveOf st).length → st[x].isNum = true)
  ∧ (∀ x : Fin st.length, (aboveOf st).length ≤ x.val →
      x.val < (aboveOf st).length + st.count .pool →
        st[x] = .pool ∧ st.eraseIdx x = st.eraseIdx (aboveOf st).length)
  ∧ (∀ x : Fin st.length, (aboveOf st).length + st.count .pool ≤ x.val →
      st[x] ≠ .pool ∧ st[x] ≠ .taken)

instance (st : List TagItem) : Decidable (RollShape st) := by
  unfold RollShape; infer_instance

/-- **Every variable `OP_ROLL` of the run has this shape.** -/
theorem tag113_rolls_shape :
    ∃ r, tag113SymRun = some r ∧ ∀ st ∈ r.1.rolls, RollShape st := by
  refine ⟨_, Option.get_mem (by decide +kernel : tag113SymRun.isSome), ?_⟩
  decide +kernel

/-- **Pool isolation, and the 2-byte `CScriptNum` bound.** Every fixed fetch `(d, t, n, P)`
reaches under the pool, `P + t ≤ d` (with `d - (P + t)` the place of its item under the pool;
it is 0 for `<115> OP_ROLL`, which fetches `w_1`, the top witness item). Counting only the numbers
above the pool, `113 + n ≤ d` at every fetch, tight at position 1's `<115> OP_PICK`. Counting also
the rolled-out commitment, `113 + t ≤ d` fails at that one fetch (`115 < 116`): the bound with the
initial pool size does not hold there, and is not needed, since the pool's size at each fetch is
fixed by the script. Every depth is at most 155, so it is a one- or two-byte `CScriptNum`; 8 of
the 19 are 128 or more. Also the cleanup and `CLEANSTACK` arithmetic: `113 - 11 = 102 = 2 · 51`,
and `w₀ - (5 · 8 + 3) = 1 ↔ w₀ = 44`. -/
theorem tag113_stack_soundness_arith :
    tag113Fetches.length = 19
    ∧ tag113Fetches.all (fun f => decide (f.2.2.2 + f.2.1 ≤ f.1)) = true
    ∧ tag113Fetches.all (fun f => decide (113 + f.2.2.1 ≤ f.1)) = true
    ∧ tag113Fetches.filter (fun f => decide (f.1 < 113 + f.2.1)) = [(115, 3, 2, 111)]
    ∧ tag113Fetches.all (fun f => decide (f.1 ≤ 155)) = true
    ∧ (tag113Fetches.filter (fun f => decide (128 ≤ f.1))).length = 8
    ∧ 113 - 11 = 102 ∧ 2 * 51 = 102
    ∧ (∀ w0 : ℕ, w0 - (5 * 8 + 3) = 1 ↔ w0 = 44) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by norm_num,
    by norm_num, fun w0 => by omega⟩

end StackLayout

end PQSB
