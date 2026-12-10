module

public import PQSB.MultiPins113

@[expose] public section

namespace PQSB
namespace Compact88

open Finset

/-- The 19 depths of the compact tag/lookup code in script order. -/
def depths : List ℕ :=
  [118, 94, 90, 130, 90, 92, 109, 95, 124, 95, 102, 98, 120, 98, 100, 102, 104, 106, 107]

/-- Every fixed fetch finds its requested item. The 11 variable rolls see exactly the
expected counts of witness numbers above the pool and leave the required ECDSA stack. -/
theorem layout :
    (tagLayoutSymRun 88).map (fun r => r.1.fetches.map (·.1)) = some depths
    ∧ (tagLayoutSymRun 88).map (fun r => r.1.rolls.map (fun st => (aboveOf st).length)) =
      some [3, 2, 1, 3, 2, 4, 3, 2, 1, 0, 0]
    ∧ (tagLayoutSymRun 88).map (fun r => r.1.rolls.map (fun st => st.count .pool)) =
      some [88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78]
    ∧ (tagLayoutSymRun 88).map Prod.snd = some tag113EcdsaStack := by decide +kernel

/-- All in-pool depths yield the same symbolic residual stack. The cases above and
below the pool have the item classes specified by the upstream RollShape predicate. -/
theorem roll_shapes :
    ∃ r, tagLayoutSymRun 88 = some r ∧ ∀ st ∈ r.1.rolls, RollShape st := by
  refine ⟨_, Option.get_mem (by decide +kernel : (tagLayoutSymRun 88).isSome), ?_⟩
  decide +kernel

/-- Resource accounting for the published level-80 profile. -/
theorem script_resources :
    (depths.map pushNumLen).sum + 61 = 100
    ∧ 88 - 11 = 2 * 38 + 1
    ∧ 88 * 21 + 100 + 39 + 8 * 15 + 35 = 2142
    ∧ tag113Ops 88 = 189
    ∧ 4 * 88 * (Lmax 31 + 1) < secpQ := by decide +kernel

/-- Each accepted index fits one unsigned-positive Script-number byte. -/
theorem index_bound {es : Fin 8 → Fin 88} {ts : Fin 3 → Fin 88} {w : Fin 8 → ℕ}
    {rest : List (Fin 88)} (h : tagPoolRun (List.finRange 88) es ts = some (w, rest))
    (i : Fin 8) : w i < 128 := by
  have hw := tagPoolRun_numbers_le h i
  rw [List.length_finRange] at hw
  omega

/-- Upper bounds for one P2WPKH output, including CompactSize and the marker and flag. -/
theorem payment_sizes :
    56 + 7 * 59 + 8 * 132 + 3 * 33 = 1624
    ∧ 2 + 1 + (1 + 73) + 1624 + (3 + 2142) = 3846
    ∧ 82 + 3846 = 3928
    ∧ 4 * 82 + 3846 = 4174
    ∧ (4174 + 3) / 4 = 1044 := by decide

-- As upstream, primality is an explicit hypothesis of the curve model.
set_option linter.concreteInstances false in
set_option exponentiation.threshold 600 in
open scoped Classical in
/-- Conditional classical per-trial bound in the upstream model. The cap applies to
the actual disclosure. This theorem uses the same curve and digest assumptions as upstream. -/
theorem forgery_80 [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]
    (C : CurveData secpQ E) (hr : C.r.val = secpR) (hc : C.c = secpP - secpQ)
    (s : Fin 88 → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ)
    (G Tg : Finset (Fin 88)) (hA : tagArrangementCount 88 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 88, ∃ g : Fin 3 → Fin 88, IsTagArrangement 88 G Tg f g ∧
          ∀ i, RelaxedAccepts C (pptD80 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tagged_forgery_lt C hr hc pptD80 (by decide) s y0 y1 G Tg 1 hA 1000 79999 ppt_target_80.1


/-- Revealed indices in the signed `segwit-80-pool-88` fixture. -/
def singleEntries : Fin 8 → Fin 88 := ![24, 72, 59, 11, 2, 3, 86, 53]
def singleTags : Fin 3 → Fin 88 := ![29, 54, 5]

theorem single_numbers :
    (tagPoolRun (List.finRange 88) singleEntries singleTags).map (fun r => List.ofFn r.1) =
      some [26, 71, 58, 13, 4, 3, 77, 47] := by decide +kernel

/-- Exhaustive certificate for this disclosure under the abstract pool rule. -/
theorem single_arrangements :
    tagArrangementCount 88 (univ.image singleEntries) (univ.image singleTags) = 1 := by
  have pair : IsTagArrangement 88 (univ.image singleEntries) (univ.image singleTags)
      singleEntries singleTags :=
    isTagArrangement_self (by decide +kernel)
  refine tagArrangementCount_eq_of_search [24, 72, 59, 11, 2, 3, 86, 53] [29, 54, 5]
    [(singleEntries, singleTags)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact pair

/-- Revealed indices in the signed `segwit-80-pool-88-28-payments` fixture. -/
def batchEntries : Fin 8 → Fin 88 := ![61, 46, 24, 81, 5, 12, 4, 51]
def batchTags : Fin 3 → Fin 88 := ![17, 10, 72]

theorem batch_numbers :
    (tagPoolRun (List.finRange 88) batchEntries batchTags).map (fun r => List.ofFn r.1) =
      some [62, 46, 24, 78, 7, 11, 4, 44] := by decide +kernel

/-- Exhaustive certificate for this disclosure under the abstract pool rule. -/
theorem batch_arrangements :
    tagArrangementCount 88 (univ.image batchEntries) (univ.image batchTags) = 1 := by
  have pair : IsTagArrangement 88 (univ.image batchEntries) (univ.image batchTags)
      batchEntries batchTags :=
    isTagArrangement_self (by decide +kernel)
  refine tagArrangementCount_eq_of_search [61, 46, 24, 81, 5, 12, 4, 51] [17, 10, 72]
    [(batchEntries, batchTags)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact pair

end Compact88
end PQSB
