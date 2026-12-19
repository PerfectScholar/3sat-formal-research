import AffineConditionalSyndromeRun
import CslibFrontier.Foundations.Data.BitString.ZModSpace

/-! The retained states inject into the intersection of the two cut spans. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome

open Cslib Cslib.BitString

noncomputable def cutRank {m : Nat} (left right : Submodule Bool (Word m)) : Nat :=
  Module.finrank (ZMod 2) (submoduleZModIso (Fin m) (left ⊓ right))

theorem cutRank_le {m : Nat} (left right : Submodule Bool (Word m)) : cutRank left right ≤ m := by
  have bound := (submoduleZModIso (Fin m) (left ⊓ right)).finrank_le
  simpa [cutRank,Module.finrank_pi] using bound

theorem cutRank_zero {m : Nat} {left right : Submodule Bool (Word m)} (noOverlap : left ⊓ right = ⊥) :
    cutRank left right = 0 := by
  unfold cutRank
  rw [noOverlap]
  simp

theorem cut_count {target : Bits} {kept : Options} (unique : kept.Nodup)
    (width : ∀ w ∈ kept, w.length = target.length)
    (left right : Submodule Bool (Word target.length))
    (inLeft : ∀ w ∈ kept, ofList target.length w ∈ left)
    (inRight : ∀ w ∈ kept, ofList target.length w + ofList target.length target ∈ right) :
    kept.length ≤ 2 ^ cutRank left right := by
  classical
  by_cases empty : kept = []
  · simp [empty]
  obtain ⟨base,baseKept⟩ := List.exists_mem_of_ne_nil _ empty
  let cut := submoduleZModIso (Fin target.length) (left ⊓ right)
  let points := kept.toFinset
  have fromLeft (s : points) : ofList target.length s.val + ofList target.length base ∈ left :=
    left.add_mem (inLeft _ (List.mem_toFinset.mp s.property)) (inLeft _ baseKept)
  have fromRight (s : points) : ofList target.length s.val + ofList target.length base ∈ right := by
    have closure := right.add_mem (inRight _ (List.mem_toFinset.mp s.property)) (inRight _ baseKept)
    have eq : (ofList target.length s.val + ofList target.length target) +
        (ofList target.length base + ofList target.length target) =
        ofList target.length s.val + ofList target.length base := by
      funext i
      change ((ofList target.length s.val i + ofList target.length target i) +
        (ofList target.length base i + ofList target.length target i)) =
        ofList target.length s.val i + ofList target.length base i
      revert i
      intro i
      generalize ofList target.length s.val i = x
      generalize ofList target.length base i = y
      generalize ofList target.length target i = z
      cases x <;> cases y <;> cases z <;> rfl
    rwa [eq] at closure
  let move : points → cut := fun s =>
    ⟨toZModSpace _ (ofList target.length s.val + ofList target.length base),
      toZModSpace_mem_submoduleZModIso.mpr ⟨fromLeft s,fromRight s⟩⟩
  have injection : Function.Injective move := by
    intro a b same
    have bits := add_right_cancel ((toZModSpace _).injective (congrArg Subtype.val same))
    apply Subtype.ext
    rw [← ofFn_ofList (width _ (List.mem_toFinset.mp a.property)),
        ← ofFn_ofList (width _ (List.mem_toFinset.mp b.property)),bits]
  have bound := Fintype.card_le_of_injective move injection
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥cut),ZMod.card] at bound
  have count : Fintype.card ↥points = kept.length := by
    exact (Fintype.card_coe points).trans (List.toFinset_card_of_nodup unique)
  rw [count] at bound
  exact bound

theorem next_in_prefix (target : Bits) (processed : Blocks) (states block : Options) (rest : Blocks)
    (old : ∀ w ∈ states, ofList target.length w ∈ span target.length processed.flatten) :
    ∀ w ∈ advance target states block rest,
      ofList target.length w ∈ span target.length (processed ++ [block]).flatten := by
  intro w used
  obtain ⟨⟨v,hv,p,hp,rfl⟩,_⟩ := advance_spec.mp used
  rw [ofList_listXor_pair,List.flatten_append]
  apply (span target.length (processed.flatten ++ [block].flatten)).add_mem
  · exact span_mono _ (fun _ h => List.mem_append_left _ h) (old p hp)
  · exact own_span _ (List.mem_append_right _ (by simpa using hv))

def cutBudget (target : Bits) (processed remaining : Blocks) (cap : Nat) : Prop :=
  ∀ i ≤ remaining.length,
    2 ^ cutRank (span target.length (processed ++ remaining.take i).flatten)
      (span target.length (remaining.drop i).flatten) ≤ cap

theorem runFrom_within_cutBudget {target : Bits} {cap : Nat} {processed rest : Blocks} {states : Options}
    (budget : cutBudget target processed rest cap)
    (inPrefix : ∀ w ∈ states, ofList target.length w ∈ span target.length processed.flatten) :
    ∃ b, runFrom cap target states rest = some b := by
  induction rest generalizing processed states with
  | nil => exact ⟨_,rfl⟩
  | cons block rest ih =>
    let next := advance target states block rest
    have inNext : ∀ w ∈ next, ofList target.length w ∈ span target.length (processed ++ [block]).flatten :=
      next_in_prefix target processed states block rest inPrefix
    have sizes : next.length ≤ cap := by
      have bound := cut_count (advance_nodup target states block rest) (fun _ => advance_width)
        (span target.length (processed ++ [block]).flatten) (span target.length rest.flatten) inNext
        (fun w hw => (advance_spec.mp hw).2)
      exact bound.trans (by simpa using budget 1 (by simp))
    have later : cutBudget target (processed ++ [block]) rest cap := by
      intro i hi
      have value := budget (i+1) (by simpa using hi)
      simpa [List.take_succ_cons,List.drop_succ_cons,List.append_assoc] using value
    obtain ⟨b,ok⟩ := ih later inNext
    have kept : limit cap target states block rest = some next := by simp [limit,next,sizes]
    exact ⟨b,by simpa [runFrom,kept] using ok⟩

theorem run_within_cutBudget {target : Bits} {cap : Nat} {blocks : Blocks}
    (budget : cutBudget target [] blocks cap) : ∃ b, run cap target blocks = some b := by
  apply runFrom_within_cutBudget budget
  intro w used
  obtain rfl := List.mem_singleton.mp used
  rw [read_zero]
  exact (span target.length []).zero_mem

end BooleanWitnessAlgebra.Conditional.Syndrome
