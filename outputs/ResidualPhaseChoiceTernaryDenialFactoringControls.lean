import ResidualPhaseChoiceTernaryDenialFactoredClosure

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Factoring.Controls

open BinaryAffine (Lit)
open Ternary (Entry)
open JointClosure (Plan Stage)

set_option maxHeartbeats 2200000

private def zero : Lit := (0,true)
private def one : Lit := (1,true)
private def row (i : Nat) : Domain := ([zero,one],i)
private def free : State :=
  let ds := [0,1,2,3].map row
  let pool := options ds
  (ds,pool.flatMap fun a => pool.map (a,·))

private def first : Entry := ((0,zero),(1,zero),(2,zero))
private def second : Entry := ((0,zero),(1,zero),(3,zero))
private def separate : Entry := ((0,zero),(1,one),(3,zero))
private def denials : List Entry := [first,second]

private theorem offered : ∀ t ∈ denials, Offered free t := by
  intro t live
  simp only [denials,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl <;> (unfold Offered; decide +kernel)

theorem two_denials_use_one_fresh_row :
    (compileFactored free denials).1.length = 5 ∧ (compile free denials).1.length = 6 := by
  decide +kernel

theorem different_prefixes_keep_separate_rows :
    (compileFactored free (denials ++ [separate])).1.length = 6 := by
  decide +kernel

theorem both_tails_excluded_when_prefix_selected {v : Nat → Lit}
    (fit : Fits (compileFactored free denials) v) (a : v 0 = zero) (b : v 1 = zero) :
    v 2 ≠ zero ∧ v 3 ≠ zero := by
  have safe := (restrict_factored_witness offered fit).2
  exact ⟨by simpa [Avoids,first,a,b] using safe first (by simp [denials]),
    by simpa [Avoids,second,a,b] using safe second (by simp [denials])⟩

private theorem free_fits {w : Nat → Lit} (binary : ∀ i, w i = zero ∨ w i = one) : Fits free w := by
  have inRow (d : Domain) (hd : d ∈ free.1) : w d.2 ∈ d.1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    simpa [row] using binary i
  have inPool (d : Domain) (hd : d ∈ free.1) : offer d (w d.2) ∈ options free.1 :=
    List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem (inRow d hd)⟩
  have inRel {a b : Choice} (ha : a ∈ options free.1) (hb : b ∈ options free.1) :
      (a,b) ∈ free.2 := List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hb⟩
  refine ⟨inRow,?_⟩
  intro d hd e he _
  exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (inRel (inPool d hd) (inPool e he)),
    List.contains_iff_mem.mpr (inRel (inPool e he) (inPool d hd))⟩

theorem breaking_prefix_releases_both_tails :
    ∃ v, Fits (compileFactored free denials) v ∧ v 0 = one ∧ v 1 = zero ∧ v 2 = zero ∧ v 3 = zero := by
  let w (i : Nat) := if i = 0 then one else zero
  have base : Fits free w := free_fits (fun i => by by_cases h : i = 0 <;> simp [w,h])
  have safe : ∀ t ∈ denials, Avoids w t := by
    intro t live
    simp only [denials,List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl | rfl <;> exact Or.inl (by decide +kernel)
  obtain ⟨v,fit,old⟩ := extend_factored_witness offered base safe
  refine ⟨v,fit,?_,?_,?_,?_⟩
  · exact old (row 0) (by decide +kernel)
  · exact old (row 1) (by decide +kernel)
  · exact old (row 2) (by decide +kernel)
  · exact old (row 3) (by decide +kernel)

private def base : State := compile free denials
private def plan : Plan := (base.1,denials)
private def stage : Stage := (base.2,[])

theorem stage_learned_denials_are_sound :
    Closure.Sound (JointClosure.problem plan stage) stage.2 := by
  intro v fit t live
  exact (restrict_witness offered fit).2 _ (by simpa [Closure.learned,JointClosure.problem,plan,stage] using live)

theorem same_stage_expansion_uses_one_fewer_row :
    (JointClosure.Absorption.Factored.expanded plan stage).1.length = 7 ∧
    (JointClosure.Absorption.expanded plan stage).1.length = 8 := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Factoring.Controls
