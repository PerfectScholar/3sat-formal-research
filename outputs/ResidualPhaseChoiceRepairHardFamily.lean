import ResidualPhaseChoiceRepairExact
import ResidualPhaseChoiceLiftStructure

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair.HardFamily

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed others)
open ChoiceHelly.LiftHardness
open BinaryAffine (Lit)

private def target : Choice := offer pivot (2,true)

private theorem same_rows (f : CNF Nat) : (ChoiceHelly.project (query f) pivot).1 = survivors (body f) := by
  change (others (build (body f)).1 pivot).map (ChoicePair.restrict (query f).2 pivot) = _
  rw [others_eq]
  calc
    _ = (survivors (body f)).map id := List.map_congr_left (fun d hd => by
      change (d.1.filter _,d.2) = d
      have every : d.1.filter (fun x => ChoicePair.support (query f).2 pivot (offer d x)) = d.1 := by
        apply List.filter_eq_self.mpr
        intro x hx
        obtain ⟨i,ok,_⟩ := avoid_two (penalty (offer d x)) none
        exact List.any_eq_true.mpr ⟨_,pivot_lit i,(pivot_rule hd hx (pivot_lit i)).mpr ok⟩
      rw [every])
    _ = _ := List.map_id _

private theorem any_pair_survives {f : CNF Nat} {d e : Domain}
    (hd : d ∈ survivors (body f)) (he : e ∈ survivors (body f))
    {a b : Lit} (ha : a ∈ d.1) (hb : b ∈ e.1)
    (old : allowed (query f).2 (offer d a) (offer e b) = true) :
    allowed (ChoiceHelly.project (query f) pivot).2 (offer d a) (offer e b) = true := by
  obtain ⟨i,one,two⟩ := avoid_two (penalty (offer d a)) (penalty (offer e b))
  exact (ChoiceHelly.allowed_constrain ..).mpr ⟨old,List.any_eq_true.mpr ⟨_,pivot_lit i,
    Bool.and_eq_true_iff.mpr ⟨(pivot_rule hd ha (pivot_lit i)).mpr one,(pivot_rule he hb (pivot_lit i)).mpr two⟩⟩⟩

private theorem target_accepts_other {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f))
    {x : Lit} (hx : x ∈ d.1) (no : d.2 ≠ 3) : allowed (query f).2 target (offer d x) = true := by
  apply (pivot_rule hd hx (by decide : (2,true) ∈ pivot.1)).mpr
  have n : (offer d x).1 ≠ 3 := no
  simp [penalty,n]
  split
  · decide
  · split <;> decide

private theorem image_other {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f))
    {x : Lit} (hx : x ∈ d.1) (no : d.2 ≠ 3) : image (query f).2 target d x = x := by
  rw [image,ite_eq_left (target_accepts_other hd hx no)]

private theorem second_in (f : CNF Nat) : secondTest ∈ survivors (body f) := by simp [survivors]

private theorem image_second {f : CNF Nat} {x : Lit} (hx : x ∈ secondTest.1) :
    image (query f).2 target secondTest x = (4,true) := by
  have enabled : allowed (query f).2 target (offer secondTest (4,true)) = true :=
    (pivot_rule (second_in f) (by decide : (4,true) ∈ secondTest.1) (by decide : (2,true) ∈ pivot.1)).mpr (by decide)
  have disabled : allowed (query f).2 target (offer secondTest (4,false)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (pivot_rule (second_in f) (by decide : (4,false) ∈ secondTest.1) (by decide : (2,true) ∈ pivot.1)).mp yes rfl
  have lookup : secondTest.1.find? (fun y => allowed (query f).2 target (offer secondTest y)) = some (4,true) := by
    change [(4,false),(4,true)].find? (fun y => allowed (query f).2 target (offer secondTest y)) = some (4,true)
    simp [List.find?_cons,enabled,disabled]
  rcases List.mem_cons.mp hx with rfl | more
  · simp only [image,disabled,Bool.false_eq_true,ite_false,lookup,Option.getD_some]
  · cases List.mem_singleton.mp more
    simp only [image,enabled,ite_true]

private theorem every_target {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f))
    {x : Lit} (hx : x ∈ d.1) :
    allowed (query f).2 target (offer d (image (query f).2 target d x)) = true := by
  by_cases atTest : d.2 = 3
  · have eq := ChoicePair.eq_of_id (state_unique (body f)) (survivor_orig hd) (survivor_orig (second_in f)) atTest
    subst d
    rw [image_second hx]
    exact (pivot_rule (second_in f) (by decide : (4,true) ∈ secondTest.1) (by decide : (2,true) ∈ pivot.1)).mpr (by decide)
  · rw [image_other hd hx atTest]
    exact target_accepts_other hd hx atTest

private theorem away_from_test {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f))
    {x : Lit} (hx : x ∈ d.1) (different : d.2 ≠ 3) : x.1 ≠ 4 := by
  rcases is_survivor.mp hd with rfl | rfl | rfl | rfl | fromBody
  · rcases List.mem_cons.mp hx with rfl | hit
    · decide
    · cases List.mem_singleton.mp hit
      decide
  · rcases List.mem_cons.mp hx with rfl | hit
    · decide
    · cases List.mem_singleton.mp hit
      decide
  · exact (different rfl).elim
  · rcases List.mem_cons.mp hx with rfl | hit
    · decide
    · cases List.mem_singleton.mp hit
      decide
  · have big := body_scope (data_clause fromBody) hx
    omega

private theorem second_pairs {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f)) {x : Lit}
    (hx : x ∈ d.1) (different : d.2 ≠ 3) :
    allowed (ChoiceHelly.project (query f) pivot).2 (offer secondTest (4,true)) (offer d x) = true := by
  have on : (4,true) ∈ secondTest.1 := by decide
  apply any_pair_survives (second_in f) hd on hx
  apply (allowed_rule (survivor_orig (second_in f)) (survivor_orig hd) on hx).mpr
  have label : d.2 ≠ 0 := Nat.ne_of_gt (survivor_positive hd)
  have names : (4 : Nat) ≠ x.1 := Ne.symm (away_from_test hd hx different)
  simp [permits,consistent,oriented,hubBlocks,offer,secondTest,label,names]

theorem repairable_on_hard_family (f : CNF Nat) : eligible (query f) pivot = true := by
  apply List.any_eq_true.mpr
  refine ⟨(2,true),by decide,?_⟩
  change validates (query f).2 target (ChoiceHelly.project (query f) pivot) = true
  unfold validates
  rw [same_rows]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp found
    exact every_target hd hx
  · apply List.all_eq_true.mpr
    intro m hm
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp found
    obtain ⟨e,he,found⟩ := List.mem_flatMap.mp hn
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp found
    unfold pairTest
    split
    · rename_i yes
      have apart : d.2 ≠ e.2 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp yes).1
      have old := (Bool.and_eq_true_iff.mp yes).2
      change allowed (ChoiceHelly.project (query f) pivot).2
        (offer d (image (query f).2 target d x)) (offer e (image (query f).2 target e y)) = true
      by_cases dTest : d.2 = 3
      · have eq := ChoicePair.eq_of_id (state_unique (body f)) (survivor_orig hd) (survivor_orig (second_in f)) dTest
        subst d
        have ne : e.2 ≠ 3 := Ne.symm apart
        rw [image_second hx,image_other he hy ne]
        exact second_pairs he hy ne
      · by_cases eTest : e.2 = 3
        · have eq := ChoicePair.eq_of_id (state_unique (body f)) (survivor_orig he) (survivor_orig (second_in f)) eTest
          subst e
          rw [image_other hd hx dTest,image_second hy,ChoicePair.allowed_symm]
          exact second_pairs hd hx dTest
        · rw [image_other hd hx dTest,image_other he hy eTest]
          exact old
    · rfl

theorem accepts_even_without_extension_exactness :
    eligible (query []) pivot = true ∧ ¬ ChoiceHelly.ExtensionExact (query []) pivot := by
  exact ⟨repairable_on_hard_family _,fun eq => (extension_exact_iff_unsat _).mp eq ⟨fun _ => false,rfl⟩⟩

end CanonicalResidual.ProjectionWidth.ChoiceRepair.HardFamily

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.HardFamily.repairable_on_hard_family
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.HardFamily.accepts_even_without_extension_exactness
