import ResidualPhaseChoiceHellyProductGlobalSigned
import ResidualPhaseChoiceHellyProductGlobalExteriorImage

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open Barrier
open Barrier.DistinctEntry
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)
open Exterior (variable_of_id physical_class)

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

attribute [local irreducible] localQuery initialQuery MaximalSupports.retained

theorem blockers_copy {f : CNF Nat} {a : Choice} (live : a ∈ (localQuery f).2.2) {i j : Nat}
    (hi : i < 3) (hj : j < 3) :
    blockers (MaximalSupports.compress (initialQuery f)) (aliasOffer a i) =
      blockers (MaximalSupports.compress (initialQuery f)) (aliasOffer a j) := by
  let dst := initialQuery f
  let d := MaximalSupports.compress dst
  have exp := query_expansion f
  change (witnesses d).filter _ = (witnesses d).filter _
  apply List.filter_congr
  intro w hw
  have wp : w ∈ dst.1.2.1 := MaximalSupports.retained_subset dst (List.mem_dedup.mp hw)
  obtain ⟨old,ho,k,hk,rfl⟩ := (exp.menu w).mp wp
  change (!supports dst.1 (aliasValue old k) (aliasOffer a i)) =
    (!supports dst.1 (aliasValue old k) (aliasOffer a j))
  rw [exp.permits old ho a live k hk i hi,exp.permits old ho a live k hk j hj]

theorem blockers_old_sign {f : CNF Nat} {a b : Choice}
    (ha : a ∈ (localQuery f).2.2) (hb : b ∈ (localQuery f).2.2) {i j : Nat} (hi : i < 3) (hj : j < 3)
    (label : classOf (initialQuery f) (aliasOffer a i) = classOf (initialQuery f) (aliasOffer b j))
    (sign : a.2.2 = b.2.2) :
    blockers (MaximalSupports.compress (initialQuery f)) (aliasOffer a i) =
      blockers (MaximalSupports.compress (initialQuery f)) (aliasOffer b j) := by
  have exp := query_expansion f
  have x := (exp.pool _).mpr ⟨a,ha,i,hi,rfl⟩
  have y := (exp.pool _).mpr ⟨b,hb,j,hj,rfl⟩
  have id : a.1 = b.1 := (physical_class x y).mp label
  have val := variable_of_id ha hb id
  have eq : a = b := Prod.ext id (Prod.ext val sign)
  subst b
  exact blockers_copy ha hi hj

private theorem image_profile_count (f : CNF Nat) (k : Choice) :
    (profiles (MaximalSupports.compress (initialQuery f)) k).length ≤ 2 := by
  classical
  let src := localQuery f
  let dst := initialQuery f
  let d := MaximalSupports.compress dst
  have exp : Expansion src dst := query_expansion f
  let Options (b : Bool) (a : Choice) : Prop := a ∈ d.2.2 ∧ classOf d a = k ∧
    ∃ c ∈ src.2.2, ∃ i < 3, aliasOffer c i = a ∧ c.2.2 = b
  let common (b : Bool) : Profile :=
    if yes : ∃ a, Options b a then blockers d (Classical.choose yes) else []
  have all : profiles d k ⊆ [common false,common true] := by
    intro p hp
    obtain ⟨a,ha,side,rfl⟩ := mem_profiles.mp hp
    obtain ⟨c,hc,i,hi,rfl⟩ := (exp.pool a).mp ha
    let sign := c.2.2
    have available : ∃ a, Options sign a := ⟨aliasOffer c i,ha,side,c,hc,i,hi,rfl,rfl⟩
    have rep := Classical.choose_spec available
    obtain ⟨_,keyRep,other,live,j,hj,equal,signRep⟩ := rep
    have labels : classOf dst (aliasOffer c i) = classOf dst (aliasOffer other j) :=
      side.trans (equal.symm ▸ keyRep).symm
    have same := blockers_old_sign hc live hi hj labels signRep.symm
    rw [equal] at same
    have value : blockers d (aliasOffer c i) = common sign := by
      simp only [common,dite_eq_left available]
      exact same
    rw [value]
    cases sign <;> simp
  have unq : (profiles d k).Nodup := List.nodup_dedup _
  exact unq.length_le_of_subset all

theorem distinct_binary_profiles (f : CNF Nat) : binaryProfiles (reduceDistinct f) = true := by
  unfold binaryProfiles book
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact decide_eq_true (image_profile_count (padded (legalize f)) k)

theorem distinct_signed_exact (f : CNF Nat) :
    (signed (reduceDistinct f)).Satisfiable ↔ f ∈ ThreeSAT :=
  (signed_exact (reduce_distinct_bounds f).1 (distinct_binary_profiles f)).trans (reduce_distinct_exact f)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

