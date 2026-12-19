import ResidualBinarySaturationTriangleFreeFixed
import ResidualAffineDenialOrbitLocalBinaryFeedbackControls
import ResidualScopeGuardStarTriangleFreeRecognition

/-! Triangle-free linear 3-CNF defeats every two-name cut of the current
binary feedback procedure, including on an NP-complete language. -/
namespace CanonicalResidual.LocalBinary.TriangleFreeBarrier

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open HornPair (LinearThree)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison (linear_raw_unsat_unresolved)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection (Scope)

set_option maxHeartbeats 1500000

private theorem protect_pair {f : CNF Nat} (shape : LinearThree f) (x y : Lit) (apart : x.1 ≠ y.1) :
    ∃ extra : Option Lit, (([x,y] ++ extra.toList).map Prod.fst).Nodup ∧
      Protected f ([x,y] ++ extra.toList) := by
  classical
  by_cases cooccur : ∃ r ∈ f,x.1 ∈ support r ∧ y.1 ∈ support r
  · obtain ⟨r,hr,hx,hy⟩ := cooccur
    have found : ∃ v ∈ support r,v ∉ ({x.1,y.1} : Finset Nat) := by
      by_contra! missing
      have bound := Finset.card_le_card (show support r ⊆ {x.1,y.1} from missing)
      rw [(shape.1 r hr).2] at bound
      have card := Finset.card_insert_le x.1 ({y.1} : Finset Nat)
      simp only [Finset.card_singleton] at card
      omega
    obtain ⟨v,hv,other⟩ := found
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    have lx : l.1 ≠ x.1 := fun same => other (by simp [same])
    have ly : l.1 ≠ y.1 := fun same => other (by simp [same])
    refine ⟨some l,by simpa using And.intro (And.intro apart lx.symm) ly.symm,.inr ⟨r,hr,?_,l,by simp,hl⟩⟩
    have sub : pinnedNames ([x,y] ++ (some l).toList) ⊆ support r := by
      intro p hp
      simp only [pinnedNames,Option.toList_some,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.toFinset_cons,List.toFinset_nil,Finset.mem_insert,Finset.notMem_empty,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact support_mem.mpr ⟨l,hl,rfl⟩
    apply Finset.eq_of_subset_of_card_le sub
    rw [(shape.1 r hr).2]
    simp [pinnedNames,apart,lx.symm,ly.symm]
  · refine ⟨none,by simpa using apart,.inl ⟨x.1,y.1,by simp [pinnedNames],?_⟩⟩
    intro r hr
    apply Finset.card_le_one_iff.mpr
    intro u v hu hv
    obtain ⟨huR,huP⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvR,hvP⟩ := Finset.mem_inter.mp hv
    simp [pinnedNames] at huP hvP
    rcases huP with rfl | rfl <;> rcases hvP with rfl | rfl
    · rfl
    · exact (cooccur ⟨r,hr,huR,hvR⟩).elim
    · exact (cooccur ⟨r,hr,hvR,huR⟩).elim
    · rfl

private theorem rejectCore_of_model {g : CNF Nat} (live : (saturate g).1.Satisfiable) :
    rejectCore g = false :=
  Bool.eq_false_iff.mpr fun yes => (core_rejects_iff g).mp yes live

theorem cut_false {f : CNF Nat} (shape : Padding.Shape f) (s : Scope) (bits : Bool × Bool) :
    cut f s bits = false := by
  unfold cut
  by_cases ordered : s.1 < s.2
  · obtain ⟨extra,unique,safe⟩ := protect_pair shape.1 (s.1,bits.1) (s.2,bits.2) ordered.ne
    have live := cofactor_core_satisfiable shape.1 shape.2 [(s.1,bits.1),(s.2,bits.2)] extra unique safe
    have quiet := rejectCore_of_model live
    change (decide (s.1 < s.2) && rejectCore (f.restrictList [(s.1,bits.1),(s.2,bits.2)])) = false
    rw [quiet,Bool.and_false]
  · simp [ordered]

theorem batch_empty {f : CNF Nat} (shape : Padding.Shape f) (scopes : List Scope) :
    batch f scopes = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨s,_,bits,_,yes,_⟩ := batch_mem.mp hr
  simp [cut_false shape s bits] at yes

theorem add_fixed {f : CNF Nat} (shape : Padding.Shape f) (scopes : List Scope) :
    add f scopes = f := by simp [add,batch_empty shape scopes]

theorem root_false {f : CNF Nat} (shape : Padding.Shape f) : rejectCore f = false := by
  have safe : Protected f [] := .inl ⟨0,0,by simp [pinnedNames],by simp [pinnedNames]⟩
  exact rejectCore_of_model (cofactor_core_satisfiable shape.1 shape.2 [] none (by simp) safe)

theorem rejects_false {f : CNF Nat} (shape : Padding.Shape f) : rejects f = false := by
  simp [rejects,scheduled,add_fixed shape,root_false shape]

theorem triangle_free_unsat_unresolved {f : CNF Nat} (shape : Padding.Shape f) (dead : ¬ f.Satisfiable) :
    run f = none := by
  simp only [run,rejects_false shape,Bool.false_eq_true,ite_false]
  exact linear_raw_unsat_unresolved f shape.1 dead

theorem exists_unresolved :
    ∃ f : CNF Nat, Padding.Shape f ∧ ¬ f.Satisfiable ∧ run f = none := by
  obtain ⟨f,linear,triangle,dead⟩ := Witness.exists_unsat
  exact ⟨f,⟨linear,triangle⟩,dead,triangle_free_unsat_unresolved ⟨linear,triangle⟩ dead⟩

theorem previous_control_has_triangle : ¬ NoTriangle HornPair.exampleUnsat := by
  intro noTriangle
  have quiet := triangle_free_unsat_unresolved ⟨HornPair.example_linear,noTriangle⟩ HornPair.example_unsat
  rw [Controls.raw_control_rejects] at quiet
  contradiction

theorem fixed_shape_npComplete :
    NPComplete encCNF {f : CNF Nat | (Padding.Shape f ∧ f ≠ []) ∧ f.Satisfiable ∧
      ∀ scopes : List Scope,add f scopes = f} := by
  have same : {f : CNF Nat | (Padding.Shape f ∧ f ≠ []) ∧ f.Satisfiable ∧
      ∀ scopes : List Scope,add f scopes = f} =
      {f : CNF Nat | (Padding.Shape f ∧ f ≠ []) ∧ f.Satisfiable} := by
    ext f
    change ((Padding.Shape f ∧ f ≠ []) ∧ _) ↔ ((Padding.Shape f ∧ f ≠ []) ∧ f.Satisfiable)
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,add_fixed h.1.1⟩⟩
  rw [same]
  exact Encoding.shape_npComplete

#print axioms cut_false
#print axioms add_fixed
#print axioms rejects_false
#print axioms triangle_free_unsat_unresolved
#print axioms exists_unresolved
#print axioms previous_control_has_triangle
#print axioms fixed_shape_npComplete

end CanonicalResidual.LocalBinary.TriangleFreeBarrier
