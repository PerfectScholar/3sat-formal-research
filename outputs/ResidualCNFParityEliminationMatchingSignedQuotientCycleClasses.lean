import ResidualCNFParityEliminationMatchingSignedQuotientCycleCore

/-! Recover exactly the original variable classes from certified binary contraction. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
  (Copy split_copy_scope)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1050000
set_option maxRecDepth 12500
attribute [local irreducible] copyCoordinate BinaryQuotient.edges HornPair.assignmentAt

private theorem occurrence_copy {f : CNF Nat} {v : Nat} {x : Copy Nat} (used : x ∈ f.occurrenceCopies v) :
    x ∈ f.toThreeOccurrence.vars ∧ x.1 = v := by
  obtain ⟨here,name⟩ := List.mem_filter.mp used
  exact ⟨CNF.mem_distinctVars.mp ((split_copy_scope f).mpr here),beq_iff_eq.mp name⟩

theorem copy_in_source {f : CNF Nat} {x : Copy Nat} (live : x ∈ f.toThreeOccurrence.vars) : x.1 ∈ f.vars := by
  have here := (split_copy_scope f).mp (CNF.mem_distinctVars.mpr live)
  rw [← CNF.relabel_occurrenceClauses f,CNF.vars_relabel]
  exact List.mem_map_of_mem here

private theorem in_own_cycle {f : CNF Nat} {x : Copy Nat} (live : x ∈ f.toThreeOccurrence.vars) :
    x ∈ f.occurrenceCopies x.1 :=
  List.mem_filter.mpr ⟨(split_copy_scope f).mp (CNF.mem_distinctVars.mpr live),by simp⟩

private theorem origin_has_copy {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) :
    ∃ x ∈ f.toThreeOccurrence.vars, x.1 = v := by
  rw [← CNF.relabel_occurrenceClauses f,CNF.vars_relabel] at used
  obtain ⟨x,hx,read⟩ := List.mem_map.mp used
  exact ⟨x,CNF.mem_distinctVars.mp ((split_copy_scope f).mpr hx),read⟩

noncomputable def liftToCore (f : CNF Nat) (a : Nat → Bool) (z : Nat) : Bool := by
  classical
  exact if h : ∃ x ∈ f.toThreeOccurrence.vars, (copyCoordinate f x).1 = z then
    signedValue (a h.choose.1) (copyCoordinate f h.choose).2 else false

theorem read_liftToCore {f : CNF Nat} (w : WidthThree f) (a : Nat → Bool) {x : Copy Nat}
    (live : x ∈ f.toThreeOccurrence.vars) :
    readCopy f (liftToCore f a) x = a x.1 := by
  have witness : ∃ y ∈ f.toThreeOccurrence.vars, (copyCoordinate f y).1 = (copyCoordinate f x).1 :=
    ⟨x,live,rfl⟩
  have same : witness.choose = x :=
    copyCoordinate_injective w witness.choose_spec.1 live witness.choose_spec.2
  unfold readCopy
  rw [liftToCore,dite_eq_left witness,same]
  cases (copyCoordinate f x).2 <;> cases a x.1 <;> rfl

theorem lifted_core {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    (a : Nat → Bool) : (core f).eval (liftToCore f a) = true := by
  have w : WidthThree f := fun r hr => (shape r hr).1.le
  apply (cycle_agreement shape repeated _).mpr
  intro v _ x hx y hy
  have first := occurrence_copy hx
  have second := occurrence_copy hy
  rw [read_liftToCore w a first.1,read_liftToCore w a second.1,first.2,second.2]

theorem core_same_original {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    {a : Nat → Bool} (model : (core f).eval a = true)
    {x y : Copy Nat} (hx : x ∈ f.toThreeOccurrence.vars) (hy : y ∈ f.toThreeOccurrence.vars)
    (same : x.1 = y.1) : readCopy f a x = readCopy f a y := by
  apply (cycle_agreement shape repeated a).mp model x.1 (CNF.mem_distinctVars.mpr (copy_in_source hx))
    x (in_own_cycle hx) y
  simpa only [same] using in_own_cycle hy

abbrev binaryMap (f : CNF Nat) :=
  HornPair.assignmentAt (oriented f) (BinaryQuotient.edges (oriented f))

noncomputable def contractedCopy (f : CNF Nat) (x : Copy Nat) : Literal Nat :=
  let p := copyCoordinate f x
  let q := binaryMap f p.1
  (q.1,signedValue p.2 q.2)

private theorem signed_swap (a b c : Bool) :
    signedValue a (signedValue b c) = signedValue (signedValue a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem signed_transfer (a b p q : Bool) (h : signedValue a p = signedValue b q) :
    a = signedValue b (signedValue p q) := by
  cases a <;> cases b <;> cases p <;> cases q <;> simp_all [signedValue]

private theorem value_inj (a b c : Bool) (same : signedValue a b = signedValue a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [signedValue]

theorem contractedCopy_read {f : CNF Nat} (w : WidthThree f) (repeated : RepeatedNames f)
    {a : Nat → Bool} (model : (core f).eval a = true)
    {x : Copy Nat} (used : x ∈ f.toThreeOccurrence.vars) :
    signedValue (a (contractedCopy f x).1) (contractedCopy f x).2 = readCopy f a x := by
  have orig : (copyCoordinate f x).1 ∈ (oriented f).vars := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (copy_in_core w repeated used)
    exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hl⟩
  have fixed := HornPair.assignmentAt_forced (f := oriented f) (a := a)
    (v := (copyCoordinate f x).1) (es := BinaryQuotient.edges (oriented f)) orig
    (fun _ edge => BinaryQuotient.edge_core_sound a model edge)
  unfold SignedPropagationSubstitution.restore at fixed
  change signedValue (a (binaryMap f (copyCoordinate f x).1).1)
    (binaryMap f (copyCoordinate f x).1).2 = a (copyCoordinate f x).1 at fixed
  change signedValue (a (binaryMap f (copyCoordinate f x).1).1)
    (signedValue (copyCoordinate f x).2 (binaryMap f (copyCoordinate f x).1).2) =
      signedValue (a (copyCoordinate f x).1) (copyCoordinate f x).2
  rw [signed_swap,fixed]

theorem contractedCopy_same {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    {x y : Copy Nat} (hx : x ∈ f.toThreeOccurrence.vars) (hy : y ∈ f.toThreeOccurrence.vars)
    (same : x.1 = y.1) : contractedCopy f x = contractedCopy f y := by
  have w : WidthThree f := fun r hr => (shape r hr).1.le
  have forced (a : Nat → Bool) (model : (core f).eval a = true) :
      a (copyCoordinate f x).1 = signedValue (a (copyCoordinate f y).1)
        (signedValue (copyCoordinate f x).2 (copyCoordinate f y).2) := by
    exact signed_transfer _ _ _ _ (core_same_original shape repeated model hx hy same)
  have rep := BinaryQuotient.shared_representative
    (f := oriented f) (copy_in_core w repeated hx) (copy_in_core w repeated hy) forced
  have sameName : (contractedCopy f x).1 = (contractedCopy f y).1 := by
    change (binaryMap f (copyCoordinate f x).1).1 = (binaryMap f (copyCoordinate f y).1).1
    exact rep
  refine Prod.ext sameName ?_
  let a := liftToCore f (fun _ => false)
  have model : (core f).eval a = true := lifted_core shape repeated _
  have left := contractedCopy_read w repeated model hx
  have right := contractedCopy_read w repeated model hy
  have terms := left.trans ((core_same_original shape repeated model hx hy same).trans right.symm)
  rw [sameName] at terms
  exact value_inj _ _ _ terms

theorem contractedCopy_class {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    {x y : Copy Nat} (hx : x ∈ f.toThreeOccurrence.vars) (hy : y ∈ f.toThreeOccurrence.vars) :
    (contractedCopy f x).1 = (contractedCopy f y).1 ↔ x.1 = y.1 := by
  have w : WidthThree f := fun r hr => (shape r hr).1.le
  constructor
  · intro shares
    have realised (b : Nat → Bool) (v : Copy Nat) (used : v ∈ f.toThreeOccurrence.vars) :
        signedValue (liftToCore f b (contractedCopy f v).1) (contractedCopy f v).2 = b v.1 :=
      (contractedCopy_read w repeated (lifted_core shape repeated b) used).trans (read_liftToCore w b used)
    have bitEq : (contractedCopy f x).2 = (contractedCopy f y).2 := by
      have equal := (realised (fun _ => false) x hx).trans (realised (fun _ => false) y hy).symm
      rw [shares] at equal
      exact value_inj _ _ _ equal
    have separates := (realised (fun v => v == x.1) x hx).symm.trans
      ((congrArg₂ signedValue (congrArg (liftToCore f (fun v => v == x.1)) shares) bitEq).trans
        (realised (fun v => v == x.1) y hy))
    have self : (x.1 == x.1) = true := by simp
    exact (beq_iff_eq.mp (separates.symm.trans self)).symm
  · intro same
    exact congrArg Prod.fst (contractedCopy_same shape repeated hx hy same)

noncomputable def sourceCoordinate (f : CNF Nat) (v : Nat) : Literal Nat :=
  if live : v ∈ f.vars then contractedCopy f (origin_has_copy live).choose else (v,false)

theorem contractedCopy_source {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    {x : Copy Nat} (live : x ∈ f.toThreeOccurrence.vars) :
    contractedCopy f x = sourceCoordinate f x.1 := by
  rw [sourceCoordinate,dite_eq_left (copy_in_source live)]
  apply contractedCopy_same shape repeated live
  · exact (origin_has_copy (copy_in_source live)).choose_spec.1
  · exact (origin_has_copy (copy_in_source live)).choose_spec.2.symm

theorem sourceCoordinate_injective {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f) :
    Set.InjOn (fun v => (sourceCoordinate f v).1) {v | v ∈ f.vars} := by
  intro v hv u hu names
  have atV := (origin_has_copy hv).choose_spec
  have atU := (origin_has_copy hu).choose_spec
  change v ∈ f.vars at hv
  change u ∈ f.vars at hu
  have together : (contractedCopy f (origin_has_copy hv).choose).1 =
      (contractedCopy f (origin_has_copy hu).choose).1 := by
    simpa only [sourceCoordinate,dite_eq_left hv,dite_eq_left hu] using names
  exact atV.2.symm.trans (((contractedCopy_class shape repeated atV.1 atU.1).mp together).trans atU.2)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
