import ResidualCNFParityEliminationMatchingSignedQuotientCoordinates

/-! The binary part of the oriented occurrence image contains exactly the cycle constraints. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SignedSaturation (smallRows)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
  (Copy cycles cycle_endpoints copy_offered split_copy_scope)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500

abbrev oriented (f : CNF Nat) : CNF Nat := formula (boundedImage f)

abbrev core (f : CNF Nat) : CNF Nat := smallRows (oriented f)

noncomputable def copyCoordinate (f : CNF Nat) (x : Copy Nat) : Literal Nat :=
  coordinates (split_bounds f).1 (ThreeSATThree.numberCopy x)

noncomputable def copyLiteral (f : CNF Nat) (l : Literal (Copy Nat)) : Literal Nat :=
  ((copyCoordinate f l.1).1,signedValue l.2 (copyCoordinate f l.1).2)

noncomputable def readCopy (f : CNF Nat) (a : Nat → Bool) (x : Copy Nat) : Bool :=
  signedValue (a (copyCoordinate f x).1) (copyCoordinate f x).2

private theorem copy_owner {f : CNF Nat} (w : WidthThree f) {x : Copy Nat} (used : x ∈ f.toThreeOccurrence.vars) :
    ThreeSATThree.numberCopy x ∈ (toThreeSATThree f).vars := by
  rw [numbered_split w,CNF.vars_relabel]
  exact List.mem_map_of_mem used

theorem copyCoordinate_injective {f : CNF Nat} (w : WidthThree f) :
    Set.InjOn (fun x => (copyCoordinate f x).1) {x | x ∈ f.toThreeOccurrence.vars} := by
  intro x hx y hy same
  exact ThreeSATThree.numberCopy_injective
    (coordinates_injective (split_bounds f).1 (copy_owner w hx) (copy_owner w hy) same)

private theorem coordinate_map (f : CNF Nat) (c : Clause (Copy Nat)) :
    (c.relabel ThreeSATThree.numberCopy).map
      (SignedPropagationSubstitution.rename (coordinates (split_bounds f).1)) =
        c.map (copyLiteral f) := by
  simp only [Clause.relabel,List.map_map]
  rfl

theorem oriented_row_forward {f : CNF Nat} (w : WidthThree f) (repeated : RepeatedNames f)
    {r : Clause Nat} (used : r ∈ oriented f) :
    ∃ c ∈ f.toThreeOccurrence, r.Perm (c.map (copyLiteral f)) := by
  have sw := (split_bounds f).1
  obtain ⟨i,read⟩ := outputRow_member.mp used
  let q := (toThreeSATThree f)[(sourceRow sw i).val]
  have hq : q ∈ toThreeSATThree f := List.getElem_mem (sourceRow sw i).isLt
  have perm := outputRow_perm sw (split_bounds f).2
    (split_distinct_clause_names w repeated) (split_both_signs w) i
  change (outputRow (boundedImage f) i).Perm (q.map (SignedPropagationSubstitution.rename (coordinates sw))) at perm
  rw [read] at perm
  rw [numbered_split w] at hq
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp hq
  refine ⟨c,hc,?_⟩
  rwa [← eq,coordinate_map] at perm

theorem oriented_row_reverse {f : CNF Nat} (w : WidthThree f) (repeated : RepeatedNames f)
    {c : Clause (Copy Nat)} (used : c ∈ f.toThreeOccurrence) :
    ∃ r ∈ oriented f, r.Perm (c.map (copyLiteral f)) := by
  have sw := (split_bounds f).1
  have mapped : c.relabel ThreeSATThree.numberCopy ∈ toThreeSATThree f := by
    rw [numbered_split w]
    exact List.mem_map_of_mem used
  obtain ⟨j,hj,atRow⟩ := List.mem_iff_getElem.mp mapped
  obtain ⟨i,read⟩ := (sourceRow_bijective sw).2 ⟨j,hj⟩
  have perm := outputRow_perm sw (split_bounds f).2
    (split_distinct_clause_names w repeated) (split_both_signs w) i
  have row := (congrArg (fun k : Fin (toThreeSATThree f).length => (toThreeSATThree f)[k.val]) read).trans atRow
  change (outputRow (boundedImage f) i).Perm
    ((toThreeSATThree f)[(sourceRow sw i).val].map (SignedPropagationSubstitution.rename (coordinates sw))) at perm
  rw [row,coordinate_map] at perm
  exact ⟨_,outputRow_member.mpr ⟨i,rfl⟩,perm⟩

theorem copyRow_eval {f : CNF Nat} {r : Clause Nat} {c : Clause (Copy Nat)}
    (perm : r.Perm (c.map (copyLiteral f))) (a : Nat → Bool) :
    r.eval a = c.eval (readCopy f a) := by
  have same (p : Literal (Copy Nat)) :
      a (copyLiteral f p).1 = (copyLiteral f p).2 ↔ readCopy f a p.1 = p.2 := by
    change a (copyCoordinate f p.1).1 = signedValue p.2 (copyCoordinate f p.1).2 ↔
      signedValue (a (copyCoordinate f p.1).1) (copyCoordinate f p.1).2 = p.2
    cases a (copyCoordinate f p.1).1 <;> cases p.2 <;> cases (copyCoordinate f p.1).2 <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,perm.mem_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨l,used,rfl⟩,on⟩
    exact ⟨l,used,(same l).mp on⟩
  · rintro ⟨l,used,on⟩
    exact ⟨copyLiteral f l,⟨l,used,rfl⟩,(same l).mpr on⟩

theorem copy_in_core {f : CNF Nat} (w : WidthThree f) (repeated : RepeatedNames f)
    {x : Copy Nat} (live : x ∈ f.toThreeOccurrence.vars) :
    (copyCoordinate f x).1 ∈ (core f).vars := by
  obtain ⟨c,hc,lit⟩ := copy_offered f (CNF.mem_distinctVars.mpr live) true
  have inSplit : c ∈ f.toThreeOccurrence := List.mem_append_right _ hc
  obtain ⟨r,hr,perm⟩ := oriented_row_reverse w repeated inSplit
  obtain ⟨v,_,cycle⟩ := List.mem_flatMap.mp hc
  have size : r.length = 2 :=
    perm.length_eq.trans ((List.length_map _).trans (CNF.length_of_mem_implicationCycle _ cycle))
  have inCore : r ∈ core f := List.mem_filter.mpr ⟨hr,by rw [size]; rfl⟩
  exact CNF.mem_vars.mpr
    ⟨r,inCore,(copyLiteral f (x,true)).2,perm.mem_iff.mpr (List.mem_map_of_mem lit)⟩

theorem cycle_core_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) (a : Nat → Bool) :
    (core f).eval a = true ↔ (cycles f).eval (readCopy f a) = true := by
  have w : WidthThree f := fun r hr => (shape r hr).1.le
  constructor
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨r,hr,perm⟩ := oriented_row_reverse w repeated (List.mem_append_right f.occurrenceClauses hc)
    obtain ⟨v,_,cycle⟩ := List.mem_flatMap.mp hc
    have size : r.length = 2 :=
      perm.length_eq.trans ((List.length_map _).trans (CNF.length_of_mem_implicationCycle _ cycle))
    have inCore : r ∈ core f := List.mem_filter.mpr ⟨hr,by rw [size]; rfl⟩
    rw [← copyRow_eval perm a]
    exact (CNF.eval_eq_true_iff ..).mp good r inCore
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨before,small⟩ := List.mem_filter.mp hr
    obtain ⟨c,hc,perm⟩ := oriented_row_forward w repeated before
    have size : r.length = c.length := perm.length_eq.trans (List.length_map _)
    rcases List.mem_append.mp hc with original | cycle
    · have occurs : c.relabel Prod.fst ∈ f := by
        rw [← CNF.relabel_occurrenceClauses f]
        exact List.mem_map_of_mem original
      have exactThree : c.length = 3 := by simpa [Clause.relabel] using (shape _ occurs).1
      simp [size,exactThree] at small
    · rw [copyRow_eval perm a]
      exact (CNF.eval_eq_true_iff ..).mp good c cycle

theorem cycle_agreement {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    (a : Nat → Bool) :
    (core f).eval a = true ↔ ∀ v ∈ f.distinctVars, ∀ x ∈ f.occurrenceCopies v,
      ∀ y ∈ f.occurrenceCopies v, readCopy f a x = readCopy f a y := by
  rw [cycle_core_exact shape repeated, CNF.eval_eq_true_iff]
  constructor
  · intro good v hv
    apply (CNF.eval_implicationCycle ..).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc => good c (List.mem_flatMap.mpr ⟨v,hv,hc⟩)
  · intro good c hc
    obtain ⟨v,hv,cycle⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp ((CNF.eval_implicationCycle ..).mpr (good v hv)) c cycle

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
