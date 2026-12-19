import ResidualWidePairUnitDenial

/-! Share preparation across the structural check and the ordinary
capacity branch. When the source qualifies, keep one copy of a unit. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open PooledUnits.TriangleFree.Encoding (shapeCheck shapeCheck_exact shapeCheck_poly)
open PooledUnits.TriangleFree (NoTriangle)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

def eligible (p : CNF Nat × Clause Nat) : Bool := shapeCheck p.1 && distinctBinary p.2

def firstUnit (units : Clause Nat) : Clause Nat :=
  if units.isEmpty then [] else [units.headD (0,false)]

def prepare (p : CNF Nat × Clause Nat) : Bool × CNF Nat :=
  let raw := p.1.restrictList (denial p.2)
  let units := sourceUnits raw
  let check := eligible p
  (check,raw.restrictList (if check then firstUnit units else units))

theorem eligible_exact {p : CNF Nat × Clause Nat} (yes : eligible p = true) :
    HornPair.LinearThree p.1 ∧ NoTriangle p.1 ∧
      ∃ l r : Lit,p.2 = [l,r] ∧ l.1 ≠ r.1 := by
  have shape : shapeCheck p.1 = true := (Bool.and_eq_true_iff.mp yes).1
  have short : distinctBinary p.2 = true := (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨⟨linear,triangle⟩,_⟩ := (shapeCheck_exact p.1).mp shape
  have data := (Bool.and_eq_true_iff.mp short)
  obtain ⟨l,r,eq⟩ := List.length_eq_two.mp (beq_iff_eq.mp data.1)
  exact ⟨linear,triangle,l,r,eq,by simpa [eq] using bne_iff_ne.mp data.2⟩

theorem prepare_exact (p : CNF Nat × Clause Nat) : (prepare p).2 = ConditionalCapacity.residual p.1 p.2 := by
  let raw := p.1.restrictList (denial p.2)
  change raw.restrictList (if eligible p then firstUnit (sourceUnits raw) else sourceUnits raw) = unitPrep raw
  by_cases pass : eligible p = true
  · rw [ite_eq_left pass]
    obtain ⟨linear,triangle,l,r,query,apart⟩ := eligible_exact pass
    have layout : PooledUnits.QuietFrame.Layout raw := by
      change PooledUnits.QuietFrame.Layout (p.1.restrictList (denial p.2))
      rw [query]
      exact PooledUnits.TriangleFree.cofactor_layout linear triangle l.1 r.1 apart (!l.2) (!r.2)
    cases units : sourceUnits raw with
    | nil => simp [firstUnit,unitPrep,units]
    | cons w tail =>
      have present : w ∈ sourceUnits raw := units.symm ▸ List.mem_cons_self
      rw [unitPrep_single layout present]
      simp [firstUnit]
  · rw [ite_eq_right pass]
    rfl

def skipPrepared (p : Bool × CNF Nat) : Bool := p.1 && Bare.polarityWedge (wideRows p.2)

def declineCheck (p : CNF Nat × Clause Nat) : Bool := skipPrepared (prepare p)

theorem retains_old_decline {p : CNF Nat × Clause Nat} (hit : QuietBlocks.declineCheck p = true) :
    declineCheck p = true := by
  simp only [QuietBlocks.declineCheck,QuietBlocks.mayDecline,Bool.and_eq_true] at hit
  obtain ⟨⟨⟨shape,two⟩,empty⟩,wedge⟩ := hit
  have eq : ConditionalCapacity.residual p.1 p.2 = p.1.restrictList (denial p.2) := by
    have none := List.isEmpty_iff.mp empty
    simp only [ConditionalCapacity.residual,unitPrep,none,CNF.restrictList_nil]
  change (eligible p && Bare.polarityWedge (wideRows (prepare p).2)) = true
  rw [prepare_exact,eq]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨shape,two⟩,wedge⟩

theorem declineCheck_sound {p : CNF Nat × Clause Nat} (hit : declineCheck p = true) :
    inspect (ConditionalCapacity.residual p.1 p.2) = none := by
  have check : eligible p = true := (Bool.and_eq_true_iff.mp hit).1
  have polarity : Bare.polarityWedge (wideRows (ConditionalCapacity.residual p.1 p.2)) = true := by
    rw [← prepare_exact]
    exact (Bool.and_eq_true_iff.mp hit).2
  obtain ⟨linear,triangle,l,r,query,apart⟩ := eligible_exact check
  rw [query] at polarity ⊢
  let raw := p.1.restrictList (denial [l,r])
  classical
  by_cases none : sourceUnits raw = []
  · have eq : ConditionalCapacity.residual p.1 [l,r] = raw := by
      change raw.restrictList (sourceUnits raw) = raw
      rw [none,CNF.restrictList_nil]
    rw [eq] at polarity
    exact two_denial_declines linear triangle apart none polarity
  · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ none
    exact inspect_prepared_declines linear triangle apart hw polarity

theorem declineCheck_not_fresh {p : ConditionalCapacity.Feedback.Problem} {old : CNF Nat}
    {q : Clause Nat} (hit : declineCheck (ConditionalCapacity.Feedback.augmented p old,q) = true) :
    q ∉ ConditionalCapacity.Feedback.fresh p old := by
  intro recorded
  have reject := (ConditionalCapacity.Feedback.fresh_exact.mp recorded).2.2.2
  have abstains := declineCheck_sound hit
  simp [ConditionalCapacity.refutes,abstains] at reject

def inspectDenial (p : CNF Nat × Clause Nat) : Option Bool :=
  let prepared := prepare p
  if skipPrepared prepared then none else inspect prepared.2

theorem inspectDenial_exact (p : CNF Nat × Clause Nat) :
    inspectDenial p = inspect (ConditionalCapacity.residual p.1 p.2) := by
  change (if declineCheck p then none else inspect (prepare p).2) = _
  rw [prepare_exact]
  split
  · rename_i hit
    exact (declineCheck_sound hit).symm
  · rfl

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C R
private abbrev Q := encPair encBool C

private theorem eligible_poly : ComputableInPolyTime eligible P encBool := by
  have readAt (i : Nat) : ComputableInPolyTime (fun q : Clause Nat => q.getD i (0,false)) R L := by
    simpa only [List.getD_eq_getElem?_getD] using
      listGetDWithInput (id' (encIn := R)) (const i) ((0,false) : Lit)
  have two : ComputableInPolyTime distinctBinary R encBool :=
    bool_and' (beq (length_list L) (const 2)) (bool_not.comp (beq (readAt 0).fst' (readAt 1).fst'))
  exact bool_and' (shapeCheck_poly.comp (fst C R)) (two.comp (snd C R))

private theorem firstUnit_poly : ComputableInPolyTime firstUnit R R := by
  let isEmpty := listIsEmpty (encA := L) (encL := R)
  let h := listHeadDWithInput (id' (encIn := R)) (const ((0,false) : Lit))
  exact isEmpty.ite (const []) (cons' h (const []))

theorem prepare_poly : ComputableInPolyTime prepare P Q := by
  have flip : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  let raw := FloodClosure.restrictList_poly.comp ((fst C R).prod ((map flip).comp (snd C R)))
  let units := WidePairSupport.sourceUnits_poly.comp raw
  let pins := eligible_poly.ite (firstUnit_poly.comp units) units
  exact eligible_poly.prod (FloodClosure.restrictList_poly.comp (raw.prod pins))

private theorem skipPrepared_poly : ComputableInPolyTime skipPrepared Q encBool := by
  have wide : ComputableInPolyTime wideRows C C := filter (unary_lt' (const 2) (length_list L))
  exact bool_and' (fst encBool C) (Bare.polarityWedge_poly.comp (wide.comp (snd encBool C)))

theorem declineCheck_poly : ComputableInPolyTime declineCheck P encBool :=
  skipPrepared_poly.comp prepare_poly

theorem inspectDenial_poly : ComputableInPolyTime inspectDenial P (encOption encBool) :=
  (skipPrepared_poly.ite (const none) (Capacity.inspect_poly.comp (snd encBool C))).comp prepare_poly

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial

