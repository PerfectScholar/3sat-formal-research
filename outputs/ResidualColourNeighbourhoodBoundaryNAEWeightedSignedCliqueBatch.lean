import ResidualColourNeighbourhoodBoundaryNAEWeightedParityBatch
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueAccount

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins Table equations table expand expand_model expand_satisfies)
open Closure (names_iff)
open MassClosure (RuleSpec)
open Opposed (positions)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime


def next (t : Int) (f : WeightedFormula) : Option WeightedFormula :=
  ParityBatch.withPins f (SignedCliqueAccount.pins f t)

theorem next_data (f out : WeightedFormula) (t : Int) (hit : next t f=some out) :
    ∃ r∈f,r.1.length=2 ∧ SignedCliqueAccount.pinOf r∈SignedCliqueAccount.pins f t ∧
      out=ParityTransport.transport (table (names f) (SignedCliqueAccount.pins f t)) (f.erase r) := by
  unfold next ParityBatch.withPins at hit
  cases h : ParityBatch.select f (SignedCliqueAccount.pins f t) with
  | none => simp [h] at hit
  | some r =>
    have rm := List.mem_of_find?_eq_some h
    have tests : (TriangleLower.isBinary r && (SignedCliqueAccount.pins f t).contains (SignedCliqueAccount.pinOf r))=true :=
      List.find?_some (p:=fun q : WeightedRow=>TriangleLower.isBinary q &&
        (SignedCliqueAccount.pins f t).contains (SignedCliqueAccount.pinOf q)) h
    have full := Bool.and_eq_true_iff.mp tests
    exact ⟨r,rm,by simpa [TriangleLower.isBinary] using full.1,
      List.contains_iff_mem.mp full.2,by simpa [h] using hit.symm⟩

theorem next_none_iff (f : WeightedFormula) (t : Int) :
    next t f=none↔SignedCliqueAccount.pins f t=[] := by
  constructor
  · intro pending
    by_contra nonempty
    obtain ⟨p,ps,e⟩ := List.exists_cons_of_ne_nil nonempty
    have pm : p∈SignedCliqueAccount.pins f t := by rw [e]; exact List.mem_cons_self
    obtain ⟨r,rm,width,eq⟩ := SignedCliqueAccount.pin_source f t p pm
    have yes : (TriangleLower.isBinary r && (SignedCliqueAccount.pins f t).contains (SignedCliqueAccount.pinOf r))=true := by
      simp [TriangleLower.isBinary,width,eq,pm]
    have off : ParityBatch.select f (SignedCliqueAccount.pins f t)=none := by
      cases h : ParityBatch.select f (SignedCliqueAccount.pins f t) with
      | none => rfl
      | some r => simp [next,ParityBatch.withPins,h] at pending
    have no := List.find?_eq_none.mp off r rm
    rw [yes] at no
    contradiction
  · intro h
    simp [next,ParityBatch.withPins,ParityBatch.select,h]

theorem next_exact (f out : WeightedFormula) (t : Int) (g : Good f) (hit : next t f=some out) :
    FeasibleAt f t↔FeasibleAt out t := by
  obtain ⟨r,rm,width,inPins,rfl⟩ := next_data f out t hit
  let ps := SignedCliqueAccount.pins f t
  let tb := table (names f) ps
  have perm := List.perm_cons_erase rm
  constructor
  · rintro ⟨a,paid⟩
    have fit := SignedCliqueAccount.pins_fit f t a g paid
    have zero := SignedCliqueAccount.fitted_row_zero f t a g fit r rm width inPins
    have agree : ∀ x∈names (f.erase r),expand tb a x=a x := by
      intro x xm
      obtain ⟨q,qm,yes⟩ := (names_iff _ _).mp xm
      exact expand_model fit ((names_iff _ _).mpr ⟨q,List.erase_subset qm,yes⟩)
    rw [cost_perm perm] at paid
    change penalty r.2 r.1 a+cost (f.erase r) a≤t at paid
    refine ⟨a,?_⟩
    rw [ParityTransport.transport_cost]
    change cost (f.erase r) (expand tb a)≤t
    rw [ParityTransport.cost_agree _ _ _ agree]
    omega
  · rintro ⟨a,paid⟩
    rw [ParityTransport.transport_cost] at paid
    obtain ⟨model,fit⟩ := (XORSAT.solve_eq_true_iff _).mp (SignedCliqueAccount.pins_consistent f t)
    have all := expand_satisfies fit (SignedCliqueAccount.pins_endpoints f t) a
    have zero := SignedCliqueAccount.fitted_row_zero f t (expand tb a) g all r rm width inPins
    refine ⟨expand tb a,?_⟩
    rw [cost_perm perm]
    change penalty r.2 r.1 (expand tb a)+cost (f.erase r) (expand tb a)≤t
    rw [zero,zero_add]
    exact paid

theorem next_spec : RuleSpec next := by
  constructor
  · intro t f out g hit
    exact next_exact f out t g hit
  · intro t f out _ hit
    obtain ⟨r,rm,width,_,rfl⟩ := next_data f out t hit
    have eq := Opposed.positions_perm (List.perm_cons_erase rm)
    rw [Opposed.positions_cons,width] at eq
    rw [ParityTransport.transport_positions]
    omega
  · intro t f out _ hit
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    exact (List.length_map ..).le.trans List.erase_sublist.length_le
  · intro t f out g hit q qm
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
    exact (g s (List.erase_subset sm)).2.2
  · intro t f out g hit
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    rw [ParityTransport.transport_mass]
    exact SharedMeasure.mass_sublist List.erase_sublist (fun q qm=>(g q qm).2.2)
  · intro t f out _ hit x xm
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    exact ParityTransport.transport_names f (f.erase r) List.erase_subset _ _ xm

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev Ps := CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.encPins
private abbrev T := encList (encPair N (encPair N B))
private abbrev F := encPair Ws Ps
private abbrev X := encPair Ws I
private abbrev O := encOption Ws

theorem next_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>next p.2 p.1) X O := by
  have frame : ComputableInPolyTime (fun p : WeightedFormula×Int=>(p.1,SignedCliqueAccount.pins p.1 p.2)) X F :=
    (fst Ws I).prod SignedCliqueAccount.pins_poly
  refine (ParityBatch.with_pins_poly.comp frame).of_enc_eq ?_
  intro p
  rfl

#print axioms next_none_iff
#print axioms next_exact
#print axioms next_spec
#print axioms next_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueBatch


