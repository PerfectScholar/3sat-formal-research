import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleClosure
import ResidualNAEQuadraticParityCoreSolverNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityAccount

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)
open Closure (names_iff)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def account (f : WeightedFormula) : ParityCore.Account :=
  ParityCore.assess (ParityCore.initial (TriangleLower.couplings f))

def scaledLower (f : WeightedFormula) : Int := 2*debit f+(account f).1

def pins (f : WeightedFormula) (t : Int) : Pins :=
  let s := account f
  ParityCore.pinsAt (2*t-2*debit f-(s.1:Int)) s.2

def pinOf (r : WeightedRow) : ParityCore.Pin :=
  let c := TriangleLower.encodeRow r
  (c.1,Budget.preferred c)

theorem account_bound (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    scaledLower f+(ParityCore.cost (ParityCore.badPin a) (account f).2:Int)≤2*cost f a := by
  have h := ParityCore.assess_bound a (ParityCore.initial (TriangleLower.couplings f))
  rw [ParityCore.start_cost] at h
  have cast : ((account f).1:Int)+(ParityCore.cost (ParityCore.badPin a) (account f).2:Int)≤
      (((TriangleLower.couplings f).map (Budget.defect a)).sum:Int) := by exact_mod_cast h
  have read := TriangleLower.pack_bound f a g
  unfold scaledLower
  omega

theorem lower_bound (f : WeightedFormula) (a : Nat→Bool) (g : Good f) :
    scaledLower f≤2*cost f a := by
  have b := account_bound f a g
  have nn : (0:Int)≤(ParityCore.cost (ParityCore.badPin a) (account f).2:Int) := Int.natCast_nonneg _
  omega

theorem pin_data (f : WeightedFormula) (t : Int) (p : ParityCore.Pin) (h : p∈pins f t) :
    ∃ r∈(account f).2,2*t-2*debit f-((account f).1:Int)<(r.2:Int) ∧ r.1=p := by
  obtain ⟨r,rm,e⟩ := List.mem_map.mp h
  obtain ⟨rm,yes⟩ := List.mem_filter.mp rm
  exact ⟨r,rm,of_decide_eq_true yes,e⟩

theorem incurred (a : Nat→Bool) (rows : ParityCore.Capacities) (r : ParityCore.Capacity)
    (rm : r∈rows) (bad : ParityCore.badPin a r.1=true) :
    r.2≤ParityCore.cost (ParityCore.badPin a) rows := by
  induction rows with
  | nil => cases rm
  | cons x xs ih =>
    rcases List.mem_cons.mp rm with rfl | tail
    · simp [ParityCore.cost,bad]
    · exact (ih tail).trans (Nat.le_add_left ..)

theorem pins_fit (f : WeightedFormula) (t : Int) (a : Nat→Bool) (g : Good f)
    (paid : cost f a≤t) : (equations (pins f t)).Holds a := by
  apply (pins_hold _ _).mpr
  intro p hp
  obtain ⟨r,rm,tight,rfl⟩ := pin_data f t p hp
  by_contra off
  have charge := incurred a _ r rm (bne_iff_ne.mpr off)
  have cast : (r.2:Int)≤(ParityCore.cost (ParityCore.badPin a) (account f).2:Int) := by exact_mod_cast charge
  have bound := account_bound f a g
  unfold scaledLower at bound
  omega

theorem pins_consistent (f : WeightedFormula) (t : Int) :
    XORSAT.solve (equations (pins f t))=true := by
  have full := ParityCore.assess_consistent (ParityCore.initial_valid (TriangleLower.couplings f))
  obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp full
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨a,(pins_hold _ _).mpr ?_⟩
  intro p hp
  obtain ⟨r,rm,_,rfl⟩ := pin_data f t p hp
  exact (pins_hold _ _).mp fit _ (List.mem_map_of_mem rm)

theorem pin_source (f : WeightedFormula) (t : Int) (p : ParityCore.Pin) (hp : p∈pins f t) :
    ∃ r∈f,r.1.length=2 ∧ pinOf r=p := by
  obtain ⟨r,rm,_,rfl⟩ := pin_data f t p hp
  have initialUsed := ParityCore.account_source (0,TriangleLower.couplings f) (List.mem_map_of_mem rm)
  obtain ⟨c,cm,_,eq⟩ := ParityCore.starting_source initialUsed
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp cm
  obtain ⟨qm,yes⟩ := List.mem_filter.mp qm
  exact ⟨q,qm,by simpa [TriangleLower.isBinary] using yes,eq.symm⟩

theorem row_endpoints (r : WeightedRow) (width : r.1.length=2) :
    carries (pinOf r).1.1 r.1=true ∧ carries (pinOf r).1.2 r.1=true := by
  rcases r with ⟨row,w⟩
  obtain _ | ⟨l,_ | ⟨q,_ | ⟨u,us⟩⟩⟩ := row
  · simp at width
  · simp at width
  · have a : carries l.1 [l,q]=true := carries_exact.mpr ⟨l,by simp,rfl⟩
    have b : carries q.1 [l,q]=true := carries_exact.mpr ⟨q,by simp,rfl⟩
    by_cases h : l.1≤q.1 <;> simp [pinOf,TriangleLower.encodeRow,TriangleLower.encodePair,h,a,b]
  · simp at width

theorem pins_endpoints (f : WeightedFormula) (t : Int) :
    ∀ p∈pins f t,p.1.1∈names f ∧ p.1.2∈names f := by
  intro p hp
  obtain ⟨r,rm,width,rfl⟩ := pin_source f t p hp
  have e := row_endpoints r width
  exact ⟨(names_iff _ _).mpr ⟨r,rm,e.1⟩,(names_iff _ _).mpr ⟨r,rm,e.2⟩⟩

theorem fitted_row_zero (f : WeightedFormula) (t : Int) (a : Nat→Bool) (g : Good f)
    (fit : (equations (pins f t)).Holds a) (r : WeightedRow) (rm : r∈f)
    (width : r.1.length=2) (inPins : pinOf r∈pins f t) : penalty r.2 r.1 a=0 := by
  have eq := (pins_hold _ _).mp fit _ inPins
  change edgeBit a (TriangleLower.encodeRow r).1=Budget.preferred (TriangleLower.encodeRow r) at eq
  have zero : Budget.defect a (TriangleLower.encodeRow r)=0 := by simp [Budget.defect,eq]
  have read := TriangleLower.row_defect r a (g r rm).1 (g r rm).2.2 width
  rw [zero] at read
  omega

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev A := ParityCore.encAccount
private abbrev Ps := ParityCore.encPins
private abbrev P := ParityCore.encPin
private abbrev X := encPair Ws I

theorem account_poly : ComputableInPolyTime account Ws A :=
  ParityCore.assess_poly.comp (ParityCore.initial_poly.comp TriangleLower.couplings_poly)

theorem lower_poly : ComputableInPolyTime scaledLower Ws I :=
  intBin_add' (intBin_mul' (const 2) debit_poly) (intBin_natCast.comp account_poly.fst')

theorem pins_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>pins p.1 p.2) X Ps := by
  let src := fst X A
  let acc := snd X A
  let before := intBin_sub' (intBin_mul' (const 2) src.snd')
    (intBin_mul' (const 2) (debit_poly.comp src.fst'))
  let slack := intBin_sub' before (intBin_natCast.comp acc.fst')
  have body := ParityCore.pinsAt_poly.comp (slack.prod acc.snd')
  exact body.comp (id'.prod (account_poly.comp (fst Ws I)))

theorem pin_of_poly : ComputableInPolyTime pinOf W P := by
  let c := TriangleLower.encode_row_poly
  exact c.fst'.prod (intBin_lt' (const 0) c.snd')

#print axioms account_bound
#print axioms lower_bound
#print axioms pins_fit
#print axioms pins_consistent
#print axioms pin_source
#print axioms pins_endpoints
#print axioms fitted_row_zero
#print axioms account_poly
#print axioms pins_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityAccount
