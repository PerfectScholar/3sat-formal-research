import ResidualColourNeighbourhoodBoundaryNAEAffineSubsumption
import ResidualAffineClauseBatchNative
import ResidualColourNeighbourhoodBoundaryNAEParityAlternationNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open TwoTerminal (localRows)

set_option maxRecDepth 21000
set_option maxHeartbeats 6000000

def short (r : Row) : Bool := decide (r.length ≤ 3)

def requestsFor (r : Row) : XORSAT.System := if short r then pairs r else []

def requests (f : Formula) : XORSAT.System := (f.flatMap requestsFor).dedup

def report (s : Board) : Bool × XORSAT.System :=
  let qs := requests s.2
  let result := AffineSharedElimination.run (s.1,qs)
  (result.1,AffineClauseBatch.selected (qs,result.2))

theorem report_live (s : Board) : (report s).1 = true ↔ XORSAT.Satisfiable s.1 :=
  AffineSharedElimination.run_live (s.1,requests s.2)

theorem report_exact (s : Board) (e : AffineEquation Nat) :
    e ∈ (report s).2 ↔ e ∈ requests s.2 ∧ ∀ a, s.1.Holds a → e.Holds a := by
  constructor
  · intro used
    obtain ⟨⟨q,b⟩,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨zipped,hit⟩ := List.mem_filter.mp seen
    have yes : b = true := hit
    subst b
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp zipped
    obtain ⟨listed,trueAt⟩ := List.getElem?_zip_eq_some.mp atI
    obtain ⟨z,found,entailed⟩ := (AffineSharedElimination.run_replies (s.1,requests s.2) i).mp trueAt
    rw [listed] at found
    exact ⟨List.mem_of_getElem? listed,Option.some.inj found ▸ entailed⟩
  · rintro ⟨used,entailed⟩
    obtain ⟨i,listed⟩ := List.mem_iff_getElem?.mp used
    have trueAt := (AffineSharedElimination.run_replies (s.1,requests s.2) i).mpr ⟨_,listed,entailed⟩
    exact List.mem_map.mpr ⟨(e,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨listed,trueAt⟩),rfl⟩,rfl⟩

theorem requests_count (f : Formula) : (requests f).length ≤ 3*f.length := by
  apply (List.dedup_sublist _).length_le.trans
  induction f with
  | nil => decide
  | cons r rest ih =>
    have count : (requestsFor r).length ≤ 3 := by
      cases h : short r
      · simp [requestsFor,h]
      · simpa [requestsFor,h] using pairs_count r
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

def discharged (eqs : XORSAT.System) (found : Bool × XORSAT.System) (r : Row) : Bool :=
  if found.1 then
    if short r then (pairs r).any found.2.contains
    else direct eqs r
  else true

theorem discharged_exact (s : Board) {r : Row} (used : r ∈ s.2) :
    discharged s.1 (report s) r = true ↔ ∀ a, s.1.Holds a → Mix a r := by
  by_cases live : (report s).1 = true
  · simp only [discharged,live,ite_true]
    by_cases bound : short r = true
    · rw [ite_eq_left bound,short_entails_exact _ _ (of_decide_eq_true bound) ((report_live s).mp live)]
      simp only [List.any_eq_true,List.contains_iff_mem]
      constructor
      · rintro ⟨e,seen,fact⟩
        exact ⟨e,seen,((report_exact s e).mp fact).2⟩
      · rintro ⟨e,seen,fact⟩
        have listed : e ∈ requests s.2 := List.mem_dedup.mpr
          (List.mem_flatMap.mpr ⟨r,used,by simpa [requestsFor,bound] using seen⟩)
        exact ⟨e,seen,(report_exact s e).mpr ⟨listed,fact⟩⟩
    · rw [ite_eq_right bound]
      exact direct_exact ..
  · have impossible : ¬ XORSAT.Satisfiable s.1 := (report_live s).not.mp live
    have sem : ∀ a, s.1.Holds a → Mix a r := fun a ha => (impossible ⟨a,ha⟩).elim
    simpa [discharged,live] using sem

def trim (s : Board) : Board :=
  let facts := report s
  (s.1,s.2.filter (fun r => !discharged s.1 facts r))

theorem trim_exact (s : Board) (a : Nat → Bool) :
    FourBoundary.Affine.Joint.Holds (trim s) a ↔ FourBoundary.Affine.Joint.Holds s a := by
  change (s.1.Holds a ∧ CNF.evalNAE a (s.2.filter (fun r => !discharged s.1 (report s) r)) = true) ↔ _
  rw [FourBoundary.Affine.Joint.Holds,models_iff,models_iff]
  constructor
  · rintro ⟨aff,remain⟩
    refine ⟨aff,fun r used => ?_⟩
    by_cases implied : discharged s.1 (report s) r = true
    · exact (discharged_exact s used).mp implied a aff
    · exact remain r (List.mem_filter.mpr ⟨used,by simp [implied]⟩)
  · rintro ⟨aff,all⟩
    exact ⟨aff,fun r used => all r (List.mem_filter.mp used).1⟩

theorem trim_sat (s : Board) : BoardSat (trim s) ↔ BoardSat s := exists_congr (trim_exact s)

theorem trim_raw_sublist (s : Board) : (trim s).2.Sublist s.2 := List.filter_sublist

theorem trim_raw_vars (s : Board) : (trim s).2.vars ⊆ s.2.vars :=
  (((trim_raw_sublist s).flatten).map Prod.fst).subset

theorem trim_idempotent (s : Board) : trim (trim s) = trim s := by
  apply Prod.ext
  · rfl
  · change ((trim s).2.filter (fun r => !discharged (trim s).1 (report (trim s)) r)) = (trim s).2
    apply List.filter_eq_self.mpr
    intro r used
    have data := List.mem_filter.mp (show r ∈ s.2.filter
      (fun r => !discharged s.1 (report s) r) from used)
    have retained : ¬ (∀ a, s.1.Holds a → Mix a r) := fun goal => by
      have hit := (discharged_exact s data.1).mpr goal
      simp [hit] at data
    have no : discharged (trim s).1 (report (trim s)) r ≠ true :=
      fun yes => retained ((discharged_exact (trim s) used).mp yes)
    simp [no]

def seed (s : Board) : Board :=
  (s.1 ++ NeutralWires.Quotient.paritySystem (NeutralWires.ParityClosure.edges s.2),s.2)

theorem seed_exact (s : Board) (a : Nat → Bool) : FourBoundary.Affine.Joint.Holds (seed s) a ↔ FourBoundary.Affine.Joint.Holds s a := by
  simp only [seed,FourBoundary.Affine.Joint.Holds,AffineSystem.Holds,List.forall_mem_append]
  constructor
  · rintro ⟨⟨eqs,_⟩,raw⟩
    exact ⟨eqs,raw⟩
  · rintro ⟨eqs,raw⟩
    exact ⟨⟨eqs,(NeutralWires.Quotient.parity_exact ..).mpr
      (fun e used => NeutralWires.ParityClosure.edges_sound raw e used)⟩,raw⟩

theorem seed_sat (s : Board) : BoardSat (seed s) ↔ BoardSat s := exists_congr (seed_exact s)

#print axioms report_exact
#print axioms requests_count
#print axioms discharged_exact
#print axioms trim_exact
#print axioms trim_idempotent
#print axioms seed_exact

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption
