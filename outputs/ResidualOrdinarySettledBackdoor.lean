import ResidualOrdinaryBalancedPairBackdoor
import ResidualCNFParityEliminationIsolatedTrianglesSourceClosure

namespace CanonicalResidual.OrdinarySettledBackdoor

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open OrdinaryBalancedBackdoor (Packet size separate Fits)
open OrdinaryBalancedPairBackdoor (PairPlan Plan share pairFit pairBoards planFit planBoards fitsHalves pairs)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections (Section boards)
open ParityElimination.WidthTwo.IsolatedTriangles (settleSource settleSource_sat settleSource_count_le stage_size)

set_option maxRecDepth 23000
set_option maxHeartbeats 9500000

theorem settled_vars (f : Formula) : (settleSource f).distinctVars ⊆ f.distinctVars := by
  intro v used
  have here := CNF.mem_distinctVars.mp used
  have positive := List.count_pos_iff.mpr here
  exact CNF.mem_distinctVars.mpr (List.count_pos_iff.mp
    (Nat.lt_of_lt_of_le positive (settleSource_count_le f v)))

theorem settled_count (f : Formula) : (settleSource f).distinctVars.length ≤ f.distinctVars.length :=
  (CNF.nodup_distinctVars _).length_le_of_subset (settled_vars f)

theorem settled_bits (f : Formula) : (encCNF (settleSource f)).length ≤ (encCNF f).length := by
  unfold settleSource
  generalize f.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (stage_size _).2.1.trans ih

def settledSection (f : Formula) : Section := separate (settleSource f)

def firstSide (p : Packet) (v : Nat) (b : Bool) : Section :=
  settledSection (p.2.restrict v b)

def secondSide (p : Packet) (u v : Nat) (a b : Bool) : Section :=
  settledSection ((p.2.restrict u a).restrict v b)

def onePlan (p : Packet) (v : Nat) : Plan :=
  .inl (share (firstSide p v false) (firstSide p v true))

def pairAt (p : Packet) (u v : Nat) (a : Bool) : PairPlan :=
  share (secondSide p u v a false) (secondSide p u v a true)

def twoPlan (p : Packet) (ends : Nat × Nat) : Plan :=
  .inr (pairAt p ends.1 ends.2 false,pairAt p ends.1 ends.2 true)

theorem settled_section_exact (f : Formula) : Fits (settledSection f) ↔ f.Satisfiable :=
  (OrdinaryBalancedBackdoor.section_exact _).trans (settleSource_sat f)

private theorem phase_exact (f : Formula) (v : Nat) :
    pairFit (share (settledSection (f.restrict v false)) (settledSection (f.restrict v true))) ↔ f.Satisfiable :=
  (OrdinaryBalancedPairBackdoor.share_exact _ _).trans
    ((or_congr (settled_section_exact _) (settled_section_exact _)).trans (CNF.satisfiable_iff_restrict f v).symm)

theorem one_exact (p : Packet) (v : Nat) : planFit (onePlan p v) ↔ OrdinaryBalancedBackdoor.Sat p :=
  phase_exact p.2 v

theorem two_exact (p : Packet) (ends : Nat × Nat) : planFit (twoPlan p ends) ↔ OrdinaryBalancedBackdoor.Sat p :=
  (or_congr (phase_exact ..) (phase_exact ..)).trans (CNF.satisfiable_iff_restrict p.2 ends.1).symm

def chooseOne (p : Packet) : Option Nat :=
  p.2.distinctVars.find? (fun v => fitsHalves p (onePlan p v))

def choosePair (p : Packet) : Option (Nat × Nat) :=
  (pairs p.2.distinctVars).find? (fun ends => fitsHalves p (twoPlan p ends))

def choosePlan (p : Packet) : Option Plan :=
  ((chooseOne p).map (onePlan p)).orElse (fun _ => (choosePair p).map (twoPlan p))

private theorem all_halves {p : Packet} {plan : Plan} (pass : fitsHalves p plan = true) :
    ∀ b ∈ planBoards plan, 2*size b ≤ size p :=
  fun _ used => of_decide_eq_true (List.all_eq_true.mp pass _ used)

theorem chooseOne_spec {p : Packet} {v : Nat} (hit : chooseOne p = some v) :
    v ∈ p.2.distinctVars ∧ ∀ b ∈ planBoards (onePlan p v),2*size b ≤ size p :=
  ⟨List.mem_of_find?_eq_some hit,all_halves (List.find?_some (p := fun v => fitsHalves p (onePlan p v)) hit)⟩

theorem choosePair_spec {p : Packet} {ends : Nat × Nat} (hit : choosePair p = some ends) :
    ends.1 ∈ p.2.distinctVars ∧ ends.2 ∈ p.2.distinctVars ∧ ends.1 < ends.2 ∧
      ∀ b ∈ planBoards (twoPlan p ends),2*size b ≤ size p := by
  obtain ⟨u,hu,entry⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨v,inside,rfl⟩ := List.mem_map.mp entry
  obtain ⟨hv,order⟩ := List.mem_filter.mp inside
  exact ⟨hu,hv,of_decide_eq_true order,all_halves (List.find?_some (p := fun e => fitsHalves p (twoPlan p e)) hit)⟩

theorem choose_cases {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) :
    (∃ v,chooseOne p = some v ∧ plan = onePlan p v) ∨
      (∃ ends,choosePair p = some ends ∧ plan = twoPlan p ends) := by
  cases single : chooseOne p with
  | some v =>
    exact .inl ⟨v,rfl,Option.some.inj (by simpa [choosePlan,single] using picked.symm)⟩
  | none =>
    have selected : (choosePair p).map (twoPlan p) = some plan := by simpa [choosePlan,single] using picked
    obtain ⟨ends,hit,eq⟩ := Option.map_eq_some_iff.mp selected
    exact .inr ⟨ends,hit,eq.symm⟩

theorem choose_fit {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) : planFit plan ↔ OrdinaryBalancedBackdoor.Sat p := by
  rcases choose_cases picked with ⟨v,_,rfl⟩ | ⟨e,_,rfl⟩
  · exact one_exact p v
  · exact two_exact p e

theorem choose_smaller {p b : Packet} {plan : Plan} (picked : choosePlan p = some plan)
    (used : b ∈ planBoards plan) : size b < size p := by
  have smaller {v : Nat} (live : v ∈ p.2.distinctVars) (half : 2*size b ≤ size p) : size b < size p := by
    have positive : 0 < size p := List.length_pos_of_mem live
    omega
  rcases choose_cases picked with ⟨v,hit,rfl⟩ | ⟨ends,hit,rfl⟩
  · exact smaller (chooseOne_spec hit).1 ((chooseOne_spec hit).2 b used)
  · exact smaller (choosePair_spec hit).1 ((choosePair_spec hit).2.2.2 b used)

#print axioms settled_vars
#print axioms settled_bits
#print axioms settled_section_exact
#print axioms choose_fit
#print axioms choose_smaller

end CanonicalResidual.OrdinarySettledBackdoor
