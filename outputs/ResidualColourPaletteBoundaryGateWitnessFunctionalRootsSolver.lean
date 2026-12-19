import ResidualColourPaletteBoundaryGateWitnessFunctionalRoots
import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverPairNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots

open Cslib.Logic.PL Cslib.Complexity
open Support (Scope Setup)
open WitnessSplit (Covered)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)

namespace PairCover
export CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair
  (extras mem_extras check check_iff check_sound exact_with_two)
end PairCover

set_option maxRecDepth 6500
set_option maxHeartbeats 1900000

private theorem covered_subset {t : Support.Table} {f g : CNF Nat} (sub : f ⊆ g)
    (cover : Covered t g) : Covered t f := by
  obtain ⟨ps,_,clique,hit⟩ := cover
  let relevant := ps.filter f.flatten.contains
  refine ⟨relevant,fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2,?_,?_⟩
  · apply (Witness.clique_exact _).mpr
    intro p hp q hq
    exact (Witness.clique_exact _).mp clique p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1
  · intro r hr
    obtain ⟨p,hp,chosen⟩ := hit r (sub hr)
    exact ⟨p,hp,List.mem_filter.mpr ⟨chosen,List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨r,hr,hp⟩)⟩⟩

theorem whole_covered (s : Scope) : Covered s.1 s.2 ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  constructor
  · intro all g hg
    exact covered_subset (fun r hr => (WitnessSplit.components_cover s r).mp (List.mem_flatten.mpr ⟨g,hg,hr⟩)) all
  · intro components
    exact covered_subset (fun r hr => (WitnessSplit.components_cover s r).mpr hr)
      (WitnessSplit.covered_join (WitnessSplit.components_separate s) components)

def preparedScope (q : Bool × Setup) : Scope := (q.2.1.1,WitnessSplit.trim q.2.1)

def foldPrepared (q : Bool × Setup) : CNF Nat := if q.1 then [[]] else fold (preparedScope q)

def foldCNF (f : CNF Nat) : CNF Nat := foldPrepared (WitnessSplit.prepare f)

private theorem board_flag (f : CNF Nat) : (WitnessSplit.prepare f).1 = true ↔ ¬ (Cones.board f).Satisfiable :=
  GuardImplicationTable.conflict_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

theorem foldCNF_exact (f : CNF Nat) : (foldCNF f).Satisfiable ↔ f.Satisfiable := by
  rw [WitnessSplit.decomposition_exact f]
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · have no := (board_flag f).mp closed
    have route : foldCNF f = [[]] := by simp [foldCNF,foldPrepared,closed]
    rw [route]
    refine iff_of_false ?_ (fun h => no h.1)
    rintro ⟨a,ha⟩
    simp [CNF.eval_cons] at ha
  · have live : (Cones.board f).Satisfiable := not_not.mp (fun h => closed ((board_flag f).mpr h))
    have route : foldCNF f = fold (preparedScope (WitnessSplit.prepare f)) := by simp [foldCNF,foldPrepared,closed]
    rw [route,fold_exact]
    exact (whole_covered _).trans (and_iff_right live).symm

theorem foldCNF_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ foldCNF f,r.length ≤ 3 := by
  intro r hr
  unfold foldCNF foldPrepared at hr
  split at hr
  · obtain rfl := List.mem_singleton.mp hr
    decide
  · apply fold_width _ r hr
    intro d hd
    change d ∈ WitnessSplit.trim (WitnessSplit.prepare f).2.1 at hd
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hd
    have h : old ∈ Cones.wide f := used
    exact (List.length_filter_le ..).trans (width old (List.mem_filter.mp h).1)

theorem fold_extras (s : Scope) : PairCover.extras (fold s) =
    ((required s).filter fun u => Decidable.decide (2 < u.1.length)).map (fun u => u.1.map WitnessBinary.offer) := by
  let seed : Seed := (s.1,s.2.zipIdx)
  let base := compiled (seed,arcs seed)
  have empty : PairCover.extras base = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨original,length⟩ := PairCover.mem_extras.mp hd
    exact (Nat.not_lt_of_ge (compiled_binary _ d original)) length
  have splitExtras (a b : CNF Nat) : PairCover.extras (a ++ b) = PairCover.extras a ++ PairCover.extras b := by
    simp only [PairCover.extras,List.filter_append]
  change PairCover.extras (base ++ (required s).map (fun u => u.1.map WitnessBinary.offer)) = _
  rw [splitExtras,empty,List.nil_append]
  have test : (fun u : Row => !Decidable.decide (u.1.length ≤ 2)) =
      (fun u : Row => Decidable.decide (2 < u.1.length)) := by
    funext u
    by_cases small : u.1.length ≤ 2
    · have none : ¬ 2 < u.1.length := by omega
      simp [small,none]
    · have wide : 2 < u.1.length := by omega
      simp [small,wide]
  simp [PairCover.extras,ProjectionWidth.HornHull.isBinary,List.filter_map,Function.comp_def,test]

theorem pair_check_exact_if_short {f : CNF Nat} (small : (PairCover.extras f).length ≤ 2) :
    PairCover.check f = true ↔ ¬ f.Satisfiable := by
  cases view : PairCover.extras f with
  | nil =>
    refine ⟨PairCover.check_sound,?_⟩
    intro no
    apply (PairCover.check_iff f).mpr
    left
    rintro ⟨a,haa⟩
    apply no
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have narrow : r.length ≤ 2 := by
      by_contra bad
      have yes : r ∈ PairCover.extras f := PairCover.mem_extras.mpr ⟨hr,Nat.lt_of_not_ge bad⟩
      rw [view] at yes
      exact List.not_mem_nil yes
    exact (CNF.eval_eq_true_iff ..).mp haa r (List.mem_filter.mpr ⟨hr,decide_eq_true narrow⟩)
  | cons d ds =>
    cases ds with
    | nil =>
      have used : d ∈ PairCover.extras f := by rw [view]; exact List.mem_cons_self
      exact PairCover.exact_with_two used used (by intro p hp; rw [view] at hp; exact List.mem_cons_of_mem _ hp)
    | cons e es =>
      have rest : es = [] := by
        apply List.length_eq_zero_iff.mp
        rw [view] at small
        simp only [List.length_cons] at small
        omega
      subst es
      have left : d ∈ PairCover.extras f := by rw [view]; exact List.mem_cons_self
      have right : e ∈ PairCover.extras f := by rw [view]; exact List.mem_cons_of_mem _ List.mem_cons_self
      exact PairCover.exact_with_two left right (by rw [view])

def solveFolded (f : CNF Nat) : Option Bool :=
  if (PairCover.extras f).length ≤ 2 then some (!PairCover.check f)
  else CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.run ([],f)

theorem solve_folded_exact {f : CNF Nat} {b : Bool} (hit : solveFolded f = some b) : b = true ↔ f.Satisfiable := by
  classical
  unfold solveFolded at hit
  split at hit
  · rename_i small
    obtain rfl := Option.some.inj hit
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr (pair_check_exact_if_short small)).trans not_not
  · exact CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.run_exact hit

def run (f : CNF Nat) : Option Bool :=
  (solveFolded (foldCNF f)).orElse (fun _ => FunctionalReach.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ see => (solve_folded_exact see).trans (foldCNF_exact f))
    (fun _ see => FunctionalReach.run_exact see) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots
