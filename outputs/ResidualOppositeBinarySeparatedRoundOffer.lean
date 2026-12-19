import ResidualOppositeBinarySeparatedShellFrame

/-! On a live separated round, the only shell offer is its equality,
mixed candidates stay pending, and exterior offers use the exterior alone. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open ConditionalPartitionParity.Transversal.Range (activeEdge)
open AffineRelativeBasis (holds_append)
open Feedback (Target Pending parityRow parityRow_exact known known_exact offer offer_of_excluded
  excluded catalogue catalogue_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

private theorem outside_probe {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2)
    {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v) (a c : Bool) :
    phaseImpossible j (u,v) a c = phaseImpossible q (u,v) a c := by
  have notU : ¬ u < 5 := Nat.not_lt_of_ge hu
  have notV : ¬ v < 5 := Nat.not_lt_of_ge hv
  rw [routed_probe_exact b ok.1 outer board rows]
  simp only [routedPair,routedSlice,low,other,notU,notV,decide_false,Bool.false_eq_true,
    Bool.not_false,ite_false,ite_true,shell_board_live ok,Bool.not_true,Bool.false_or,
    phaseImpossible,pairSlice]

private theorem mixed_probe {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2)
    {u v : Nat} (hu : u < 5) (away : u ≠ 0) (hv : 5 ≤ v) (a c : Bool) :
    phaseImpossible j (u,v) a c = unaryImpossible q v c := by
  have off : ¬ v < 5 := Nat.not_lt_of_ge hv
  rw [routed_probe_exact b ok.1 outer board rows]
  simp only [routedPair,routedSlice,low,other,hu,off,decide_false,decide_true,Bool.false_eq_true,
    Bool.not_false,Bool.not_true,ite_false,ite_true,shell_single_live ok away,Bool.false_or,unaryImpossible]

private theorem local_probe {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2)
    (live : XORSAT.solve (settle (augment q)).1 = true) (a c : Bool) :
    phaseImpossible j (activeEdge b) a c = !(a == c) := by
  obtain ⟨hu,hv,_⟩ := active_edge_geometry b
  rw [routed_probe_exact b ok.1 outer board rows]
  simp only [routedPair,routedSlice,low,other,hu,hv,decide_true,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true,shell_pair_solve ok,live,Bool.or_false]

private theorem known_exterior {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q)
    (board : boardEq j.1 (L ++ q.1)) {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v) (s : Bool) :
    known (j.1,((u,v),s)) = known (q.1,((u,v),s)) := by
  apply Bool.eq_iff_iff.mpr
  rw [known_exact,known_exact]
  constructor
  · intro proof n fit
    let m := glue low (constantOffGuard b false) n
    have full : j.1.Holds m := (board m).mpr ((holds_append ..).mpr
      ⟨glue_board_left ok.1 (ok.2 false),glue_board_right outer.1 fit⟩)
    have seen := (parityRow_exact m ((u,v),s)).mp (proof m full)
    apply (parityRow_exact n ((u,v),s)).mpr
    change (m u ^^ m v) = s at seen
    simpa [m,glue,low,Nat.not_lt_of_ge hu,Nat.not_lt_of_ge hv] using seen
  · intro proof m full
    exact proof m ((holds_append ..).mp ((board m).mp full)).2

theorem exterior_offer_exact {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2)
    {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v) (s : Bool) :
    offer (j,((u,v),s)) = offer (q,((u,v),s)) := by
  simp only [offer,known_exterior ok outer board hu hv]
  cases s <;> simp [excluded,outside_probe ok outer board rows hu hv]

private theorem contradict_known {j : Query} {t : Target} {m : Assignment}
    (full : j.1.Holds m) (opposite : (m t.1.1 ^^ m t.1.2) ≠ t.2) :
    known (j.1,t) = false :=
  Bool.eq_false_iff.mpr (fun h => opposite ((parityRow_exact m t).mp (known_exact.mp h m full)))

theorem open_mixed_offer {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q) (gate : exteriorOpen q = true)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2)
    {u v : Nat} (hu : u < 5) (away : u ≠ 0) (hv : 5 ≤ v)
    (used : v ∈ q.2.distinctVars) (s : Bool) :
    offer (j,((u,v),s)) = false := by
  obtain ⟨n,fit⟩ := (XORSAT.solve_eq_true_iff _).mp (exteriorOpen_board_live gate)
  let val := if s then n v else !n v
  let m := glue low (constantOffGuard b val) n
  have full : j.1.Holds m := (board m).mpr ((holds_append ..).mpr
    ⟨glue_board_left ok.1 (ok.2 val),glue_board_right outer.1 fit⟩)
  have differs : (m u ^^ m v) ≠ s := by
    have atU : m u = val := by simp [m,glue,low,hu,constantOffGuard,away]
    have atV : m v = n v := by simp [m,glue,low,Nat.not_lt_of_ge hv]
    rw [atU,atV]
    cases s <;> cases observed : n v <;> simp [val,observed]
  have notBoth : bothPinsRefuted q v = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hit : mixedScan q = true := List.any_eq_true.mpr ⟨v,used,h⟩
    have nope := (Bool.and_eq_true_iff.mp gate).2
    simp [hit] at nope
  rw [offer,contradict_known (t := ((u,v),s)) full differs]
  cases s <;>
    simpa [excluded,mixed_probe ok outer board rows hu away hv,bothPinsRefuted,Bool.and_comm] using notBoth

theorem open_shell_offer {b : Bool} {L : Equations} {q j : Query}
    (ok : ShellFrame b L) (outer : located (other low) q) (gate : exteriorOpen q = true)
    (board : boardEq j.1 (L ++ q.1)) (rows : j.2 = localRows b ++ q.2) (s : Bool) :
    offer (j,(activeEdge b,s)) = !s := by
  have live := (Bool.and_eq_true_iff.mp gate).1
  cases s
  · apply offer_of_excluded
    simp [excluded,local_probe ok outer board rows live]
  · obtain ⟨n,fit⟩ := (XORSAT.solve_eq_true_iff _).mp (exteriorOpen_board_live gate)
    obtain ⟨hu,hv,zu,zv,_⟩ := active_edge_geometry b
    let m := glue low (constantOffGuard b false) n
    have full : j.1.Holds m := (board m).mpr ((holds_append ..).mpr
      ⟨glue_board_left ok.1 (ok.2 false),glue_board_right outer.1 fit⟩)
    have differs : (m (activeEdge b).1 ^^ m (activeEdge b).2) ≠ true := by
      simp [m,glue,low,hu,hv,constantOffGuard,zu,zv]
    rw [offer,contradict_known (t := (activeEdge b,true)) full differs]
    simp [excluded,local_probe ok outer board rows live]

end CanonicalResidual.OppositeBinaryBalance.Separated
