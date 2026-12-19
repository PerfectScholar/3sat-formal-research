import ResidualSeedAutarkyCompactBoundaryTablesSolve

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Controls

open Cslib.Logic.PL

set_option maxRecDepth 18500
set_option maxHeartbeats 2400000

def bridge (x y z v : Nat) : CNF Nat := [[(x,true),(y,true),(v,true)],[(v,false),(z,true)]]

def marker (base v : Nat) : CNF Nat :=
  [[(v,true),(base+4*v,true),(base+4*v+1,true)],[(v,true),(base+4*v+2,true),(base+4*v+3,true)]]

def path (n : Nat) : CNF Nat :=
  [[(0,false)],[(1,false)]] ++
    (List.range n).flatMap (fun i => bridge i (i+1) (i+2) (n+4+i)) ++
    (List.range (n+2)).flatMap (marker (2*n+6))

def cycle (n : Nat) : CNF Nat :=
  (List.range n).flatMap (fun i => bridge i ((i+1)%n) ((i+2)%n) (n+4+i)) ++
    (List.range n).flatMap (marker (2*n+6))

/-- The local region may require a ternary relation before any rail is requested. -/
theorem bridge_exact {x y z v : Nat} (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (mode : Nat → Bool) :
    (∃ a,Fits (bridge x y z v) [x,y,z] mode a) ↔
      mode x = true ∨ mode y = true ∨ mode z = true := by
  constructor
  · rintro ⟨a,sat,agrees⟩
    have ax : a x = mode x := agrees x (by simp)
    have ay : a y = mode y := agrees y (by simp)
    have az : a z = mode z := agrees z (by simp)
    cases hx : mode x <;> cases hy : mode y <;> cases hz : mode z <;>
      cases hv : a v <;>
      simp [bridge,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
        ax,ay,az,hx,hy,hz,hv] at sat ⊢
  · intro good
    let a := Function.update mode v (mode z)
    have ax : a x = mode x := Function.update_of_ne hvx.symm _ _
    have ay : a y = mode y := Function.update_of_ne hvy.symm _ _
    have az : a z = mode z := Function.update_of_ne hvz.symm _ _
    have av : a v = mode z := Function.update_self _ _ _
    refine ⟨a,?_,?_⟩
    · cases hx : mode x <;> cases hy : mode y <;> cases hz : mode z <;>
        simp [bridge,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
          ax,ay,az,av,hx,hy,hz] at good ⊢
    · intro p hp
      rcases (by simpa using hp : p = x ∨ p = y ∨ p = z) with rfl | rfl | rfl
      · exact ax
      · exact ay
      · exact az

private def mask (xs : List Nat) (v : Nat) := xs.contains v

theorem bridge_has_no_binary_summary :
    ¬ ∃ h : CNF Nat,(∀ r ∈ h,r.length ≤ 2) ∧
      ∀ mode : Nat → Bool,h.eval mode = true ↔ ∃ a,Fits (bridge 0 1 2 10) [0,1,2] mode a := by
  rintro ⟨h,binary,exactly⟩
  have test (mode : Nat → Bool) := (exactly mode).trans
    (bridge_exact (by decide) (by decide) (by decide) mode)
  have modelA : h.eval (mask [0]) = true := (test _).mpr (Or.inl rfl)
  have modelB : h.eval (mask [1]) = true := (test _).mpr (Or.inr (Or.inl rfl))
  have modelC : h.eval (mask [2]) = true := (test _).mpr (Or.inr (Or.inr rfl))
  let maj (v : Nat) := BoundaryStates.majority (mask [0] v) (mask [1] v) (mask [2] v)
  have accepted : h.eval maj = true :=
    BinaryCoreSummary.widthTwo_majority h binary (mask [0]) (mask [1]) (mask [2]) modelA modelB modelC
  rcases (test maj).mp accepted with x | y | z <;> contradiction

theorem replay_declines_bridge {bs : List (CNF Nat)}
    (ready : Replay.slices (bridge 0 1 2 10) = some bs) :
    Replay.summary (bridge 0 1 2 10) [0,1,2] bs = none := by
  cases hit : Replay.summary (bridge 0 1 2 10) [0,1,2] bs with
  | none => rfl
  | some h =>
    exact (bridge_has_no_binary_summary ⟨h,Replay.summary_exact (Replay.slices_exact ready).1 hit⟩).elim

/-- The same three-port regions can exceed the width bound when they are connected cyclically. -/
theorem dense_cycle_stalls :
    (order (scopes (cycle 5,Symbolic.repeated (cycle 5))
      (regions (cycle 5,Symbolic.repeated (cycle 5))))).isNone = true := by
  decide +kernel

#print axioms bridge_exact
#print axioms bridge_has_no_binary_summary
#print axioms replay_declines_bridge
#print axioms dense_cycle_stalls

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Controls
