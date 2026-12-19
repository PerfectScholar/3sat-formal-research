import ResidualSeedAutarkyCompactSymbolicBoundary

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic.Controls

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open TwoTerminal (Names)
open TwoTerminal.SignedIncidence.Components (discover_mem discover_nodup discover_count)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 22000
set_option maxHeartbeats 6600000

theorem local_requests_linear (q : Query) :
    (regions q).length + ((regions q).map List.length).sum ≤ 2 * q.1.distinctVars.length := by
  have unique : (regions q).Nodup := discover_nodup (query q)
  have flatUnique : (regions q).flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun _ seen => Blocks.block_unique (discover_mem.mp seen),?_⟩
    apply List.Pairwise.imp_of_mem _ unique
    intro h g hh hg neq
    exact List.disjoint_left.mpr (fun _ left right => neq (agree hh hg left right))
  have used : (regions q).flatten ⊆ q.1.distinctVars := by
    intro v hv
    obtain ⟨s,hs,seen⟩ := List.mem_flatten.mp hv
    exact ((active_iff q v).mp (Blocks.block_scope (discover_mem.mp hs) seen)).1
  have mass := flatUnique.length_le_of_subset used
  have count : (regions q).length ≤ q.1.distinctVars.length :=
    (discover_count (query q)).trans (List.length_filter_le _ _)
  rw [← List.length_flatten]
  omega

private def mask (xs : Names) (v : Nat) := xs.contains v

/-- An interface can require a genuine ternary constraint even with one eliminated name. -/
def freeActivation : CNF Nat :=
  [[(0,true),(1,true),(8,true)],[(8,false),(2,true),(10,false)],Compact.mutex 3]

def needsTernary : CNF Nat := [(10,true)] :: freeActivation

theorem free_activation_all_modes (mode : Nat → Bool) :
    ∃ a : Nat → Bool,Fits freeActivation [0,1,2] mode a := by
  let a (v : Nat) := if v ∈ ([0,1,2] : Names) then mode v else v == 8
  refine ⟨a,?_,fun v hv => ite_eq_left hv⟩
  have on : a 8 = true := rfl
  have off9 : a 9 = false := rfl
  have off10 : a 10 = false := rfl
  simp [freeActivation,Compact.mutex,AutarkyWidth.rail,AutarkyWidth.original,AutarkyWidth.complement,
    CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,on,off9,off10]

theorem ternary_packet_declines : packet needsTernary [0,1,2] = none := by
  cases chosen : packet needsTernary [0,1,2] with
  | none => rfl
  | some h =>
    obtain ⟨binary,exactly⟩ := packet_exact chosen
    have modelA : h.eval (mask [0]) = true := (exactly _).mpr
      ⟨mask [0,10],by decide +kernel,by intro v hv; rcases (by simpa using hv : v = 0 ∨ v = 1 ∨ v = 2)
        with rfl | rfl | rfl <;> rfl⟩
    have modelB : h.eval (mask [1]) = true := (exactly _).mpr
      ⟨mask [1,10],by decide +kernel,by intro v hv; rcases (by simpa using hv : v = 0 ∨ v = 1 ∨ v = 2)
        with rfl | rfl | rfl <;> rfl⟩
    have modelC : h.eval (mask [2]) = true := (exactly _).mpr
      ⟨mask [2,8,10],by decide +kernel,by intro v hv; rcases (by simpa using hv : v = 0 ∨ v = 1 ∨ v = 2)
        with rfl | rfl | rfl <;> rfl⟩
    let maj (v : Nat) := BoundaryStates.majority (mask [0] v) (mask [1] v) (mask [2] v)
    have model := BinaryCoreSummary.widthTwo_majority h binary (mask [0]) (mask [1]) (mask [2])
      modelA modelB modelC
    obtain ⟨a,sat,agrees⟩ := (exactly maj).mp model
    have noX : a 0 = false := agrees 0 (by decide)
    have noY : a 1 = false := agrees 1 (by decide)
    have noZ : a 2 = false := agrees 2 (by decide)
    have on : a 10 = true := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using
        (CNF.eval_eq_true_iff ..).mp sat [(10,true)] List.mem_cons_self
    simp [needsTernary,freeActivation,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      Literal.eval,noX,noY,noZ,on] at sat
    exact (Bool.false_ne_true (sat.2.1.symm.trans sat.1)).elim

def edge (n i : Nat) : CNF Nat :=
  let j := (i+1)%n
  let v := n+i
  [[(i,true),(j,true),(v,true)],[(i,true),(j,true),(v,false)],[(i,true),(v,false)]]

def cycle (n : Nat) : CNF Nat := [(0,false)] :: (List.range n).flatMap (edge n)

theorem four_boundary_names : repeated (cycle 4) = [0,1,2,3] := rfl

theorem one_local_activation_forbidden :
    ¬ ∃ a : Nat → Bool,(cycle 4).eval a = true ∧ a 4 = true := by
  rintro ⟨a,sat,on⟩
  have first := (CNF.eval_eq_true_iff ..).mp sat [(0,false)] (by decide +kernel)
  have second := (CNF.eval_eq_true_iff ..).mp sat [(0,true),(4,false)] (by decide +kernel)
  have off : a 0 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using first
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,off,on] at second

theorem next_local_activation_permitted :
    ∃ a : Nat → Bool,(cycle 4).eval a = true ∧ a 5 = true :=
  ⟨mask [1,2,3,5],by decide +kernel,rfl⟩

/-- The same scope size can admit an exact binary summary when the local phases cover every mode. -/
def wideRegion : CNF Nat :=
  [[(0,true),(8,true),(4,true)],[(1,true),(8,true),(5,true)],[(2,true),(8,true),(6,true)],
    [(8,false),(4,false)],Compact.mutex 3]

theorem wide_region_all_modes (mode : Nat → Bool) :
    ∃ a : Nat → Bool,Fits wideRegion [0,1,2] mode a := by
  let a (v : Nat) := if v ∈ ([0,1,2] : Names) then mode v else v == 8
  refine ⟨a,?_,fun v hv => ite_eq_left hv⟩
  have on : a 8 = true := rfl
  have off : a 4 = false := rfl
  have off9 : a 9 = false := rfl
  simp [wideRegion,Compact.mutex,AutarkyWidth.rail,AutarkyWidth.original,AutarkyWidth.complement,
    CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,on,off,off9]

#print axioms local_requests_linear
#print axioms wide_region_all_modes
#print axioms ternary_packet_declines
#print axioms free_activation_all_modes
#print axioms four_boundary_names
#print axioms one_local_activation_forbidden
#print axioms next_local_activation_permitted

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic.Controls
