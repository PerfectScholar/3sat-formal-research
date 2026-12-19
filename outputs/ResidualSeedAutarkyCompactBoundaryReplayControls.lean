import ResidualSeedAutarkyCompactBoundaryReplay
import ResidualSeedAutarkyCompactSymbolicBoundaryControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay.Controls

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open Symbolic (packet)
open Symbolic.Controls (freeActivation needsTernary ternary_packet_declines)
open GuardedRegions (collectAll)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 22500
set_option maxHeartbeats 1600000
attribute [local irreducible] Symbolic.packet Symbolic.region

def contrast (b : Bool) : CNF Nat := freeActivation ++ [[(0,b)],[(1,false)],[(2,false)]]
def adjacent : CNF Nat :=
  [[(0,true),(20,true),(21,true)],[(1,true),(22,true),(23,true)],[(2,true),(24,true),(25,true)]]
def discovered (b : Bool) : CNF Nat := contrast b ++ adjacent

private def boundary : Names := [0,1,2]
private def interior : Names := [8,10,9]
private def mask (names : Names) (v : Nat) := names.contains v

theorem discovered_cut (b : Bool) : Symbolic.repeated (discovered b) = boundary := by
  cases b <;> rfl

private theorem regions_shape (b : Bool) : regions (contrast b,boundary) = [interior] := by
  cases b <;> rfl

private theorem guard_shape (b : Bool) : guard (contrast b,boundary) = [[(0,b)],[(1,false)],[(2,false)]] := by
  cases b <;> rfl

private theorem local_shape (b : Bool) : localRows (contrast b) interior = freeActivation := by
  cases b <;> rfl

private theorem local_slices : slices freeActivation = some (pair freeActivation 8) := rfl

private theorem free_uniform : uniform (pin freeActivation 8 true) boundary = true := by
  let f := interiorRows (pin freeActivation 8 true) boundary
  have narrow : f.all (fun r => decide (r.length ≤ 2)) = true := rfl
  have rows (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 2 :=
    of_decide_eq_true (List.all_eq_true.mp narrow r hr)
  exact (ImplicationCover.check_model rows []).mpr
    ⟨mask [8],by decide +kernel,by simp⟩

private theorem local_summary : summary freeActivation boundary (pair freeActivation 8) = some [] := by
  have yes : (pair freeActivation 8).any (fun b => uniform b boundary) = true :=
    List.any_eq_true.mpr ⟨pin freeActivation 8 true,by simp [pair],free_uniform⟩
  simp only [summary,yes,ite_true]

private def record : Region := ([],[(interior,[],pair freeActivation 8)],[])

theorem compile_uses_two (b : Bool) :
    compile (contrast b,boundary) = some (assembled (contrast b,boundary) [record]) := by
  have selected : region (contrast b,boundary) interior = some record := by
    unfold region
    simp only [local_shape,local_slices,local_summary,Option.map_some,record]
  unfold compile
  rw [regions_shape,guard_shape]
  have narrow : ClauseMinimum.narrow ([[(0,b)],[(1,false)],[(2,false)]] : CNF Nat) = true := rfl
  simp only [narrow,ite_true,List.map_cons,List.map_nil,selected]
  rfl

theorem no_prior_query (b : Bool) :
    Symbolic.compile (contrast b,boundary) = none := by
  have absent : Symbolic.region (contrast b,boundary) interior = none := by
    cases selected : Symbolic.region (contrast b,boundary) interior with
    | none => rfl
    | some piece =>
      obtain ⟨e,used,name⟩ := Symbolic.entry_installed selected (v := 10) (by decide +kernel)
      have blocked := (Symbolic.entry_exact selected used).2
      change packet ([(e.1,true)] :: localRows (contrast b) interior) boundary = some e.2 at blocked
      rw [name,local_shape] at blocked
      have no : packet ([(10,true)] :: freeActivation) boundary = none := ternary_packet_declines
      have impossible : some e.2 = (none : Option (CNF Nat)) := blocked.symm.trans no
      cases impossible
  have reports : collectAll ((regions (contrast b,boundary)).map (Symbolic.region (contrast b,boundary))) = none := by
    rw [regions_shape]
    change collectAll [Symbolic.region (contrast b,boundary) interior] = none
    rw [absent]
    rfl
  unfold Symbolic.compile
  rw [reports]
  split <;> rfl

private theorem forbidden : ¬ ∃ a : Nat → Bool,(contrast false).eval a = true ∧ a 10 = true := by
  rintro ⟨a,sat,on⟩
  have u0 := (CNF.eval_eq_true_iff ..).mp sat [(0,false)] (by decide +kernel)
  have u1 := (CNF.eval_eq_true_iff ..).mp sat [(1,false)] (by decide +kernel)
  have u2 := (CNF.eval_eq_true_iff ..).mp sat [(2,false)] (by decide +kernel)
  have no0 : a 0 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using u0
  have no1 : a 1 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using u1
  have no2 : a 2 = false := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using u2
  have one := (CNF.eval_eq_true_iff ..).mp sat [(0,true),(1,true),(8,true)] (by decide +kernel)
  have two := (CNF.eval_eq_true_iff ..).mp sat [(8,false),(2,true),(10,false)] (by decide +kernel)
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,no0,no1,no2,on] at one two
  have must : a 8 = true := by simpa using one
  simp [must] at two

theorem opposite_answers :
    reach (assembled (contrast false,boundary) [record]) 10 = false ∧
    reach (assembled (contrast true,boundary) [record]) 10 = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    exact fun h => forbidden ((compile_exact (compile_uses_two false) 10).mp h)
  · exact (compile_exact (compile_uses_two true) 10).mpr ⟨mask [0,10],by decide +kernel,rfl⟩

#print axioms discovered_cut
#print axioms compile_uses_two
#print axioms no_prior_query
#print axioms opposite_answers

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay.Controls
