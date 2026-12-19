import ResidualUnitBankAnchorHorn

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Controls

open Cslib.Logic.PL
open PhaseJoin.Cofactor.HornBlock
open SemanticSupport
open Barrier (build UnitShape Representable)

set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

theorem fastHull_build_empty {f : CNF Nat} (shape : UnitShape (build f)) :
    fastHull (build f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  have taut : SignedPropagationSubstitution.tautology r = true := by
    apply (SilentPivot.tautology_iff_eval r).mpr
    intro a
    have model : (fastHull (build f)).eval a = true := by
      rw [fastHull_eval shape,← compact_eval,Barrier.fixed_compact_hull,CNF.eval_nil]
    exact (CNF.eval_eq_true_iff ..).mp model r used
  have h : good (build f) r = true := (List.mem_filter.mp used).2
  simp [good,taut] at h

private def shiftRow (r : Clause Nat) : Clause Nat :=
  r.map fun l => (Barrier.shift l.1,l.2)

private theorem avoid_denial (r : Clause Nat) : Barrier.avoidBank (Barrier.denial r) = shiftRow r := by
  induction r with
  | nil => rfl
  | cons l rest ih =>
    unfold Barrier.avoidBank Barrier.denial at ih ⊢
    simp only [List.map_cons,List.flatten_cons,List.singleton_append,shiftRow] at ih ⊢
    rw [ih]
    simp [Barrier.flipped,Std.Sat.Literal.negate]

theorem obstruction_on_build {f : CNF Nat} (shape : UnitShape (build f)) :
    fastObstruction (build f) =
      [[(0,false)],[(1,false)],[(2,false)]] ++ f.map shiftRow := by
  rw [fastObstruction,fastHull_build_empty shape]
  change ((Barrier.gates ++ f.map Barrier.denial).map Barrier.avoidBank) = _
  rw [List.map_append,List.map_map]
  have head : Barrier.gates.map Barrier.avoidBank = [[(0,false)],[(1,false)],[(2,false)]] := rfl
  rw [head]
  congr 1
  exact List.map_congr_left (fun r _ => avoid_denial r)

private def source (n : Nat) : CNF Nat := (List.range n).map fun v => [(v,true)]

private theorem source_shape (n : Nat) : UnitShape (build (source n)) := by
  intro g used
  refine ⟨?_,Barrier.all_unit _ g used,?_⟩
  · rcases List.mem_append.mp used with gate | rest
    · simp only [Barrier.gates,List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;> decide
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      exact Nat.succ_le_succ (Nat.zero_le 2)
  · rcases List.mem_append.mp used with gate | rest
    · simp only [Barrier.gates,List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;> exact ⟨fun _ => true,by decide⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨fun _ => false,by simp [Barrier.denial,Barrier.flipped,CNF.eval_cons,
        CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]⟩

private theorem units_are_renamable {f : CNF Nat} (small : ∀ r ∈ f,r.length = 1) :
    Orientation.Renamable f := by
  refine ⟨fun _ => false,?_⟩
  intro r used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  have len := small c hc
  unfold Clause.IsHorn PolarityChange.row
  exact (List.length_filter_le _ _).trans (by simpa using len.le)

theorem arbitrarily_many_decided (n : Nat) :
    (build (source n)).length = n+3 ∧ solve (build (source n)) = some false := by
  have shape := source_shape n
  have renamed : Orientation.Renamable (fastObstruction (build (source n))) := by
    apply units_are_renamable
    rw [obstruction_on_build shape]
    intro r used
    rcases List.mem_append.mp used with gate | rest
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at gate
      rcases gate with rfl | rfl | rfl <;> rfl
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp rest
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
      rfl
  have decided := (solve_coverage _).mpr ⟨shape,Or.inl renamed⟩
  refine ⟨by simp [Barrier.built_count,source],?_⟩
  cases output : solve (build (source n)) with
  | none => simp [output] at decided
  | some b =>
    cases b
    · rfl
    · have exact_ := (solve_exact output).2.mp rfl
      have rev := (Barrier.reverse_iff_representable (Barrier.shape_binary _)).mpr exact_
      have no := (Barrier.reverse_iff_unsat _).mp rev
      exact (no ⟨fun _ => true,by
        simp [source,CNF.eval_eq_true_iff,Clause.eval_cons,Clause.eval_nil,Literal.eval]⟩).elim

private def coupled : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],
   [(0,false),(1,false),(2,true)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,true)]]

private def raw : CNF Nat :=
  [[(0,false)],[(1,false)],[(2,false)],[(3,false),(4,true)],[(3,true),(4,false)],
   [(3,false),(4,false),(5,true)],[(3,false),(4,true),(5,true)],
   [(3,true),(4,false),(5,true)],[(3,true),(4,true),(5,true)]]

private theorem coupled_shape : UnitShape (build coupled) := (fits_iff _).mp (by decide +kernel)

theorem raw_replay : fastObstruction (build coupled) = raw := by
  rw [obstruction_on_build coupled_shape]
  rfl

theorem quotient_changes_orientation :
    Orientation.decideHorn raw = none ∧
      Orientation.decideHorn (BinaryQuotient.prepare raw) = some true := by
  decide +kernel

theorem coupled_answer : solve (build coupled) = some false := by
  have ready := (fits_iff _).mpr coupled_shape
  simp [solve,ready,raw_replay,hornEither,quotient_changes_orientation.1,quotient_changes_orientation.2]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Controls
