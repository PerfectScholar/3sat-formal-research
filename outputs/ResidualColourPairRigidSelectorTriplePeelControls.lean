import ResidualColourPairRigidSelectorTriplePeel
import ResidualColourPairRigidSelectorPairPeelControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel.Controls

open Cslib.Logic.PL Cslib.Complexity
open TernaryMixedRelation (Point Representable BinaryHole ConstantParity points pointOf liftPoint)
open PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Worker
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
  (expose)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile
  (observe admitted summarize summarize_domain complete_of_local_bound admitted_exact pinned pinned_exact)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel
  (sides around pick candidates candidates_mem picks_accepted_side)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel
  (names)
end Worker

def boundary : Nat × Nat × Nat := (0,1,2)

private def equation (local_ : Nat) : AffineEquation Nat := ⟨[local_,0,1,2],false⟩

private def rows (local_ : Nat) (changed : Bool) : CNF Nat :=
  [[(local_,false),(0,false)],[(local_,changed),(1,false)]]

def slice (changed : Bool) : Mixed := ([equation 3],rows 3 changed)

def joined (changed : Bool) : Mixed := ([equation 3,equation 4],rows 3 changed ++ rows 4 false)

def relation (changed : Bool) (b : Point) : Bool :=
  (!(TernaryMixedRelation.parity b) || !b.1) && ((TernaryMixedRelation.parity b == changed) || !b.2.1)

private theorem slice_model (changed : Bool) (a : Nat → Bool) :
    CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile.Model (slice changed) a ↔
      a 3 = TernaryMixedRelation.parity (pointOf boundary a) ∧ relation changed (pointOf boundary a) = true := by
  simp only [CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile.Model,
    slice,equation,rows,AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,Bool.and_true,pointOf,boundary,
    relation,TernaryMixedRelation.parity,Bool.add_eq_xor]
  generalize a 0 = x, a 1 = y, a 2 = z, a 3 = w
  cases changed <;> cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem local_strategy (change : Bool) (b : Point) :
    Satisfiable (Worker.pinned (slice change) boundary b) ↔ relation change b = true := by
  rw [Worker.pinned_exact]
  constructor
  · rintro ⟨a,holds,values⟩
    rw [← values]
    exact ((slice_model change a).mp holds).2
  · intro allow
    let a : Nat → Bool := fun v => if v = 3 then TernaryMixedRelation.parity b else liftPoint boundary b v
    have values : pointOf boundary a = b := by rcases b with ⟨x,y,z⟩; rfl
    refine ⟨a,(slice_model change a).mpr ⟨?_,?_⟩,values⟩
    · rw [values]
      rfl
    · simpa only [values] using allow

theorem exact_table (change : Bool) (b : Point) :
    (Worker.admitted (Worker.observe 1 (slice change) boundary)).contains b = relation change b := by
  have exactLocal := Worker.admitted_exact (k := 1) (s := slice change) (p := boundary)
    (Worker.complete_of_local_bound (by simp [slice]) (by intro r used; simp [slice,rows] at used; aesop)) b
  exact Bool.eq_iff_iff.mpr (exactLocal.trans (local_strategy change b))

theorem forbidden_hole : BinaryHole (relation false) := by
  refine ⟨(false,true,false),by decide,?_⟩
  decide +kernel

theorem mixed_parity : ¬ ConstantParity (relation false) := by
  intro fixed
  obtain ⟨b,all⟩ := fixed
  have zero := all (false,false,false) (by decide)
  have one := all (false,false,true) (by decide)
  change false = b at zero
  change true = b at one
  cases b <;> contradiction

theorem refuses_one_row : ¬ Representable (relation false) := by
  rw [TernaryMixedRelation.classification]
  exact fun route => route.elim (fun no => no forbidden_hole) mixed_parity

theorem flipped_binary : ¬ BinaryHole (relation true) := by
  rintro ⟨b,missing,adjacent⟩
  rcases b with ⟨x,y,z⟩
  have check (a b c : Bool) : relation true (a,b,c) = false →
      (∀ i,relation true (TernaryMixedRelation.toggle (a,b,c) i) = true) → False := by
    revert a b c
    decide +kernel
  exact check x y z missing adjacent

theorem one_sign_separates :
    Worker.summarize 1 (slice false) boundary = none ∧
      (Worker.summarize 1 (slice true) boundary).isSome = true := by
  have verdict (b : Bool) : (Worker.summarize 1 (slice b) boundary).isSome = true ↔
      Representable (relation b) := by
    have data := Worker.summarize_domain (k := 1) (s := slice b) (p := boundary)
      (Worker.complete_of_local_bound (by simp [slice]) (by intro r used; simp [slice,rows] at used; aesop))
    rw [show (Worker.admitted (Worker.observe 1 (slice b) boundary)).contains = relation b from
      funext (exact_table b)] at data
    exact data
  refine ⟨?_,(verdict true).mpr ((TernaryMixedRelation.classification _).mpr (.inl flipped_binary))⟩
  by_contra pass
  exact refuses_one_row ((verdict false).mp (Option.isSome_iff_ne_none.mpr pass))

theorem matched_supports :
    (slice false).1 = (slice true).1 ∧ (slice false).2.map (List.map Prod.fst) =
      (slice true).2.map (List.map Prod.fst) := ⟨rfl,rfl⟩

private def chainEquation (i : Nat) : AffineEquation Nat :=
  ⟨[3*i,3*i+1,3*i+2],true⟩

private def chainRows (i : Nat) : CNF Nat :=
  [[(3*i,true),(3*i+1,true)],[(3*i,false),(3*i+2,true)],[(3*i+1,false),(3*i+2,false)]]

private def chainLinks (offset : Nat) (sign : Bool) : CNF Nat :=
  (List.range 2).map fun i => [(3*i+offset,sign),(3*(i+1)+offset,sign)]

private def priorThreeContacts : Mixed :=
  ((List.range 3).map chainEquation,
    (chainLinks 0 false ++ chainLinks 2 false) ++ (List.range 3).flatMap chainRows ++ chainLinks 1 true)

private def leftModel (b : Point) (v : Nat) : Bool :=
  if v = 1 then true else if v = 3 then b.1 else if v = 4 then b.2.1 else if v = 5 then b.2.2 else false

private theorem exposed_left_slice :
    Worker.localState (Worker.expose priorThreeContacts) [0,2,1] =
      ([chainEquation 0], [[(0,false),(3,false)],[(2,false),(5,false)]] ++
        chainRows 0 ++ [[(1,true),(4,true)]]) := by rfl

private theorem left_extends (b : Point) :
    Satisfiable (Worker.pinned (Worker.localState (Worker.expose priorThreeContacts) [0,2,1]) (3,4,5) b) := by
  apply (Worker.pinned_exact ..).mpr
  refine ⟨leftModel b,?_,?_⟩
  · rw [exposed_left_slice]
    simp [CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile.Model,chainEquation,chainRows,leftModel,
      AffineSystem.Holds,AffineEquation.Holds,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.add_eq_xor]
  · rcases b with ⟨x,y,z⟩
    rfl

theorem center_summary :
    (Worker.summarize 2 (Worker.localState (Worker.expose priorThreeContacts) [0,2,1]) (3,4,5)).isSome = true := by
  let s := Worker.localState (Worker.expose priorThreeContacts) [0,2,1]
  have known := Worker.complete_of_local_bound (k := 2) (s := s) (p := (3,4,5))
    (by simp [s,exposed_left_slice])
    (by intro r hr; simp [s,exposed_left_slice,chainRows] at hr; rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  apply (Worker.summarize_domain known).mpr
  apply (TernaryMixedRelation.classification _).mpr
  refine .inl ?_
  rintro ⟨b,bad,_⟩
  exact Bool.false_ne_true (bad.symm.trans ((Worker.admitted_exact known b).mpr (left_extends b)))

theorem center_finds_peel
    (layout : Worker.sides (Worker.expose priorThreeContacts) (3,4,5) = [[6,8,7],[0,2,1]]) :
    (Worker.pick 2 (Worker.expose priorThreeContacts)).isSome = true := by
  have valid : (3,4,5) ∈ Worker.candidates (Worker.names (Worker.expose priorThreeContacts)) := by
    apply Worker.candidates_mem.mpr
    decide +kernel
  obtain ⟨summary,found⟩ := Option.isSome_iff_exists.mp center_summary
  exact Worker.picks_accepted_side valid (by simp [layout]) (by simp [layout]) found

theorem compact_finds_peel (layout : Worker.sides (joined true) boundary = [[4],[3]]) :
    (Worker.pick 1 (joined true)).isSome = true := by
  have valid : boundary ∈ Worker.candidates (Worker.names (joined true)) := by
    apply Worker.candidates_mem.mpr
    decide +kernel
  obtain ⟨summary,found⟩ := Option.isSome_iff_exists.mp one_sign_separates.2
  have atSlice : Worker.localState (joined true) [3] = slice true := by rfl
  exact Worker.picks_accepted_side (ns := [3]) (summary := summary) valid (by simp [layout]) (by simp [layout])
    (by simpa only [atSlice] using found)

/-- info: ([[4], [3]], [[4], [3]], [[6, 8, 7], [0, 2, 1]]) -/
#guard_msgs in
#eval (Worker.sides (joined true) boundary, Worker.sides (joined false) boundary,
  Worker.sides (Worker.expose priorThreeContacts) (3,4,5))

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves PairPeel.Controls.cyclic_entry_regression.1,
    attempt_preserves PairPeel.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel.Controls

