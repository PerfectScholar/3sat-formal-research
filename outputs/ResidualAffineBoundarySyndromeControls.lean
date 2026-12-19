import ResidualAffineBoundarySyndromeNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options (words words_count)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem sums_slots (rs : Equations) (tables : List Pool) :
    (sums (words rs.length) (zero rs) tables).length ≤ 2 ^ rs.length := by
  rw [← words_count rs.length]
  cases tables with
  | nil => simpa [sums,words_count] using (Nat.one_le_pow rs.length 2 (by decide))
  | cons r rest => exact List.length_filter_le ..

theorem reports_count (rs : Equations) (ps : List State) :
    ((ps.map fun p => (cell rs p (words rs.length)).length).sum) = ps.length * 2 ^ rs.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [cell,words_count,Nat.add_mul,Nat.add_comm]

def fixture (b : Bool) : State :=
  ([⟨[0,2],false⟩,⟨[1,3],b⟩], [[(0,true),(1,true)],[(2,false)],[(3,false)],[(4,false),(5,true)]])

def seed (b : Bool) : Assignment := fun v => v == 1 && b

theorem example_board_live (b : Bool) : XORSAT.Satisfiable (fixture b).1 := by
  refine ⟨seed b,?_⟩
  cases b <;> simp [fixture,seed,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]

theorem same_exterior : (fixture false).2 = (fixture true).2 := rfl

theorem example_exact (b : Bool) : Satisfiable (fixture b) ↔ b = true := by
  constructor
  · rintro ⟨a,frame,body⟩
    have bindings : (a 0 ^^ a 2) = false ∧ (a 1 ^^ a 3) = b := by
      simpa [fixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false] using frame
    have clauses : (a 0 = true ∨ a 1 = true) ∧ a 2 = false ∧ a 3 = false := by
      simp [fixture,CNF.eval_cons,Clause.eval_cons] at body
      tauto
    have first : a 0 = false := by simpa [clauses.2.1] using bindings.1
    have second := clauses.1.resolve_left (by simp [first])
    simpa [second,clauses.2.2] using bindings.2.symm
  · rintro rfl
    use seed true
    exact ⟨by simp [fixture,seed,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false],rfl⟩

theorem discovered_pair (b : Bool) : (makePlan (trim (fixture b))).1.length = 2 ∧
    (makePlan (trim (fixture b))).2.length = 4 ∧
    ∀ f ∈ (makePlan (trim (fixture b))).2, f.2.length ≤ 1 := by
  cases b <;> decide +kernel

theorem actual_verdict (b : Bool) : direct 2 (fixture b) = some b := by
  let p := makePlan (trim (fixture b))
  have shape := discovered_pair b
  have small : p.1.length ≤ 2 := shape.1.le
  have ready := inspect_single 2 p small shape.2.2
  change (direct 2 (fixture b)).isSome = true at ready
  cases h : direct 2 (fixture b) with
  | none => simp [h] at ready
  | some answer =>
    have same : answer = b := Bool.eq_iff_iff.mpr ((direct_exact h).trans (example_exact b))
    rw [same]

def unknownReport : Report := [([false],none),([true],some false)]

def zeroReport : Report := [([false],some true),([true],some false)]

theorem unresolved_does_not_keep_impossible_total :
    run (([⟨[],true⟩],words 1),[zeroReport,unknownReport]) = some false := by
  decide +kernel

theorem unresolved_can_keep_possible_total :
    run (([⟨[],false⟩],words 1),[zeroReport,unknownReport]) = none := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Controls
