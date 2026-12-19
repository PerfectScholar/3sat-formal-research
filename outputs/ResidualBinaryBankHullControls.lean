import ResidualBinaryBankHullNative

namespace CanonicalResidual.BinaryBankHull.Controls

open Cslib.Logic.PL
open BoundaryStates (MajorityClosed majority)
open PairProjection (localProjection phase)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

/-- The sign controls whether the fourth phase is contradictory or requires name 4. -/
def source (sign : Bool) : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,true)],
   [(0,false),(1,true),(3,true)],[(0,false),(1,false),(4,true)],[(0,false),(1,false),(4,sign)]]

def query (sign : Bool) : PairProjection.Input := (source sign,(0,1))
private def guard : Clause Nat := [(2,true),(3,true)]
private def strengthened : PairProjection.Input := (source true ++ [guard],(0,1))

theorem same_names : (source false).distinctVars = (source true).distinctVars := by
  decide +kernel

theorem width (sign : Bool) : ∀ r ∈ source sign,r.length ≤ 3 := by
  have well : (source sign).IsExactThreeDistinct :=
    (Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp (by cases sign <;> decide +kernel)
  intro r used
  obtain ⟨_,_,_,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (well r used)
  exact le_rfl

theorem projection_eval (sign : Bool) (a : Nat → Bool) :
    (localProjection (query sign)).eval a = true ↔
      a 2 = true ∨ a 3 = true ∨ (sign = true ∧ a 4 = true) := by
  have ff : phase (query sign) false false = [[(2,true)]] := by cases sign <;> decide +kernel
  have ft : phase (query sign) false true = [[(2,true)]] := by cases sign <;> decide +kernel
  have tf : phase (query sign) true false = [[(3,true)]] := by cases sign <;> decide +kernel
  have tt : phase (query sign) true true = [[(4,true)],[(4,sign)]] := by cases sign <;> decide +kernel
  simp only [localProjection,PairProjection.disjoin_eval,ff,ft,tf,tt,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,Bool.and_true,Bool.and_eq_true,
    beq_iff_eq]
  cases sign <;> cases h : a 4 <;> simp

theorem accepts_binary_projection : exactCheck (JointPivot.pool (query false)) = true := by
  apply (exactCheck_iff_majority (by rfl) (fun _ used => localBank_width (width false) used)).mpr
  have eq (a : Nat → Bool) : Models (JointPivot.pool (query false)) a ↔ CNF.eval a [guard] = true := by
    rw [Models,JointPivot.pool_eval,projection_eval]
    simp [guard,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]
  intro a b c ha hb hc
  exact (eq _).mpr (BinaryCoreSummary.widthTwo_majority [guard] (by decide +kernel) a b c
    ((eq a).mp ha) ((eq b).mp hb) ((eq c).mp hc))

theorem majority_counterexample : ¬ MajorityClosed (Models (JointPivot.pool (query true))) := by
  intro closed
  have eq (a : Nat → Bool) : Models (JointPivot.pool (query true)) a ↔
      a 2 = true ∨ a 3 = true ∨ a 4 = true := by
    rw [Models,JointPivot.pool_eval,projection_eval]
    simp
  have left := (eq (fun v => v == 2)).mpr (Or.inl (by rfl))
  have middle := (eq (fun v => v == 3)).mpr (Or.inr (Or.inl (by rfl)))
  have right := (eq (fun v => v == 4)).mpr (Or.inr (Or.inr (by rfl)))
  have impossible := (eq _).mp (closed _ _ _ left middle right)
  simp [majority] at impossible

theorem rejects_even_with_auxiliaries :
    ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
      GuardedCoreProjection.Projects g (names (JointPivot.pool (query true))) a ↔
        Models (JointPivot.pool (query true)) a := by
  intro encoding
  have exact_ := (exactCheck_iff_aux (by rfl) (fun _ used => localBank_width (width true) used)).mpr encoding
  exact majority_counterexample ((exactCheck_iff_majority (by rfl) (fun _ used =>
    localBank_width (width true) used)).mp exact_)

theorem strengthened_model (a : Nat → Bool) : Models (framed strengthened) a ↔ CNF.eval a [guard] = true := by
  rw [framed_exact,PairProjection.project,CNF.eval_append,Bool.and_eq_true]
  have outside : PairProjection.outsideRows strengthened = [guard] := by decide +kernel
  have same : localProjection strengthened = localProjection (query true) := by
    simp only [strengthened,query,localProjection,PairRowSummary.phase_append_clear (by decide +kernel : PairProjection.touches (0,1) guard = false)]
  rw [outside,same,projection_eval]
  have guards : CNF.eval a [guard] = true ↔ a 2 = true ∨ a 3 = true := by
    simp [guard,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]
  rw [guards]
  tauto

theorem framed_recovers :
    (BinaryBankHull.tryFramed strengthened).isSome = true := by
  have outer : PairProjection.outsideRows strengthened = [guard] := by decide +kernel
  have wide : ∀ r ∈ strengthened.1,r.length ≤ 3 := by
    intro r used
    rcases List.mem_append.mp used with old | extra
    · exact width true r old
    · have eq : r = guard := by simpa using extra
      subst r
      decide
  have fit : ∀ r ∈ PairProjection.outsideRows strengthened,r.length ≤ 2 := by
    rw [outer]
    decide +kernel
  have closed : MajorityClosed (Models (framed strengthened)) := by
    intro a b c ha hb hc
    exact (strengthened_model _).mpr (BinaryCoreSummary.widthTwo_majority [guard] (by decide +kernel)
      a b c ((strengthened_model a).mp ha) ((strengthened_model b).mp hb) ((strengthened_model c).mp hc))
  have accepted := (exactCheck_iff_majority (by simp [framed,JointPivot.pool])
    (fun _ used => framed_width wide fit used)).mpr closed
  simp [BinaryBankHull.tryFramed,outer,guard,summary,accepted]

end CanonicalResidual.BinaryBankHull.Controls
