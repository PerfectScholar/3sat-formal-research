import ResidualWidthFreePivotNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith

/-! One accepted projection can replicate costly binary names across distinct clauses. -/
namespace CanonicalResidual.WidthFreePivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open BoundedPivot (phase summary localRows outsideRows output)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private def fanTail (k : Nat) : CNF Nat :=
  (List.range k).map fun i => [(0,false),(i+1,true)]

def fan (k v : Nat) : CNF Nat := [(0,true),(v,true)] :: fanTail k

private theorem fan_rows (k v : Nat) : localRows (fan k v,0) = fan k v := by
  change (fan k v).filter (PairProjection.touches (0,0)) = _
  apply List.filter_eq_self.mpr
  simp [fan,fanTail,PairProjection.touches]

private theorem fan_outside (k v : Nat) : outsideRows (fan k v,0) = [] := by
  change (fan k v).filter (fun r => !PairProjection.touches (0,0) r) = []
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  have found : r ∈ localRows (fan k v,0) := by rw [fan_rows]; exact hr
  have touches : PairProjection.touches (0,0) r = true := (List.mem_filter.mp found).2
  simp [touches]

private theorem fan_phases (k v : Nat) (nonzero : v ≠ 0) :
    phase (fan k v,0) false = [[(v,true)]] ∧
      phase (fan k v,0) true = (List.range k).map (fun i => [(i+1,true)]) := by
  constructor <;>
    rw [phase,fan_rows] <;>
    simp [fan,fanTail,CNF.restrict,List.filter_map,List.map_map,Function.comp_def,nonzero]

private theorem fan_output (k v : Nat) (above : k < v) :
    output (fan k v,0) = (List.range k).map (fun i => [(v,true),(i+1,true)]) := by
  have side := fan_phases k v (by omega)
  rw [output,fan_outside,List.nil_append,summary,side.1,side.2]
  simp only [PairProjection.disjoin,CrossingProjection.resolve,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_map,Function.comp_def,List.singleton_append]
  apply List.map_congr_left
  intro i hi
  have ne : (v,true) ≠ (i+1,true) := by
    intro eq
    have hv := congrArg Prod.fst eq
    have bound := List.mem_range.mp hi
    omega
  exact List.dedup_eq_self.mpr (by simp [ne])

private theorem fan_picked (k v : Nat) (above : k < v) : pick (fan k v) = some 0 := by
  have side := fan_phases k v (by omega)
  have test : eligible (fan k v,0) = true := by
    rw [eligible,side.1,side.2,fan_rows]
    simp [fan,fanTail]
  change ((0 :: _) : List Nat).find? (fun u => eligible (fan k v,u)) = some 0
  simp [test]

private def unitFrame (v : Nat) : Nat := (encCNF [[(v,true)]]).length

private def otherFrames (k : Nat) : Nat := (encCNF (fanTail k)).length + 2 * (encRow [(0,true)]).length

private theorem cnf_cons_encoding (r : Clause Nat) (f : CNF Nat) :
    (encCNF (r :: f)).length = 2 * (encRow r).length + 1 + (encCNF f).length := by
  change (encList encRow (r :: f)).length = _
  rw [length_encList encRow (r :: f),List.map_cons,List.sum_cons,← length_encList encRow f]
  rfl

private theorem row_cons_encoding (l : Literal Nat) (r : Clause Nat) :
    (encRow (l :: r)).length = 2 * (encLit l).length + 1 + (encRow r).length := by
  change (encList encLit (l :: r)).length = _
  rw [length_encList encLit (l :: r),List.map_cons,List.sum_cons,← length_encList encLit r]

private theorem input_encoding (k v : Nat) : (encCNF (fan k v)).length = unitFrame v + otherFrames k := by
  unfold fan unitFrame otherFrames
  rw [cnf_cons_encoding _ (fanTail k),cnf_cons_encoding _ [],row_cons_encoding (0,true) [(v,true)],
    row_cons_encoding (0,true) []]
  rw [show (encCNF ([] : CNF Nat)).length = 0 from rfl,show (encRow ([] : Clause Nat)).length = 0 from rfl]
  omega

private theorem output_encoding (k v : Nat) (above : k < v) :
    k * unitFrame v ≤ (encCNF (reduce (fan k v))).length := by
  rw [reduce,fan_picked k v above,Option.elim_some,fan_output k v above]
  have scaled (xs : List Nat) : xs.length * unitFrame v ≤
      (encCNF (xs.map fun i => [(v,true),(i+1,true)])).length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      have head : (encRow [(v,true)]).length ≤ (encRow [(v,true),(i+1,true)]).length := by
        rw [row_cons_encoding (v,true) [],row_cons_encoding (v,true) [(i+1,true)]]
        rw [show (encRow ([] : Clause Nat)).length = 0 from rfl]
        omega
      have frame : unitFrame v ≤ 2 * (encRow [(v,true),(i+1,true)]).length + 1 := by
        unfold unitFrame
        rw [cnf_cons_encoding _ [],show (encCNF ([] : CNF Nat)).length = 0 from rfl]
        omega
      rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,cnf_cons_encoding]
      omega
  simpa only [List.length_range] using scaled (List.range k)

private theorem large_frame (k : Nat) : ∃ v, k < v ∧ otherFrames k ≤ unitFrame v := by
  let t := otherFrames k + k + 1
  let v := 2^t
  have t_lt_v : t < v := Nat.lt_two_pow_self
  refine ⟨v,by dsimp [t] at t_lt_v; omega,?_⟩
  have names : (encNat v).length = t+1 := by rw [length_encNat_eq_size]; exact Nat.size_pow
  have literal : (encNat v).length ≤ (encLit (v,true)).length := by
    change (encNat v).length ≤ (encPair encNat encBool (v,true)).length
    rw [length_encPair]
    change (encNat v).length ≤ 2 * (encNat v).length + 1 + (encBool true).length
    omega
  have row : (encLit (v,true)).length ≤ (encRow [(v,true)]).length :=
    length_le_encList_of_mem encLit List.mem_cons_self
  have formula : (encRow [(v,true)]).length ≤ unitFrame v :=
    length_le_encList_of_mem encRow List.mem_cons_self
  have needed : otherFrames k ≤ (encNat v).length := by rw [names]; dsimp [t]; omega
  exact needed.trans (literal.trans (row.trans formula))

theorem fan_near_storage_bound (k : Nat) : ∃ v, k < v ∧ pick (fan k v) = some 0 ∧
    (fan k v).length = k+1 ∧ (reduce (fan k v)).length = k ∧ (reduce (fan k v)).Nodup ∧
    k * (encCNF (fan k v)).length ≤ 2 * (encCNF (reduce (fan k v))).length := by
  obtain ⟨v,above,large⟩ := large_frame k
  refine ⟨v,above,fan_picked k v above,by simp [fan,fanTail],?_,?_,?_⟩
  · rw [reduce,fan_picked k v above,Option.elim_some,fan_output k v above]
    simp
  · rw [reduce,fan_picked k v above,Option.elim_some,fan_output k v above]
    apply List.nodup_range.map
    intro i j same
    simpa using same
  · rw [input_encoding]
    have cost := output_encoding k v above
    calc
      _ ≤ k * (unitFrame v + unitFrame v) := Nat.mul_le_mul_left _ (Nat.add_le_add_left large _)
      _ = 2 * (k * unitFrame v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 cost

end CanonicalResidual.WidthFreePivot

#print axioms CanonicalResidual.WidthFreePivot.fan_near_storage_bound
