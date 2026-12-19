import ResidualBinaryFrameRollingSolver
import ResidualAffineFrameFeedbackExamples

namespace CanonicalResidual.BinaryFrameMonomials.Rolling

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

theorem revise_zero (c : Context) (e : Eqn) : revise c [] e = [] := rfl

theorem advance_zero (q : Parameters) (e : Eqn) : advance q (some []) e = some [] := by
  simp [advance,revise_zero]

theorem zero_stays (q : Parameters) (es : XORSAT.System) :
    es.foldl (advance q) (some []) = some [] := by
  induction es with
  | nil => rfl
  | cons e tail ih => rw [List.foldl_cons,advance_zero,ih]

theorem linear_length (base : List Nat) (e : Eqn) : (linear base e).length ≤ e.vars.length+1 := by
  unfold linear
  split <;> simp

theorem product_length (p q : Polynomial) : (multiply p q).length = p.length * q.length := by
  induction p with
  | nil => simp [multiply]
  | cons m rest => simp [multiply,List.length_flatMap,Nat.succ_mul,Nat.add_comm]

theorem revise_length (c : Context) (p : Polynomial) (e : Eqn) :
    (revise c p e).length ≤ p.length * (e.vars.length+1) := by
  by_cases empty : p.isEmpty = true
  · simp [revise,empty]
  · rw [revise,ite_eq_right empty]
    have normal (ps : Polynomial) : (normalize ps).length ≤ ps.length :=
      (List.length_filter_le _ _).trans (List.dedup_sublist _).length_le
    have keyCount : (keys c (multiply p (linear c.1.2 e))).length ≤
        (multiply p (linear c.1.2 e)).length := List.length_filterMap_le _ _
    exact ((normal _).trans keyCount).trans
      (by rw [product_length]; exact Nat.mul_le_mul_left _ (linear_length _ _))

theorem early_pair_refutes (limit : Nat) (f : CNF Nat) (e d : Eqn) (tail : XORSAT.System)
    (width : ∀ r ∈ f, r.length ≤ 2) (bound : e.vars.length ≤ limit)
    (no : ¬ Satisfiable ([e,d],f)) :
    solve limit (e :: d :: tail,f) = some false := by
  let es : XORSAT.System := e :: d :: tail
  let s : AffineAbsorption.State := (es,f)
  let base := center f
  let c := ctx f base (names s)
  have narrow : f.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  change solve limit s = some false
  unfold solve
  change (if f.all AffineBinaryAbsorption.binary then solveWith limit s base else none) = _
  rw [ite_eq_left narrow]
  by_cases centered : f.eval base.contains = true
  · have first : (revise c [[]] e).length ≤ limit+1 := by
      have count := revise_length c [[]] e
      change (revise c [[]] e).length ≤ 1 * (e.vars.length+1) at count
      simpa only [one_mul] using count.trans (by simpa only [one_mul] using Nat.add_le_add_right bound 1)
    have zero : ideal c [e,d] = [] := by
      by_contra nonempty
      obtain ⟨a,valid,active⟩ := ideal_witness centered [e,d] nonempty
      have scope : ∀ r ∈ [e,d], r.vars ⊆ names s :=
        fun r hr => equation_covered s (List.mem_append_left tail hr)
      have both := (ideal_exact width centered (frame_covered s) scope valid).mp active
      exact no ⟨flip base a,both,valid⟩
    have finish : run (c,limit) [e,d] = some [] := by
      have second : revise c (revise c [[]] e) d = [] := zero
      unfold run
      simp only [List.foldl_cons,List.foldl_nil,advance,Option.bind_some,ite_eq_left first,second]
      simp
    have all : run (c,limit) es = some [] := by
      change run (c,limit) ([e,d] ++ tail) = some []
      rw [run,List.foldl_append]
      change tail.foldl (advance (c,limit)) (run (c,limit) [e,d]) = some []
      rw [finish,zero_stays]
    change (if f.eval base.contains then (run (c,limit) es).map (fun p => !p.isEmpty) else some false) = _
    rw [ite_eq_left centered,all]
    rfl
  · change (if f.eval base.contains then (run (c,limit) es).map (fun p => !p.isEmpty) else some false) = _
    rw [ite_eq_right centered]

namespace Examples

open AffineAbsorption (State)

def group (i : Nat) : Eqn := ⟨[3*i,3*i+1,3*i+2],true⟩

def cross : CNF Nat :=
  ([0,1,2] : List Nat).flatMap fun x => ([3,4,5] : List Nat).map fun y => [(x,false),(y,false)]

def pad (k : Nat) : CNF Nat := (List.range (3*k)).map fun v => [(v,false),(v,true)]

def board (k : Nat) : XORSAT.System := (List.range k).map group

def family (k : Nat) : State := (board (k+2),cross ++ pad (k+2))

theorem family_width (k : Nat) : ∀ r ∈ (family k).2, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with x | y
  · obtain ⟨u,_,h⟩ := List.mem_flatMap.mp x
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp y
    rfl

private theorem first_two_refute (k : Nat) : ¬ Satisfiable ([group 0,group 1],(family k).2) := by
  rintro ⟨a,affine,f⟩
  have hit : cross.eval a = true := (Bool.and_eq_true_iff.mp (by simpa [family,CNF.eval_append] using f)).1
  exact AffineFrameFeedback.Examples.cross_exclusions_refute ⟨a,affine,hit⟩

theorem family_rejects (k : Nat) : solve 3 (family k) = some false := by
  have parts : board (k+2) = group 0 :: group 1 :: ((List.range k).map fun j => group (2+j)) := by
    rw [show k+2 = 2+k by omega]
    simp [board,List.range_add,List.map_append,List.map_map]
    rfl
  have hit := early_pair_refutes 3 (family k).2 (group 0) (group 1)
    ((List.range k).map fun j => group (2+j)) (family_width k) (by decide) (first_two_refute k)
  change solve 3 (board (k+2),(family k).2) = some false
  simpa only [← parts] using hit

private def pairBoard : State := ([group 0,group 1],cross)

private def control : State := ([group 0,group 1],cross.take 8)

set_option maxHeartbeats 1600000 in
theorem matched_answers : solve 3 pairBoard = some false ∧ solve 15 control = some true := by
  decide +kernel

theorem small_frontier_can_refuse :
    solve 3 ([group 0,group 1],([] : CNF Nat)) = none := by decide +kernel

private def withGates (f : CNF Nat) : CNF Nat :=
  AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (3,4,5,true) ++ f

set_option maxHeartbeats 2000000 in
theorem raw_entry_matched :
    solve (withGates cross).length (AffineAbsorption.reduce (withGates cross,[])) = some false ∧
      solve (withGates (cross.take 8)).length
        (AffineAbsorption.reduce (withGates (cross.take 8),[])) = some true ∧
      decideCNF 0 (withGates cross) = some false ∧ decideCNF 0 (withGates (cross.take 8)) = some true := by
  decide +kernel

end Examples

end CanonicalResidual.BinaryFrameMonomials.Rolling
