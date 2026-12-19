import ResidualAffineSharedEliminationQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! Native cost of recording one elimination and replaying arbitrary query rows. -/
namespace CanonicalResidual.AffineSharedElimination

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open XORSAT.Dense (Row System encRow encSystem)
open scoped Cslib.Complexity.XORSAT.Dense

private abbrev O := encOption encRow
private abbrev T := encList O
private abbrev S := encPair T encSystem
private abbrev I := encPair encUnary encSystem
private abbrev C := encPair T encBool

private def advance (s : Tape × System) : Tape × System :=
  let p := pivot s.2
  (p::s.1,s.2.map (XORSAT.Dense.clear (p.getD ⟨[],false⟩)))

private def finalize (s : Tape × System) : Tape × Bool :=
  (s.1.reverse,s.2.all fun r => !r.rhs)

private theorem advance_system (s : Tape × System) :
    (advance s).2 = XORSAT.Dense.step s.2 := rfl

private theorem scan_loop (n : Nat) (s : Tape × System) :
    finalize (advance^[n] s) =
      (s.1.reverse ++ (scan n s.2).1,(scan n s.2).2) := by
  induction n generalizing s with
  | zero => simp [finalize,scan]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    simp [advance,scan,List.append_assoc,pivot,XORSAT.Dense.step]

private theorem clear_poly : ComputableInPolyTime
    (fun p : Row × Row => XORSAT.Dense.clear p.1 p.2) (encPair encRow encRow) encRow := by
  unfold XORSAT.Dense.clear
  fun_prop

private theorem pivot_poly : ComputableInPolyTime pivot encSystem O := by
  unfold pivot
  fun_prop

private theorem advance_poly : ComputableInPolyTime advance S S := by
  let outer := encPair S O
  let acc := fst outer encRow
  let sys := (fst S O).snd'
  let selected := snd S O
  let pending := cons' selected (fst S O).fst'
  have lower := optionGetDWithInput selected (const (encOut := encRow) ⟨[],false⟩)
  have rewritten := mapWithInput (f := fun (s : (Tape × System) × Option Row) r =>
    XORSAT.Dense.clear (s.2.getD ⟨[],false⟩) r) sys
    (clear_poly.comp ((lower.comp acc).prod (snd outer encRow)))
  have package := id'.prod (pivot_poly.comp (snd T encSystem))
  exact ((pending.prod rewritten).comp package).of_enc_eq (fun _ => rfl)

private def cap (q : Nat × System) : Nat :=
  let n := (I q).length
  n*(4*n+6)+n+1

private theorem cap_poly : PolyBounded (fun q => (I q).length) cap :=
  ((PolyBounded.self.mul (((PolyBounded.const 4).mul PolyBounded.self).add (.const 6))).add
    PolyBounded.self).add (.const 1)

private def StateBound (q : Nat × System) (i : Nat) (s : Tape × System) : Prop :=
  s.1.length ≤ i ∧ (encSystem s.2).length ≤ (encSystem q.2).length ∧
    ∀ p ∈ s.1, (O p).length ≤ (encSystem q.2).length+1

private theorem initial (q : Nat × System) : StateBound q 0 ([],q.2) := by
  simp [StateBound]

private theorem next {q : Nat × System} {i : Nat} {s : Tape × System}
    (prior : StateBound q i s) : StateBound q (i+1) (advance s) := by
  refine ⟨Nat.succ_le_succ prior.1,(XORSAT.Dense.length_step_le s.2).trans prior.2.1,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | old
  · exact (length_encOption_find?_le encRow _ _).trans (Nat.add_le_add_right prior.2.1 1)
  · exact prior.2.2 p old

private theorem cap_bound (q : Nat × System) (i : Nat) (s : Tape × System)
    (rounds : i ≤ q.1) (bound : StateBound q i s) : (S s).length ≤ cap q := by
  let n := (I q).length
  have frame : n = 2*q.1+1+(encSystem q.2).length := by
    unfold n
    rw [length_encPair]
    simp
  have ncols : q.1 ≤ n := by omega
  have nrows : (encSystem q.2).length ≤ n := by omega
  have per (p : Option Row) (used : p ∈ s.1) : (O p).length ≤ n+1 :=
    (bound.2.2 p used).trans (Nat.add_le_add_right nrows 1)
  have tape := (length_encList_le O s.1 per).trans
    (Nat.mul_le_mul_right (2*(n+1)+1) (bound.1.trans (rounds.trans ncols)))
  have rest := bound.2.1.trans nrows
  rw [length_encPair]
  change 2*(T s.1).length+1+(encSystem s.2).length ≤ n*(4*n+6)+n+1
  calc
    _ ≤ 2*(n*(2*(n+1)+1))+1+n := Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ tape) 1) rest
    _ = _ := by ring

theorem scan_poly : ComputableInPolyTime (fun q : Nat × System => scan q.1 q.2) I C := by
  have starts : ComputableInPolyTime (fun q : Nat × System => (([] : Tape),q.2)) I S :=
    (const []).prod (snd encUnary encSystem)
  have loop := (iterate_spec (fst encUnary encSystem) starts advance_poly StateBound
    initial (fun _ _ _ _ h => next h) cap_poly cap_bound).1
  have finish : ComputableInPolyTime finalize S C := by
    unfold finalize
    fun_prop
  exact (finish.comp loop).of_enc_eq (fun q => by
    change C (scan q.1 q.2) = C (finalize (advance^[q.1] ([],q.2)))
    rw [scan_loop]
    rfl)

private abbrev ReplayState := List Bool × Row
private abbrev R := encPair encBits encRow
private abbrev W := encPair R O

private def replayStep (s : ReplayState) (p : Option Row) : ReplayState :=
  ((p.isNone && s.2.coeffs.headD false)::s.1,p.elim (dropHead s.2) (fun r => XORSAT.Dense.clear r s.2))

private def replayFinish (s : ReplayState) : Row := ⟨s.1.reverse,s.2.rhs⟩

private theorem replay_loop (t : Tape) (s : ReplayState) :
    replayFinish (t.foldl replayStep s) =
      ⟨s.1.reverse ++ (replay t s.2).coeffs,(replay t s.2).rhs⟩ := by
  induction t generalizing s with
  | nil => simp [replayFinish,replay]
  | cons p t ih =>
    rw [List.foldl_cons,ih]
    simp [replayStep,replay,List.append_assoc]

private theorem replayStep_poly :
    ComputableInPolyTime (fun p : ReplayState × Option Row => replayStep p.1 p.2) W R := by
  let state := fst R O
  let o := snd R O
  have head : ComputableInPolyTime (fun p : ReplayState × Option Row => p.1.2.coeffs.headD false)
      W encBool := by fun_prop
  have drop : ComputableInPolyTime (fun p : ReplayState × Option Row => dropHead p.1.2)
      W encRow := by unfold dropHead; fun_prop
  have read := bool_and' (bool_not.comp (optionIsSome o)) head
  have joined := bitsCons read state.fst'
  let e := snd W encRow
  have moved := optionElimWithInput (body := fun (p : ReplayState × Option Row) r =>
    XORSAT.Dense.clear r p.1.2) o drop
    (clear_poly.comp (e.prod (fst W encRow).fst'.snd'))
  apply (joined.prod moved).of_enc_eq
  rintro ⟨s,p⟩
  cases p <;> rfl

private theorem rowBits (r : Row) : (encRow r).length = 2*r.coeffs.length+2 := by
  enc_len [XORSAT.Dense.encRow_apply,List.length_singleton]

private theorem replayStep_grows (s : ReplayState) (p : Option Row) :
    (R (replayStep s p)).length ≤ (R s).length + 2 := by
  have len : (replayStep s p).2.coeffs.length ≤ s.2.coeffs.length := by
    cases p with
    | none =>
      change s.2.coeffs.tail.length ≤ s.2.coeffs.length
      rw [List.length_tail]
      exact Nat.sub_le _ _
    | some r => exact XORSAT.Dense.length_clear_le r s.2
  rw [length_encPair,length_encPair,rowBits,rowBits]
  change 2*(s.1.length+1)+1+(2*(replayStep s p).2.coeffs.length+2) ≤
    2*s.1.length+1+(2*s.2.coeffs.length+2)+2
  omega

theorem replay_poly :
    ComputableInPolyTime (fun p : Tape × Row => replay p.1 p.2) (encPair T encRow) encRow := by
  have starts := (const (encOut := encBits) []).prod (snd T encRow)
  have loop := foldl_of_bounded_growth (fst T encRow) starts replayStep_poly
    (growth := 2) replayStep_grows
  have last : ComputableInPolyTime replayFinish R encRow := by
    unfold replayFinish
    fun_prop
  exact (last.comp loop).of_enc_eq (fun p => by
    change encRow (replay p.1 p.2) = encRow (replayFinish (p.1.foldl replayStep ([],p.2)))
    rw [replay_loop]
    rfl)

theorem constantTrue_poly : ComputableInPolyTime constantTrue encRow encBool := by
  unfold constantTrue
  fun_prop

theorem query_poly :
    ComputableInPolyTime (fun p : (Tape × Bool) × Row => query p.1 p.2) (encPair C encRow) encBool := by
  have pattern := replay_poly.comp ((fst C encRow).fst'.prod (snd C encRow))
  exact bool_or' (bool_not.comp (fst C encRow).snd') (constantTrue_poly.comp pattern)

end CanonicalResidual.AffineSharedElimination
