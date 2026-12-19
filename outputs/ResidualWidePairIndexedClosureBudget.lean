import ResidualWidePairIndexedClosure

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure

open Cslib.Logic.PL

def probeCount (s : State) : Nat :=
  if s.1 then 0 else
    match Capacity.inspect s.2.2 with
    | some _ => 0
    | none => (scan s.2.2).2.length

def potential (s : State) : Nat :=
  if s.1 then 0 else s.2.2.numVars * (s.2.2.numVars + 1)

def totalProbes : State → Nat → Nat
  | _, 0 => 0
  | s, i+1 => probeCount s + totalProbes (tick s) i

theorem scan_probes_bound (f : CNF Nat) : (scan f).2.length ≤ 2 * f.numVars := by
  rw [scan_exact]
  refine (firstPrefix_isPrefix (report f)).length_le.trans_eq ?_
  simp [report,reportFromCache,catalogue_size]

theorem step_probe_budget (s : State) : probeCount s + potential (tick s) ≤ potential s := by
  cases halted : s.1 with
  | true => simp [probeCount,potential,tick,halted]
  | false =>
    let n := s.2.2.numVars
    have calls : probeCount s ≤ 2*n := by
      cases actual : Capacity.inspect s.2.2 with
      | none => simpa [probeCount,halted,actual,n] using scan_probes_bound s.2.2
      | some b => simp [probeCount,halted,actual]
    have before : potential s = n*(n+1) := by simp [potential,halted,n]
    rw [before]
    cases next : (tick s).1 with
    | true =>
      have room : 2*n ≤ n*(n+1) := by
        cases n with
        | zero => simp
        | succ j => calc
            2 * (j+1) = (j+1)*2 := Nat.mul_comm ..
            _ ≤ (j+1)*(j+1+1) := Nat.mul_le_mul_left (j+1) (by omega)
      simpa [potential,next] using calls.trans room
    | false =>
      let m := (tick s).2.2.numVars
      have rank : m < n := by
        have active : (round s.2.2).1 = false := by simpa [tick,halted] using next
        simpa [m,n,tick,halted] using round_shrinks active
      have smaller : m*(m+1) ≤ (n-1)*n := Nat.mul_le_mul (by omega) (by omega)
      have old : 2*n+(n-1)*n = n*(n+1) := by
        cases n with
        | zero => rfl
        | succ j => simp only [Nat.succ_sub_one]; ring
      have tally := (Nat.add_le_add calls smaller).trans_eq old
      simpa only [potential,next,Bool.false_eq_true,ite_false,m] using tally

theorem totalProbes_bound (s : State) (i : Nat) :
    totalProbes s i + potential ((tick^[i]) s) ≤ potential s := by
  induction i generalizing s with
  | zero => simp [totalProbes]
  | succ i ih =>
    rw [totalProbes,Function.iterate_succ_apply,Nat.add_assoc]
    exact (Nat.add_le_add_left (ih (tick s)) _).trans (step_probe_budget s)

theorem raw_probes_bound (f : CNF Nat) : totalProbes (start f) (f.numVars+1) ≤ f.numVars*(f.numVars+1) := by
  exact (Nat.le_add_right _ _).trans (totalProbes_bound (start f) (f.numVars+1))

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure
