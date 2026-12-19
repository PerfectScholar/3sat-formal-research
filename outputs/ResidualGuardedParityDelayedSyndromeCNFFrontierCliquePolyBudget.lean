import ResidualGuardedParityDelayedSyndromeCNFFrontierCliqueBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! No fixed-degree polynomial table budget covers all paired-clause inputs. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encIndices := encPair encUnary encUnary

private theorem row_poly (sign : Bool) :
    ComputableInPolyTime (fun p : Nat × Nat => row p.1 p.2 sign) encIndices encRow := by
  have i := unary_to_binary.comp (fst encUnary encUnary)
  have j := unary_to_binary.comp (snd encUnary encUnary)
  have bit : ComputableInPolyTime (fun _ : Nat × Nat => sign) encIndices encBool := const sign
  have first := (binary_mul' (const 2) i).prod bit
  have second := (binary_mul' (const 2) j).prod bit
  have last := (binary_add' (binary_mul' (const 2) (binary_pair' i j)) (const 1)).prod bit
  exact cons' first (cons' second (cons' last (const [])))

private theorem pair_rows_poly :
    ComputableInPolyTime (fun p : Nat × Nat => if p.1 < p.2 then [row p.1 p.2 true,row p.1 p.2 false] else [])
      encIndices encCNF := by
  have test := unary_le' (unary_succ.comp (fst encUnary encUnary)) (snd encUnary encUnary)
  exact (test.ite (cons' (row_poly true) (cons' (row_poly false) (const []))) (const [])).of_enc_eq
    (fun _ => by
      simp only [Function.comp_apply,Nat.succ_le_iff,decide_eq_true_eq]
      rfl)

theorem formula_poly : ComputableInPolyTime formula encUnary encCNF := by
  have inner := flatMapWithInput
    (f := fun (p : Nat × Nat) j => if p.2 < j then [row p.2 j true,row p.2 j false] else [])
    (unary_range' (fst encUnary encUnary))
    (pair_rows_poly.comp ((fst encIndices encUnary).snd'.prod (snd encIndices encUnary)))
  exact flatMapWithInput
    (f := fun (n : Nat) i => (List.range n).flatMap fun j =>
      if i < j then [row i j true,row i j false] else [])
    (unary_range' id') inner

private theorem length_encList_perm {α : Type} (enc : α ↪ List Bool)
    {a b : List α} (order : a.Perm b) : (encList enc a).length = (encList enc b).length := by
  simp only [length_encList]
  exact (order.map _).sum_eq

theorem polyBudget_perm (d : Nat) {f g : CNF Nat} (order : f.Perm g) : polyBudget d f = polyBudget d g := by
  have formulas : (encCNF f).length = (encCNF g).length := length_encList_perm encRow order
  have names : (encNames f.vars).length = (encNames g.vars).length :=
    length_encList_perm encNat (order.flatten.map Prod.fst)
  simp only [polyBudget,formulas,sampleSpace,names]

private theorem square_le_power (m : Nat) (large : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases earlier : 4 ≤ m
    · have linear := Nat.mul_le_mul_right m (show 3 ≤ m by omega)
      calc
        (m+1)*(m+1) ≤ 2*(m*m) := by nlinarith
        _ ≤ 2*2^m := Nat.mul_le_mul_left 2 (ih earlier)
        _ = 2^(m+1) := by rw [pow_succ,Nat.mul_comm]
    · have small : m = 3 := by omega
      subst m
      decide

private theorem beats_polynomial (C k : Nat) : ∃ n ≥ 3, C*(n+1)^k < 2^(n-2) := by
  let m := C+k+5
  let n := 2^m
  have large : 4 ≤ m := by simp only [m]; omega
  have square : m*m ≤ n := square_le_power m large
  have main : m ≤ n := (Nat.le_mul_self m).trans square
  have coefficient : C ≤ 2^m := (show C ≤ m by simp only [m]; omega).trans main
  have next : n+1 ≤ 2^(m+1) := by
    have pos : 0 < n := Nat.two_pow_pos m
    rw [pow_succ]
    change n+1 ≤ n*2
    omega
  have compare := Nat.mul_le_mul_left (m+1) (show k+4 ≤ m by simp only [m]; omega)
  have gap : m+(m+1)*k+3 ≤ m*m := by nlinarith
  have exponent : m+(m+1)*k < n-2 := by omega
  refine ⟨n,by omega,?_⟩
  calc
    C*(n+1)^k ≤ 2^m*(2^(m+1))^k := Nat.mul_le_mul coefficient (Nat.pow_le_pow_left next k)
    _ = 2^(m+(m+1)*k) := by rw [pow_add (2 : Nat) m ((m+1)*k),pow_mul (2 : Nat) (m+1) k]
    _ < 2^(n-2) := Nat.pow_lt_pow_right (by decide) exponent

theorem fixed_degree_fails (d : Nat) :
    ∃ n ≥ 3, ∀ f : CNF Nat, f.Perm (formula n) → decideWithPolyBudget d f = none := by
  obtain ⟨C,k,bound⟩ := ((polyBudget_poly d).comp formula_poly).polyBounded_length.exists_le
  obtain ⟨n,large,gap⟩ := beats_polynomial C k
  have sized : polyBudget d (formula n) ≤ C*(n+1)^k := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using bound n
  refine ⟨n,large,fun f order => ?_⟩
  have same := polyBudget_perm d order
  have insufficient : polyBudget d f < 2^(n-2) := same ▸ sized.trans_lt gap
  exact all_orders_small_budget large order insufficient

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique.fixed_degree_fails
