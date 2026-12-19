import ResidualGuardedLayerBankBranchSelection

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def footprint (q : Query) : Nat := (encodeQuery q).length

private theorem retain_bits (f : CNF Nat) (l : Literal Nat) :
    (encCNF (retain f l)).length ≤ (encCNF f).length := by
  let R := BatchBinary.encRow
  let L := BatchBinary.encLit
  have shrink (r : Clause Nat) : (R (eraseRow [l.1] r)).length ≤ (R r).length :=
    length_encList_sublist L List.filter_sublist
  exact (length_encList_map_le R R (fun r _ => shrink r)).trans (length_encList_sublist R List.filter_sublist)

theorem cut_bits (q : Query) (l : Literal Nat) : footprint (cut q l) ≤ footprint q := by
  have rows := retain_bits q.1 l
  change (encCNF (cut q l).1).length ≤ (encCNF q.1).length at rows
  have bank : (encodeBank ((cut q l).2)).length ≤ (encodeBank q.2).length :=
    length_encList_map_le encCNF encCNF (fun r _ => retain_bits r (opposite l))
  change (encPair encCNF encodeBank (cut q l)).length ≤ (encPair encCNF encodeBank q).length
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add (by omega) bank

/-- Charge the nodes actually reached by the short-circuit search. A node
weight may include any nondecreasing cost in the residual query length. -/
def charged (weight : Nat → Nat) : Nat → Query → Names → Names → Nat
  | fuel,q,xs,ms =>
    let here := weight (footprint q)
    if impossible q then here else
    match fuel,xs with
    | _,[] => here
    | 0,_::_ => here
    | k+1,v::rest =>
      let left := cut q (v,false)
      let below := charged weight k left rest ms
      here + below + if search k left rest ms then 0 else charged weight k (cut q (v,true)) rest ms

theorem charged_dead (weight : Nat → Nat) (k : Nat) (q : Query) (xs ms : Names) (h : impossible q = true) :
    charged weight k q xs ms = weight (footprint q) := by
  cases k <;> cases xs <;> simp [charged,h]

private theorem base_budget (k : Nat) (n : Nat) : n ≤ (2^(k+1)-1)*n := by
  have size : 1 ≤ 2^(k+1)-1 := by
    rw [pow_succ]
    have positive : 0 < (2^k : Nat) := pow_pos (by decide) _
    omega
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right n size

theorem charged_bound {weight : Nat → Nat} (mono : Monotone weight) (k : Nat) (q : Query) (xs ms : Names) :
    charged weight k q xs ms ≤ (2^(k+1)-1)*weight (footprint q) := by
  induction k generalizing q xs with
  | zero => cases xs <;> simp [charged]
  | succ k ih =>
    by_cases bad : impossible q = true
    · rw [charged_dead weight _ _ _ _ bad]
      exact base_budget ..
    · cases xs with
      | nil => simpa [charged,bad] using base_budget (k+1) (weight (footprint q))
      | cons v rest =>
        let depth := 2^(k+1)-1
        let root := weight (footprint q)
        have a := (ih (cut q (v,false)) rest).trans (Nat.mul_le_mul_left depth (mono (cut_bits q (v,false))))
        have b := (ih (cut q (v,true)) rest).trans (Nat.mul_le_mul_left depth (mono (cut_bits q (v,true))))
        have sum : root + depth*root + depth*root = (2^(k+1+1)-1)*root := by
          have positive : 0 < (2^(k+1) : Nat) := pow_pos (by decide) _
          rw [pow_succ]
          have double : 2^(k+1)*2-1 = 1+depth+depth := by dsimp [depth]; omega
          rw [double,Nat.add_mul,Nat.add_mul,Nat.one_mul]
        refine (show charged weight (k+1) q (v::rest) ms ≤ root + depth*root + depth*root from ?_).trans_eq sum
        simp only [charged,Bool.eq_false_iff.mpr bad,Bool.false_eq_true,ite_false]
        apply Nat.add_le_add (Nat.add_le_add_left a root)
        split
        · exact Nat.zero_le _
        · exact b

theorem node_bound (k : Nat) (q : Query) (xs ms : Names) : charged (fun _ => 1) k q xs ms ≤ 2^(k+1)-1 := by
  simpa only [Nat.mul_one] using charged_bound (weight := fun _ => 1) (fun _ _ _ => le_rfl) k q xs ms

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch
