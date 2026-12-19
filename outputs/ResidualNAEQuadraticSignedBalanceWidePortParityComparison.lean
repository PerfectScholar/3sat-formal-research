import ResidualNAEQuadraticSignedBalanceWidePortRelativeParity
import ResidualOpenTerminalCNFLower

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Relative.Comparison

open Cslib Cslib.Logic.PL
open BoundaryStates (Fits)
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def opposite {V : Type} (l : Literal V) : Literal V := (l.1,!l.2)

def clear {V : Type} (cs : CNF V) (x : V→Bool) : Prop := ¬∃ c∈cs,Fits x c

def clauseBank {V : Type} (cs : CNF V) : CNF V := cs.map (List.map opposite)

theorem clause_exact {V : Type} (c : Clause V) (x : V→Bool) :
    Clause.eval x (c.map opposite)=true↔¬Fits x c := by
  have bit (l : Literal V) : x l.1=(!l.2)↔x l.1≠l.2 := by
    cases l.2 <;> cases x l.1 <;> simp
  rw [Clause.eval_eq_true_iff]
  simp only [Fits,not_forall]
  constructor
  · rintro ⟨l,lm,eq⟩
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp lm
    exact ⟨q,qm,(bit q).mp eq⟩
  · rintro ⟨q,qm,h⟩
    exact ⟨opposite q,List.mem_map_of_mem qm,(bit q).mpr h⟩

theorem clause_bank_exact {V : Type} (cs : CNF V) (x : V→Bool) :
    (clauseBank cs).eval x=true↔clear cs x := by
  rw [CNF.eval_eq_true_iff]
  simp only [clauseBank,List.forall_mem_map,clause_exact,clear,not_exists,not_and]

theorem flat_cover_lower (n : Nat) (b : Bool) (cs : CNF (Fin (n+1)))
    (exactness : ∀ a : Fin (n+1)→Bool, clear cs a↔parityOn univ a=b) : 2^n≤cs.length := by
  have low := CanonicalResidual.OpenTerminalParity.exact_parity_cnf_lower n b (clauseBank cs)
    (fun a=>(clause_bank_exact cs a).trans (exactness a))
  simpa [clauseBank] using low

def finiteAssignment {d : Nat} (x : Fin d→Bool) (v : Nat) : Bool :=
  if h : v<d then x ⟨v,h⟩ else false

theorem finRange_vals (d : Nat) : (List.finRange d).map Fin.val=List.range d := by
  apply List.ext_getElem
  · simp
  · intros
    simp

theorem range_parity (d : Nat) (x : Fin d→Bool) :
    ((List.range d).countP (Articulation.normalize d (finiteAssignment x)))%2=
      target (parityOn univ x) := by
  have words : (List.range d).map (Articulation.normalize d (finiteAssignment x))=(List.finRange d).map x := by
    rw [←finRange_vals,List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Function.comp_apply,Articulation.normalize,finiteAssignment,i.isLt]
  have permutation : (List.finRange d).Perm (univ : Finset (Fin d)).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
    intro i
    simp
  have sumEq : ((List.finRange d).map x).sum=parityOn univ x := by
    rw [(permutation.map x).sum_eq,parityOn_eq_sum,Finset.sum_map_toList]
  rw [list_parity,words,sumEq]

def compactRow (d : Nat) (b : Bool) : Vertices := row d (d+1) (List.range d) b

theorem compact_row_exact (n : Nat) (b : Bool) (x : Fin (n+1)→Bool) :
    (∃ a : Nat→Bool,(∀ i : Fin (n+1),a i.val=x i) ∧ a (n+1)=false ∧
      |tally a (compactRow (n+1) b)|≤1)↔parityOn univ x=b := by
  let d := n+1
  have agree (a : Nat→Bool) :
      (∀ v<d+1,a v=finiteAssignment x v)↔
        (∀ i : Fin d,a i.val=x i) ∧ a d=false := by
    constructor
    · intro all
      refine ⟨fun i=>?_,?_⟩
      · have h := all i.val (by have := i.isLt; omega)
        rw [finiteAssignment,dite_eq_left i.isLt] at h
        exact h
      · have h := all d (by omega)
        rw [finiteAssignment,dite_eq_right (Nat.lt_irrefl d)] at h
        exact h
    · rintro ⟨bits,hr⟩ v hv
      by_cases h : v<d
      · rw [finiteAssignment,dite_eq_left h]
        exact bits ⟨v,h⟩
      · have eq : v=d := by omega
        subst v
        rw [finiteAssignment,dite_eq_right (Nat.lt_irrefl d)]
        exact hr
  have projection := projected_exact d (d+1) (List.range d) (finiteAssignment x) b
    (by simp [d]) (by omega) (fun v vm=>by have h := List.mem_range.mp vm; omega)
  have read : relation d (List.range d) b (finiteAssignment x)↔parityOn univ x=b := by
    unfold relation
    rw [range_parity]
    cases h : parityOn univ x <;> cases b <;> simp [target]
  rw [←read,←projection]
  simp only [compactRow]
  exact exists_congr (fun a=>by rw [agree,and_assoc])

theorem compact_row_length (n : Nat) (b : Bool) :
    (compactRow (n+1) b).length≤2*(n+2) := by
  have h := row_length (n+1) (n+1+1) (List.range (n+1)) b
  simpa [compactRow] using h

#print axioms flat_cover_lower
#print axioms range_parity
#print axioms compact_row_exact
#print axioms compact_row_length

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Relative.Comparison
