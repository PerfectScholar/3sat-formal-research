import ResidualAffineFrameCompactHullNative
import ResidualConditionalHornGroupedCompactAffine
import ResidualConditionalHornGroupedAffineCheckControls

namespace CanonicalResidual.AffineFrameConsequences.Compact.Controls

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000

def edges (i : Nat) : CNF Nat :=
  [[(i,false),(0,true)],[(i,true),(0,false)]]

def star (n : Nat) : CNF Nat := (List.range n).flatMap edges

private theorem star_width (n : Nat) : Binary (star n) := by
  intro r used
  obtain ⟨i,_,row⟩ := List.mem_flatMap.mp used
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl <;> rfl

theorem star_names (n v : Nat) : v ∈ (star n).vars ↔ v < n := by
  constructor
  · intro used
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
    obtain ⟨i,hi,row⟩ := List.mem_flatMap.mp hr
    have hi' := List.mem_range.mp hi
    have loc : v = i ∨ v = 0 := by
      simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl | rfl <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit <;>
        exact lit.elim (fun h => .inl h.1) (fun h => .inr h.1)
    rcases loc with rfl | rfl <;> omega
  · intro hv
    have used : [(v,false),(0,true)] ∈ star n :=
      List.mem_flatMap.mpr ⟨v,List.mem_range.mpr hv,List.mem_cons_self⟩
    exact CNF.mem_vars.mpr ⟨_,used,false,List.mem_cons_self⟩

theorem star_num_vars (n : Nat) : (star n).numVars = n := by
  have same : (star n).vars.toFinset = Finset.range n := by
    ext v
    simp [star_names]
  rw [← CNF.length_distinctVars]
  calc
    (star n).distinctVars.length = (star n).vars.toFinset.card := by
      rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
      congr 1
      ext v
      simp [CNF.mem_distinctVars]
    _ = n := by rw [same,Finset.card_range]

theorem star_models (a : Nat → Bool) (n : Nat) :
    (star n).eval a = true ↔ ∀ i < n,a i = a 0 := by
  have edge (i : Nat) : (edges i).eval a = true ↔ a i = a 0 := by
    cases hi : a i <;> cases ho : a 0 <;>
      simp [edges,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hi,ho]
  simp [star,CNF.eval_flatMap_eq_true_iff,edge]

private theorem star_live (n : Nat) : (star n).Satisfiable :=
  ⟨fun _ => false,(star_models _ _).mpr (fun _ _ => rfl)⟩

theorem dense_quadratic (n : Nat) : n*n ≤ (hull (star n)).length := by
  classical
  let row (p : Fin n × Fin n) : Eqn := ⟨[p.1.val,p.2.val],false⟩
  have included (p : Fin n × Fin n) : row p ∈ hull (star n) := by
    apply (hull_iff (star_width n) _).mpr
    refine ⟨by simp [row],?_,?_⟩
    · intro v used
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
      apply (star_names ..).mpr
      exact used.elim (fun same => same ▸ p.1.isLt) (fun same => same ▸ p.2.isLt)
    · intro a model
      have h := (star_models a n).mp model
      have x := h p.1.val p.1.isLt
      have y := h p.2.val p.2.isLt
      change (a p.1.val + (a p.2.val + false) = false)
      rw [x,y]
      cases a 0 <;> rfl
  let key (p : Fin n × Fin n) : ↥(hull (star n)).toFinset :=
    ⟨row p,List.mem_toFinset.mpr (included p)⟩
  have inj : Function.Injective key := by
    intro p q eq
    have same := congrArg (fun x : ↥(hull (star n)).toFinset => x.val.vars) eq
    simp only [key,row,List.cons.injEq,and_true] at same
    exact Prod.ext (Fin.ext same.1) (Fin.ext same.2)
  have count := Fintype.card_le_of_injective key inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at count
  exact count.trans (List.toFinset_card_le _)

theorem compact_linear (n : Nat) : (build (star n)).length ≤ n :=
  by simpa only [star_num_vars] using build_count_sat (star_width n) (star_live n)

def forcedAndComplement : CNF Nat :=
  [[(0,true)],[(1,true),(2,true)],[(1,false),(2,false)],[(2,true),(3,false)]]

theorem checks_forced_and_complement :
    (build forcedAndComplement).length = 2 ∧
      build ([[]] : CNF Nat) = [⟨[],true⟩] :=
  ⟨by decide +kernel,by decide +kernel⟩

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped

theorem retains_mixed_and_parity_controls :
    AffineCheck.Compact.attempt AffineCheck.Controls.raw = some false ∧
      AffineCheck.Compact.attempt ParityControl.formula = some false := by
  simp only [AffineCheck.Compact.attempt_eq,AffineCheck.Controls.mixed_refutes,AffineCheck.Controls.closes_k33,and_self]

#print axioms star_num_vars
#print axioms dense_quadratic
#print axioms compact_linear
#print axioms checks_forced_and_complement
#print axioms retains_mixed_and_parity_controls

end CanonicalResidual.AffineFrameConsequences.Compact.Controls
