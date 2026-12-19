import ResidualUnitBankAdaptiveSymbolicBlockNative
import ResidualUnitBankAdaptiveScopeWindowControls

/-! A signed Fano support requires three simultaneous eliminations for this
compiler. A separate four-port relation certifies a genuine width barrier. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SymbolicBlock.Controls

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def signedFano : CNF Nat :=
  [[(1,true),(2,true),(3,false)],[(1,false),(2,false),(3,true)],
   [(1,true),(4,false),(5,true)],[(1,false),(4,true),(5,false)],
   [(1,true),(6,false),(7,false)],[(1,false),(6,true),(7,true)],
   [(2,true),(4,true),(6,false)],[(2,false),(4,false),(6,true)],
   [(2,true),(5,true),(7,true)],[(2,false),(5,false),(7,false)],
   [(3,true),(4,true),(7,false)],[(3,false),(4,false),(7,true)],
   [(3,true),(5,true),(6,true)],[(3,false),(5,false),(6,false)]]

private theorem shape : signedFano.IsExactThreeDistinct := by decide +kernel

theorem signed_fano_no_physical_window : ScopeWindow.NoWindow signedFano :=
  ScopeWindow.Controls.no_small_window_of_clique (by decide +kernel) (by decide +kernel)

theorem signed_fano_old_fixed : ScopeWindow.prepare signedFano = signedFano := by
  have width : ∀ r ∈ signedFano,r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have core := ScopeWindow.no_window_scope_core width signed_fano_no_physical_window
  have h := (ScopeWindow.step_fixed_iff width).mpr ⟨core,signed_fano_no_physical_window⟩
  exact Function.iterate_fixed h _

private theorem unary_tests :
    signedFano.distinctVars.all (fun u => !NAE.SharedSelectors.widthCheck (compile (signedFano,[u]))) = true := by
  decide +kernel

private theorem pair_tests :
    signedFano.distinctVars.all (fun u => signedFano.distinctVars.all (fun v =>
      !NAE.SharedSelectors.widthCheck (compile (signedFano,[u,v])))) = true := by
  decide +kernel

theorem smaller_blocks_decline {s : Names} (listed : s ∈ ScopeWindow.catalogue signedFano)
    (small : s.length ≤ 2) : NAE.SharedSelectors.widthCheck (compile (signedFano,s)) = false := by
  obtain ⟨nonempty,_,_,live⟩ := ScopeWindow.candidate_shape listed
  cases s with
  | nil => contradiction
  | cons u tail =>
    have first := live (List.mem_cons_self : u ∈ u::tail)
    cases tail with
    | nil => simpa using List.all_eq_true.mp unary_tests u first
    | cons v rest =>
      have second := live (by simp : v ∈ u::v::rest)
      have empty : rest = [] := List.length_eq_zero_iff.mp (by
        change rest.length + 1 + 1 ≤ 2 at small
        omega)
      subst rest
      simpa using List.all_eq_true.mp (List.all_eq_true.mp pair_tests u first) v second

theorem three_name_projection :
    (compile (signedFano,[1,2,3])).length = 2 ∧
    NAE.SharedSelectors.widthCheck (compile (signedFano,[1,2,3])) = true := by
  decide +kernel

private theorem signed_fano_unit_fixed : signedFano.unitPropagate = signedFano := by decide +kernel
private theorem signed_fano_leaf : leaf signedFano = none := by decide +kernel
private theorem leaf_empty : leaf [] = some true := by
  have hit : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨by simp,⟨fun _ => false,rfl⟩⟩
  simp [leaf,narrow,hit]

theorem signed_fano_clears : prepare signedFano = [] := by decide +kernel

theorem signed_fano_strict_extension :
    ScopeWindow.run signedFano = none ∧ run signedFano = some true := by
  have width : NAE.SharedSelectors.widthCheck signedFano = true := by decide +kernel
  constructor
  · simp [ScopeWindow.run,signed_fano_unit_fixed,width,signed_fano_old_fixed,signed_fano_leaf]
  · simp [run,signed_fano_unit_fixed,width,signed_fano_clears,leaf_empty]

def fourPort : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]

theorem four_projection :
    compile (fourPort,[0]) = [[(1,true),(2,true),(3,true),(4,true)]] := by decide +kernel

theorem four_requires_width :
    ¬ ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 3) ∧
      ∀ a : Nat → Bool,g.eval a = true ↔ (compile (fourPort,[0])).eval a = true := by
  rintro ⟨g,width,exactEval⟩
  let zero : Nat → Bool := fun _ => false
  have falsified : g.eval zero ≠ true := by
    intro yes
    have no := (exactEval zero).mp yes
    simp [four_projection,zero,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at no
  have bad : ∃ r ∈ g,r.eval zero ≠ true := by
    by_contra absent
    apply falsified
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => by by_contra no; exact absent ⟨r,hr,no⟩)
  obtain ⟨r,hr,no⟩ := bad
  have mandatory (v : Nat) (inside : v ∈ ([1,2,3,4] : List Nat)) : (v,true) ∈ r := by
    let spike (u : Nat) : Bool := u == v
    have fixes : (compile (fourPort,[0])).eval spike = true := by
      rw [four_projection]
      simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
      apply (Clause.eval_eq_true_iff ..).mpr
      refine ⟨(v,true),?_,by simp [spike]⟩
      simpa using inside
    have rowFixed := (CNF.eval_eq_true_iff ..).mp ((exactEval spike).mpr fixes) r hr
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp rowFixed
    have positive : l.2 = true := by
      cases bit : l.2
      · exact (no ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [zero,bit]⟩)).elim
      · rfl
    have same : l.1 = v := by simpa [spike,positive] using yes
    obtain ⟨u,b⟩ := l
    change u = v at same
    change b = true at positive
    subst u
    subst b
    exact hl
  let wanted : Clause Nat := [(1,true),(2,true),(3,true),(4,true)]
  have sub : wanted ⊆ r := by
    intro l hl
    simp only [wanted,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact mandatory _ (by simp)
  have distinct : wanted.Nodup := by decide
  have necessary := distinct.length_le_of_subset sub
  have n : wanted.length = 4 := rfl
  have upper := width r hr
  omega

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SymbolicBlock.Controls
