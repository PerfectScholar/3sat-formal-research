import ResidualPrivateLinkProjection
import ReplayOrientedLinkMatching1586

namespace CanonicalResidual.PrivateLinkComponents.Projection.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 2200000
set_option maxRecDepth 22500

def cycle : CNF Nat :=
  [[(0,true),(2,true),(4,true)],[(1,true),(3,true),(5,true)],
    [(4,false),(1,false)],[(5,false),(0,false)]]

def path : CNF Nat :=
  [[(6,true),(2,true),(4,true)],[(1,true),(3,true),(5,true)],
    [(4,false),(1,false)],[(5,false),(0,false)]]

private def rest : CNF Nat := [[(2,false)],[(2,false),(9,true)]]

theorem cycle_disappears :
    (links cycle).length = 4 ∧ (region (cycle,0)).length = 4 ∧
    reduce cycle = [] ∧ run cycle = some true := by
  decide +kernel

theorem shared_exterior_retained :
    reduce (cycle ++ rest) = rest ∧ (links (cycle ++ rest)).length = 4 := by
  decide +kernel

theorem broken_cycle_has_boundary :
    (links path).length = 3 ∧ (region (path,0)).length = 4 ∧
    (reduce path).length = 1 ∧ ((reduce path).headD []).length = 4 ∧
    (reduce path).eval (fun v => v == 0) = false ∧
    (reduce path).eval (fun v => v == 0 || v == 6) = true := by
  decide +kernel

theorem encoded_overlap_retains_sat :
    let f := OrientedLinkBatch.Matching.Controls.raw
    (prepare f).length = 1 ∧ OrientedLinkBatch.Reduction.binary (prepare f) = true ∧ run f = some true := by
  decide +kernel

private theorem pointwise_or_width {target : Clause Nat} {g : CNF Nat} {a : Nat → Bool}
    (distinct : target.Nodup) (off : target.eval a = false)
    (same : ∀ b, g.eval b = true ↔ target.eval b = true) :
    ∃ c ∈ g, target ⊆ c ∧ target.length ≤ c.length := by
  have reject : g.eval a ≠ true := by
    intro yes
    have hit := (same a).mp yes
    rw [off] at hit
    contradiction
  obtain ⟨c,used,blocked⟩ : ∃ c ∈ g,c.eval a ≠ true := by
    by_contra! every
    exact reject ((CNF.eval_eq_true_iff ..).mpr every)
  have required : target ⊆ c := by
    intro l inTarget
    let b := Function.update a l.1 l.2
    have opened : target.eval b = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,inTarget,by simp [b]⟩
    obtain ⟨k,inClause,on⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp ((same b).mpr opened) c used)
    have name : k.1 = l.1 := by
      by_contra no
      have original : a k.1 = k.2 := by simpa [b,Function.update_of_ne no] using on
      exact blocked ((Clause.eval_eq_true_iff ..).mpr ⟨k,inClause,original⟩)
    have sign : k.2 = l.2 := by simpa [b,name] using on.symm
    exact (Prod.ext name sign : k = l) ▸ inClause
  exact ⟨c,used,required,distinct.length_le_of_subset required⟩

theorem broken_cycle_requires_wide_row {g : CNF Nat}
    (same : ∀ a, g.eval a = true ↔ (reduce path).eval a = true) : ∃ c ∈ g,4 ≤ c.length := by
  let target : Clause Nat := [(6,true),(2,true),(3,true),(0,false)]
  have shape : reduce path = [target] := by decide +kernel
  have pointwise (a : Nat → Bool) : g.eval a = true ↔ target.eval a = true := by
    simpa [shape,CNF.eval_cons,CNF.eval_nil] using same a
  obtain ⟨c,used,_,wide⟩ := pointwise_or_width (target := target) (a := fun v => v == 0)
    (by decide +kernel) (by decide +kernel) pointwise
  exact ⟨c,used,wide⟩

#eval ((links cycle).length,(region (cycle,0)).length,reduce cycle,run cycle)
#eval ((links path).length,(region (path,0)).length,reduce path)
#eval
  let f := OrientedLinkBatch.Matching.Controls.raw
  (f.length,(CompanionCollapse.collapse f).length,prepare f,run f)

end CanonicalResidual.PrivateLinkComponents.Projection.Controls
