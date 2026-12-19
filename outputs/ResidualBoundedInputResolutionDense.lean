import ResidualBoundedInputResolutionSplit
import ResidualDenseSplitParityExpander

/-! The original odd-charge split core survives extra clauses which defeat hub discovery. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib Cslib.Logic.PL Cslib.Complexity Finset BitString SemanticSupport
open DenseCore (complete originalName HasTwoRoots)
open ParityCatalog (RowsInto)

theorem attempt_dense_extension (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (odd : parityOn univ charge = true) :
    let g := RotationMap.expander (Fin n)
    let m := Fintype.card g.edges
    let ends := g.edgeEnds ∘ (Fintype.equivFin g.edges).symm
    let src := (CNF.tseitinFormula ends charge).to3CNF.relabel (DenseHub.finSplitLabel m)
    ∀ {raw : CNF Nat} {ρ : Nat ↪ Nat}, RowsInto ((complete src).relabel ρ) raw → attempt 117 raw = some false := by
  intro g m ends src raw ρ placed
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr two
  let edgeName : Fin m ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
  let tag : SplitRetag.SplitName ↪ Nat := ⟨ρ ∘ originalName ∘ splitVarToNat,ρ.injective.comp
    (DenseCore.shift_injective.comp (SignedAttachments.sourceName_injective.comp splitVarToNat_injective))⟩
  have form : (src.relabel originalName).relabel ρ =
      ((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel tag := by
    dsimp only [src]
    rw [DenseHub.named_split_formula]
    simp only [toThreeSAT,CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp,tag]
    rfl
  have contains : RowsInto (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel tag) raw := by
    rw [← form]
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact placed _ (List.mem_map_of_mem (DenseHub.source_sub hs))
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph ends).Connected := by
    change (Multigraph.toSimpleGraph (g.edgeEnds ∘ (Fintype.equivFin g.edges).symm)).Connected
    rw [Multigraph.toSimpleGraph_comp,g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have degree (v : Fin n) : (Multigraph.incidence ends v).card ≤ 3+117 := by
    change (Multigraph.incidence (g.edgeEnds ∘ (Fintype.equivFin g.edges).symm) v).card ≤ 120
    rw [Multigraph.card_incidence_comp]
    simpa using g.card_incidence_edgeEnds_le v
  exact attempt_split_odd ends charge edgeName tag connected odd degree contains

private theorem isolated_no_triple {f : CNF Nat} {z w : Nat} {b : Bool} (fresh : z ∉ f.vars)
    (apart : w ≠ z) {r : Clause Nat} (inside : r ∈ (([(z,b)] : Clause Nat)::f)) :
    ¬(∃ p ∈ r, p.1 = z) ∨ ¬(∃ q ∈ r, q.1 = w) := by
  rcases List.mem_cons.mp inside with rfl | old
  · right
    rintro ⟨q,hq,e⟩
    obtain rfl := List.mem_singleton.mp hq
    exact apart e.symm
  · left
    rintro ⟨⟨v,s⟩,hit,e⟩
    exact fresh (e ▸ CNF.mem_vars.mpr ⟨r,old,s,hit⟩)

theorem isolated_unit_disables_recovery {f : CNF Nat} {z : Nat} (roots : HasTwoRoots f)
    (fresh : z ∉ f.vars) (b : Bool) : DenseRecovery.attemptSplitParity ([(z,b)]::f) = none := by
  let g : CNF Nat := [(z,b)]::f
  have old_lives {v : Nat} (live : v ∈ f.vars) : v ∈ g.vars := by
    obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp live
    exact CNF.mem_vars.mpr ⟨r,List.mem_cons_of_mem _ hr,s,hs⟩
  have new_live : z ∈ g.vars := CNF.mem_vars.mpr ⟨[(z,b)],List.mem_cons_self,b,List.mem_cons_self⟩
  obtain ⟨a,ha,c,hc,ac⟩ := roots
  have aOld := CNF.mem_distinctVars.mp ha
  have cOld := CNF.mem_distinctVars.mp hc
  have az : a ≠ z := fun h => fresh (h ▸ aOld)
  have cz : c ≠ z := fun h => fresh (h ▸ cOld)
  have locate : DenseRecovery.locate g = none := by
    apply List.find?_eq_none.mpr
    intro h _ found
    have scan := (DenseRecovery.hubTest_iff g h).mp found
    by_cases eq : h = z
    · subst h
      obtain ⟨r,hr,yes⟩ := scan a (old_lives aOld) c (old_lives cOld) az cz ac
      obtain ⟨t,u,_⟩ := (DenseRecovery.triple_iff ..).mp yes
      exact (isolated_no_triple fresh az hr).elim (fun no => no t) (fun no => no u)
    · obtain ⟨w,hw,wz,wh⟩ : ∃ w ∈ f.vars, w ≠ z ∧ w ≠ h := by
        by_cases aHub : a = h
        · exact ⟨c,cOld,cz,fun cHub => ac (aHub.trans cHub.symm)⟩
        · exact ⟨a,aOld,az,aHub⟩
      obtain ⟨r,hr,yes⟩ := scan z new_live w (old_lives hw) (fun same => eq same.symm) wh (fun same => wz same.symm)
      obtain ⟨_,u,v⟩ := (DenseRecovery.triple_iff ..).mp yes
      exact (isolated_no_triple fresh wz hr).elim (fun no => no u) (fun no => no v)
  change DenseRecovery.attemptSplitParity g = none
  simp [DenseRecovery.attemptSplitParity,DenseRecovery.recover,locate]

theorem isolated_unit_comparison {f : CNF Nat} {k z : Nat} (roots : HasTwoRoots f)
    (fresh : z ∉ f.vars) (b : Bool) (hit : attempt k f = some false) :
    attempt k ([(z,b)]::f) = some false ∧ DenseRecovery.attemptSplitParity ([(z,b)]::f) = none := by
  have placed : RowsInto f ([(z,b)]::f) := fun r hr => ⟨r,List.mem_cons_of_mem _ hr,List.Perm.refl r⟩
  exact ⟨attempt_reject_mono placed k hit,isolated_unit_disables_recovery roots fresh b⟩

end CanonicalResidual.BoundedInputResolution
