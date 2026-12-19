import ResidualProjectedScopePeelNative
import ResidualDenseLinearPaddingNative

/-! The previously verified dense linear class prevents both kinds of scope reduction. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board Factor)
open DistinctSupports (support support_mem)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff)

private theorem row_factor_support (r : Clause Nat) : (Join.rowFactor r).1.toFinset = support r := by
  simp [Join.rowFactor,Join.rowScope,support]

private theorem scope_size {f : CNF Nat} (linear : HornPair.LinearThree f)
    {r : Clause Nat} (used : r ∈ f) : (Join.rowFactor r).1.length = 3 := by
  have unique : (Join.rowFactor r).1.Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup unique,row_factor_support]
  exact (linear.1 r used).2

private theorem different_factor {f : CNF Nat} (linear : HornPair.LinearThree f)
    {r q : Clause Nat} (inR : r ∈ f) (inQ : q ∈ f) (different : r ≠ q) :
    Join.rowFactor r ≠ Join.rowFactor q := by
  intro same
  have equal : support r = support q := by
    simpa only [row_factor_support] using congrArg (fun t : Factor => t.1.toFinset) same
  have small := linear.2 r inR q inQ different
  rw [← equal,inter_self,(linear.1 r inR).2] at small
  omega

private theorem another_row {f : CNF Nat} (dense : Dense f) {r : Clause Nat} {v : Nat}
    (used : v ∈ (Join.rowFactor r).1) (hr : r ∈ f) :
    ∃ q ∈ f,q ≠ r ∧ v ∈ (Join.rowFactor q).1 := by
  have inSupport : v ∈ support r := by
    rw [← row_factor_support]
    exact List.mem_toFinset.mpr used
  obtain ⟨⟨name,b⟩,shown,same⟩ := support_mem.mp inSupport
  change name = v at same
  subst name
  have large := dense v (CNF.mem_vars.mpr ⟨r,hr,b,shown⟩)
  by_contra no
  have fits : (f.toFinset.filter fun q => v ∈ support q) ⊆ {r} := by
    intro q hq
    obtain ⟨original,inside⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_singleton.mpr
    by_contra ne
    apply no
    refine ⟨q,List.mem_toFinset.mp original,ne,List.mem_toFinset.mp ?_⟩
    rwa [row_factor_support]
  have small := Finset.card_le_card fits
  simp only [card_singleton] at small
  omega

private theorem boundary_full {f : CNF Nat} (linear : HornPair.LinearThree f) (dense : Dense f)
    {r : Clause Nat} (used : r ∈ f) :
    boundary (Join.fromCNF f) (Join.rowFactor r) = (Join.rowFactor r).1 := by
  unfold boundary Join.common
  apply List.filter_eq_self.mpr
  intro v hv
  obtain ⟨q,hq,ne,inside⟩ := another_row dense hv used
  exact List.any_eq_true.mpr ⟨Join.rowFactor q,Join.mem_remainder.mpr
    ⟨List.mem_map_of_mem (f := Join.rowFactor) hq,different_factor linear hq used ne⟩,
    List.contains_iff_mem.mpr inside⟩

theorem dense_linear_fixed {f : CNF Nat} (linear : HornPair.LinearThree f) (dense : Dense f) :
    next (Join.fromCNF f) = none := by
  let ts := Join.fromCNF f
  have stalled : Join.step ts = none := by
    unfold Join.step
    apply List.findSome?_eq_none_iff.mpr
    rintro ⟨s,t⟩ located
    obtain ⟨hs,ht⟩ := Join.mem_pairs.mp located
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    by_cases same : r = q
    · simp [Join.trial,same]
    · have ne := different_factor linear hr hq same
      have cover : ¬ (boundary ts (Join.rowFactor r)).all (Join.rowFactor q).1.contains = true := by
        rw [boundary_full linear dense hr]
        intro yes
        have sub : support r ⊆ support q := by
          intro v hv
          rw [← row_factor_support q]
          exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
            (List.all_eq_true.mp yes v (List.mem_toFinset.mp ((row_factor_support r).symm ▸ hv))))
        have small := linear.2 r hr q hq same
        rw [inter_eq_left.mpr sub,(linear.1 r hr).2] at small
        omega
      change ¬ (Join.common (Join.rowFactor r).1 (Join.remainder ts (Join.rowFactor r))).all
        (Join.rowFactor q).1.contains = true at cover
      simp [Join.trial,ne,cover]
  have noPeel : privateStep ts = none := by
    have absent : ts.find? (fun t => shrinks (ts,t)) = none := by
      apply List.find?_eq_none.mpr
      intro t ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      simp [shrinks,ts,boundary_full linear dense hr]
    simp [privateStep,absent]
  exact (show next ts = none from by simp [next,stalled,noPeel])

theorem dense_linear_decline {f : CNF Nat} (linear : HornPair.LinearThree f) (dense : Dense f)
    (nonempty : f ≠ []) : raw f = none := by
  let ts := Join.fromCNF f
  have fixed : next ts = none := dense_linear_fixed linear dense
  have stable : run ts = ts := by
    unfold run
    cases budget ts <;> simp [runBudget,fixed]
  have legal : NAE.SharedSelectors.widthCheck f = true :=
    (width_iff _).mpr fun r hr => (linear.1 r hr).1.le
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f nonempty
  have inR : Join.rowFactor r ∈ ts := List.mem_map_of_mem hr
  have nonzero : (Join.rowFactor r).1 ≠ [] := by
    intro none
    have count := scope_size linear hr
    rw [none] at count
    contradiction
  obtain ⟨v,seed⟩ := List.exists_mem_of_ne_nil _ nonzero
  obtain ⟨q,hq,apart,_⟩ := another_row dense seed hr
  have different := different_factor linear hq hr apart
  have inQ : Join.rowFactor q ∈ ts := List.mem_map_of_mem hq
  have wide : ¬ allBinary ts = true := by
    intro good
    have size : (Join.rowFactor r).1.length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp good _ inR)
    rw [scope_size linear hr] at size
    omega
  have empty : ts.any (fun t => t.2.isEmpty) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨t,ht,isEmpty⟩ := List.any_eq_true.mp found
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    have hasLit : c ≠ [] := by
      intro nil
      have count := (linear.1 c hc).1
      rw [nil] at count
      contradiction
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ hasLit
    have true_ : c.eval (fun _ => l.2) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,rfl⟩
    obtain ⟨w,contains,_⟩ := (Join.row_factor_exact (linear.1 c hc).1.le _).mpr true_
    rw [List.isEmpty_iff.mp isEmpty] at contains
    exact List.not_mem_nil contains
  have many : ¬ ts.dedup.length ≤ 1 := by
    intro small
    have rr := List.mem_dedup.mpr inR
    have qq := List.mem_dedup.mpr inQ
    cases entries : ts.dedup with
    | nil => simp [entries] at rr
    | cons head tail =>
      cases tail with
      | nil =>
        have er : Join.rowFactor r = head := by simpa [entries] using rr
        have eq : Join.rowFactor q = head := by simpa [entries] using qq
        exact different (eq.trans er.symm)
      | cons t rest => simp [entries] at small
  unfold raw
  rw [ite_eq_left legal]
  change finish (run ts) = none
  rw [stable]
  simp [finish,wide,Join.finish,empty,many]

theorem dense_padding_decline (f : DenseLinearPadding.Fixed) (nonempty : f.1 ≠ []) :
    raw f.1 = none :=
  dense_linear_decline f.2.1 f.2.2.1 nonempty

namespace Stalled

open DenseLinearPadding (Fixed encFixed fixedSAT)

def stalledSAT : Set Fixed := {p | raw p.1 = none ∧ p.1.Satisfiable}

private def seed : CNF Nat := [[(0,true),(1,true),(2,true)]]

private theorem seed_linear : HornPair.LinearThree seed := by
  simp [HornPair.LinearThree,seed,DistinctSupports.support]

private def defaultSat : Fixed :=
  ⟨DenseLinearPadding.pad seed,DenseLinearPadding.pad_linear seed_linear,
    DenseLinearPadding.pad_dense seed,DenseLinearPadding.pad_both_signs seed⟩

private theorem defaultSat_nonempty : defaultSat.1 ≠ [] := by
  unfold defaultSat DenseLinearPadding.pad seed
  simp [CNF.relabel]

private theorem defaultSat_model : defaultSat.1.Satisfiable :=
  (DenseLinearPadding.pad_sat seed).mpr ⟨fun _ => true,by decide +kernel⟩

private def forceStalled (p : Fixed) : Fixed := if p.1.isEmpty then defaultSat else p

private theorem read_poly : ComputableInPolyTime (fun p : Fixed => p.1) encFixed encCNF := by
  obtain ⟨_,_,machine⟩ := (id' (encIn := encCNF)).exists_degree
  exact (machine.restrict _).computableInPolyTime

private theorem force_poly : ComputableInPolyTime forceStalled encFixed encFixed :=
  ((listIsEmpty' BatchBinary.encRow).comp read_poly).ite (const defaultSat) id'

theorem reduction : PolyTimeReducible encFixed encFixed fixedSAT stalledSAT := by
  refine ⟨forceStalled,force_poly,fun p => ?_⟩
  change p.1.Satisfiable ↔ raw (forceStalled p).1 = none ∧ (forceStalled p).1.Satisfiable
  by_cases empty : p.1.isEmpty = true
  · rw [forceStalled,ite_eq_left empty]
    have model : p.1.Satisfiable := ⟨fun _ => false,by rw [List.isEmpty_iff.mp empty]; rfl⟩
    exact iff_of_true model ⟨dense_padding_decline defaultSat defaultSat_nonempty,defaultSat_model⟩
  · rw [forceStalled,ite_eq_right empty]
    have nonempty : p.1 ≠ [] := fun h => empty (List.isEmpty_iff.mpr h)
    exact (and_iff_right (dense_padding_decline p nonempty)).symm

private def contradictionCNF : CNF Nat := [[(0,true)],[(0,false)]]

private theorem contradiction_unsat : ¬ contradictionCNF.Satisfiable := by
  rintro ⟨a,model⟩
  cases bit : a 0 <;> simp [contradictionCNF,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit] at model

private def toThree (p : Fixed) : CNF Nat := if (raw p.1).isSome then contradictionCNF else p.1

theorem stalled_complete : NPComplete encFixed stalledSAT := by
  have toThree_poly : ComputableInPolyTime toThree encFixed encCNF :=
    (optionIsSome (raw_poly.comp read_poly)).ite (const contradictionCNF) read_poly
  have back : PolyTimeReducible encFixed encCNF stalledSAT ThreeSAT := by
    refine ⟨toThree,toThree_poly,fun p => ?_⟩
    change raw p.1 = none ∧ p.1.Satisfiable ↔
      (∀ c ∈ toThree p,c.length ≤ 3) ∧ (toThree p).Satisfiable
    cases h : raw p.1 with
    | none =>
      simpa only [toThree,h,Option.isSome_none,Bool.false_eq_true,ite_false,true_and] using
        (and_iff_right (fun c hc => (p.2.1.1 c hc).1.le)).symm
    | some b =>
      simp [toThree,h,contradiction_unsat]
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,DenseLinearPadding.fixed_complete.2.trans reduction⟩

end Stalled

#print axioms dense_linear_fixed
#print axioms dense_padding_decline
#print axioms Stalled.stalled_complete

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel
