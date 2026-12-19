import ResidualScopeGuardWitnessPropagationPrivateSplitJointCheck
import ResidualNAEBinaryBarrier

/-! Free-leaf removal bounds the width needed to test a pinned expanding patch. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Short

open Cslib.Logic.PL
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Agrees Mixed degree)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 1050000

def shortSource (g : CNF Nat) (s : Finset Nat) (w : Nat) : CNF Nat :=
  g.filter fun r => decide ((support r \ s).card ≤ w)

theorem mem_shortSource {g : CNF Nat} {s : Finset Nat} {w : Nat} {r : Clause Nat} :
    r ∈ shortSource g s w ↔ r ∈ g ∧ (support r \ s).card ≤ w := by
  simp [shortSource]

private theorem other_support {es : Hypergraph} {e : Finset Nat} {v : Nat} (he : e ∈ es) (hv : v ∈ e)
    (more : degree es v ≠ 1) : ∃ q ∈ es.erase e, v ∈ q := by
  by_contra! none
  have unique : es.filter (fun q => v ∈ q) = {e} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_singleton]
    refine ⟨fun h => ?_,fun eq => eq.symm ▸ ⟨he,hv⟩⟩
    by_contra distinct
    exact none q (Finset.mem_erase.mpr ⟨distinct,h.1⟩) h.2
  exact more (by simp [degree,unique])

theorem no_leaf_width {es : Hypergraph} {s e : Finset Nat} {w : Nat}
    (uniform : ThreeUniform es) (expands : LargeUnions es es.card) (he : e ∈ es)
    (noLeaf : ¬ ∃ q ∈ es, ∃ v ∈ q, v ∉ s ∧ degree es v = 1) (budget : s.card ≤ w+3) :
    (e \ s).card ≤ w := by
  have live : es.Nonempty := ⟨e,he⟩
  have count := NAE.boundary_count_without_leaf es s uniform (expands es (fun _ h => h) live le_rfl) noLeaf
  have pins : ((es.biUnion id) ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  have other : e \ s ⊆ (es.erase e).biUnion (fun q => e ∩ q) := by
    intro v hv
    obtain ⟨edge,unset⟩ := Finset.mem_sdiff.mp hv
    have more : degree es v ≠ 1 := fun one => noLeaf ⟨e,he,v,edge,unset,one⟩
    obtain ⟨q,hq,also⟩ := other_support he edge more
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_inter.mpr ⟨edge,also⟩⟩
  have bounded (q : Finset Nat) (hq : q ∈ es.erase e) : (e ∩ q).card ≤ 1 := by
    obtain ⟨apart,used⟩ := Finset.mem_erase.mp hq
    have two : (2 : Nat) ≤ es.card := by
      exact Finset.one_lt_card.mpr ⟨e,he,q,used,apart.symm⟩
    exact NAE.overlap_small uniform (fun t sub live cap => expands t sub live (cap.trans two)) he used apart.symm
  have size := (Finset.card_le_card other).trans (Finset.card_biUnion_le_card_mul _ _ 1 bounded)
  rw [Nat.mul_one,Finset.card_erase_of_mem he] at size
  have positive := Finset.card_pos.mpr live
  omega

theorem extend_after_leaf_of_two {f : CNF Nat} {es : Hypergraph} {e s : Finset Nat} {v : Nat} {a : Nat → Bool}
    (cover : Covers f es) (width : 2 ≤ e.card) (he : e ∈ es) (used : v ∈ e) (unset : v ∉ s)
    (single : degree es v = 1)
    (model : ∃ b, Agrees s a b ∧ CNF.eval b (f.filter fun r => decide (support r ≠ e)) = true) :
    ∃ b, Agrees s a b ∧ f.eval b = true := by
  obtain ⟨c,same,rest⟩ := model
  obtain ⟨bit,mixed⟩ := NAE.mixed_at_private_name (a := c) width used
  refine ⟨Function.update c v bit,fun x hx => ?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  · have ne : x ≠ v := fun eq => unset (eq ▸ hx)
    rw [Function.update_of_ne ne,same x hx]
  · intro r hr
    by_cases eq : support r = e
    · exact mixed_model (eq.symm ▸ mixed) (cover r hr).2
    · have retained : r ∈ f.filter (fun r => decide (support r ≠ e)) := List.mem_filter.mpr ⟨hr,decide_eq_true eq⟩
      have off : v ∉ support r := NAE.leaf_occurs_once he used single _ (Finset.mem_erase.mpr ⟨eq,(cover r hr).1⟩)
      obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp rest r retained)
      have ne : l.1 ≠ v := fun same => off (support_mem.mpr ⟨l,hl,same⟩)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Function.update_of_ne ne ..).trans sign⟩

theorem extend_after_leaf {f : CNF Nat} {es : Hypergraph} {e s : Finset Nat} {v : Nat} {a : Nat → Bool}
    (cover : Covers f es) (uniform : ThreeUniform es) (he : e ∈ es) (used : v ∈ e) (unset : v ∉ s)
    (single : degree es v = 1)
    (model : ∃ b, Agrees s a b ∧ CNF.eval b (f.filter fun r => decide (support r ≠ e)) = true) :
    ∃ b, Agrees s a b ∧ f.eval b = true :=
  extend_after_leaf_of_two cover (by rw [uniform e he]; decide) he used unset single model

theorem projection_short {g : CNF Nat} {es : Hypergraph} {cap w : Nat} (covers : Covers g es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (small : (patch g).card ≤ cap)
    (s : Finset Nat) (a : Nat → Bool) (budget : s.card ≤ w+3) :
    (∃ b, Agrees s a b ∧ (shortSource g s w).eval b = true) ↔ ∃ b, Agrees s a b ∧ g.eval b = true := by
  refine ⟨?_,?_⟩
  · intro h
    have localExact (q : Hypergraph) (sub : q ⊆ es) (size : q.card ≤ cap) (f : CNF Nat) (cover : Covers f q)
        (model : ∃ b, Agrees s a b ∧ (shortSource f s w).eval b = true) : ∃ b, Agrees s a b ∧ f.eval b = true := by
      induction q using Finset.strongInduction generalizing f with
      | H q ih =>
        have localUniform : ThreeUniform q := fun e he => uniform e (sub he)
        have localExpansion : LargeUnions q q.card := fun t ht alive n => expands t (ht.trans sub) alive (n.trans size)
        by_cases leaf : ∃ e ∈ q, ∃ v ∈ e, v ∉ s ∧ degree q v = 1
        · obtain ⟨e,he,v,used,unset,single⟩ := leaf
          let rest := f.filter fun r => decide (support r ≠ e)
          have coverRest : Covers rest (q.erase e) := by
            intro r hr
            obtain ⟨source,other⟩ := List.mem_filter.mp hr
            exact ⟨Finset.mem_erase.mpr ⟨of_decide_eq_true other,(cover r source).1⟩,(cover r source).2⟩
          obtain ⟨b,agree,old⟩ := model
          have kept : (shortSource rest s w).eval b = true := (CNF.eval_eq_true_iff ..).mpr (by
            intro r hr
            obtain ⟨source,width⟩ := mem_shortSource.mp hr
            exact (CNF.eval_eq_true_iff ..).mp old r (mem_shortSource.mpr ⟨(List.mem_filter.mp source).1,width⟩))
          exact extend_after_leaf cover localUniform he used unset single
            (ih (q.erase e) (Finset.erase_ssubset he) ((Finset.erase_subset ..).trans sub)
              ((Finset.card_le_card (Finset.erase_subset ..)).trans size) rest coverRest ⟨b,agree,kept⟩)
        · obtain ⟨b,agree,yes⟩ := model
          exact ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r
            (mem_shortSource.mpr ⟨hr,no_leaf_width localUniform localExpansion (cover r hr).1 leaf budget⟩)⟩
    have into : patch g ⊆ es := by
      intro e used
      obtain ⟨r,hr,rfl⟩ := mem_patch.mp used
      exact (covers r hr).1
    exact localExact (patch g) into small g
      (fun r hr => ⟨mem_patch.mpr ⟨r,hr,rfl⟩,(covers r hr).2⟩) h
  · rintro ⟨b,agree,yes⟩
    exact ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (mem_shortSource.mp hr).1⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Short
