import ResidualScopeGuardWitnessPropagationPrivateSplitJointSix

/-! Limit the number of fully unpinned supports that can survive free-leaf removal. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups

open Cslib.Logic.PL
open NAE (Hypergraph ThreeUniform LargeUnions Agrees degree)
open DistinctSupports (support)

set_option maxHeartbeats 1100000

def openGroups (es : Hypergraph) (s : Finset Nat) : Hypergraph := es.filter fun e => Disjoint e s

theorem openGroups_bound {es : Hypergraph} {s : Finset Nat} {k : Nat} (uniform : ThreeUniform es)
    (expands : LargeUnions es es.card) (closed : ¬ ∃ e ∈ es, ∃ v ∈ e, v ∉ s ∧ degree es v = 1)
    (scope : s.card ≤ 2*k+5) : (openGroups es s).card ≤ k := by
  by_cases empty : (openGroups es s).Nonempty
  · have subset : openGroups es s ⊆ es := Finset.filter_subset ..
    have pos : es.Nonempty := empty.mono subset
    have expanded := expands es (fun _ h => h) pos le_rfl
    have boundary := NAE.boundary_count_without_leaf es s uniform expanded closed
    have pinned := Finset.card_le_card (show (es.biUnion id) ∩ s ⊆ s from Finset.inter_subset_right)
    have free := Six.no_leaf_free_count uniform expanded closed
    have union : (openGroups es s).biUnion id ⊆ (es.biUnion id) \ s := by
      intro v hv
      obtain ⟨e,he,used⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨old,off⟩ := Finset.mem_filter.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e,old,used⟩,Finset.disjoint_left.mp off used⟩
    have count := (expands _ subset empty (Finset.card_le_card subset)).trans (Finset.card_le_card union)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]
    exact Nat.zero_le _

def Tests (k : Nat) (f : CNF Nat) (s : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ t : Hypergraph, t ⊆ patch f → t.card ≤ k →
    ∃ b, Agrees s a b ∧ (Short.shortSource f s 2).eval b = true ∧ (rowsOn f t).eval b = true

private theorem tests_mono {k : Nat} {f g : CNF Nat} {s : Finset Nat} {a : Nat → Bool} (sub : g ⊆ f)
    (valid : Tests k f s a) : Tests k g s a := by
  intro t inside small
  obtain ⟨b,same,short,rows⟩ := valid t (inside.trans (patch_mono sub)) small
  refine ⟨b,same,(CNF.eval_eq_true_iff ..).mpr ?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  · intro r used
    obtain ⟨old,shorter⟩ := Short.mem_shortSource.mp used
    exact (CNF.eval_eq_true_iff ..).mp short r (Short.mem_shortSource.mpr ⟨sub old,shorter⟩)
  · intro r used
    obtain ⟨old,selected⟩ := rowsOn_mem.mp used
    exact (CNF.eval_eq_true_iff ..).mp rows r (rowsOn_mem.mpr ⟨sub old,selected⟩)

theorem projection_groups {g : CNF Nat} {es : Hypergraph} {cap k : Nat} (cover : Covers g es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (bounded : (patch g).card ≤ cap)
    (s : Finset Nat) (a : Nat → Bool) (scope : s.card ≤ 2*k+5) :
    Tests k g s a ↔ ∃ b, Agrees s a b ∧ g.eval b = true := by
  constructor
  · intro tests
    have localExact (q : Hypergraph) (sub : q ⊆ es) (size : q.card ≤ cap) (f : CNF Nat)
        (covered : Covers f q) (actual : patch f = q) (valid : Tests k f s a) :
        ∃ b, Agrees s a b ∧ f.eval b = true := by
      induction q using Finset.strongInduction generalizing f with
      | H q ih =>
        have localUniform : ThreeUniform q := fun e he => uniform e (sub he)
        by_cases leaf : ∃ e ∈ q, ∃ v ∈ e, v ∉ s ∧ degree q v = 1
        · obtain ⟨e,he,v,hv,unset,one⟩ := leaf
          let rest := f.filter fun r => decide (support r ≠ e)
          have kept : rest ⊆ f := fun _ hr => (List.mem_filter.mp hr).1
          have patchRest : patch rest = q.erase e := by
            ext t
            constructor
            · intro ht
              obtain ⟨r,hr,rfl⟩ := mem_patch.mp ht
              obtain ⟨old,away⟩ := List.mem_filter.mp hr
              exact Finset.mem_erase.mpr ⟨of_decide_eq_true away,(covered r old).1⟩
            · intro ht
              obtain ⟨away,active⟩ := Finset.mem_erase.mp ht
              obtain ⟨r,hr,rfl⟩ := mem_patch.mp (actual.symm ▸ active)
              exact mem_patch.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true away⟩,rfl⟩
          have coverRest : Covers rest (q.erase e) := fun r hr =>
            ⟨patchRest ▸ mem_patch.mpr ⟨r,hr,rfl⟩,(covered r (kept hr)).2⟩
          exact Short.extend_after_leaf covered localUniform he hv unset one
            (ih (q.erase e) (Finset.erase_ssubset he) ((Finset.erase_subset ..).trans sub)
              ((Finset.card_le_card (Finset.erase_subset ..)).trans size) rest coverRest patchRest (tests_mono kept valid))
        · let t := openGroups q s
          have localExpansion : LargeUnions q q.card := fun p hp live count => expands p (hp.trans sub) live (count.trans size)
          have small : t.card ≤ k := openGroups_bound localUniform localExpansion leaf scope
          have allowed : t ⊆ patch f := actual.symm ▸ Finset.filter_subset ..
          obtain ⟨b,agree,short,wide⟩ := valid t allowed small
          refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
          intro r used
          by_cases tight : (support r \ s).card ≤ 2
          · exact (CNF.eval_eq_true_iff ..).mp short r (Short.mem_shortSource.mpr ⟨used,tight⟩)
          · have width := localUniform _ (covered r used).1
            have off : Disjoint (support r) s := by
              rw [Finset.disjoint_iff_inter_eq_empty,← Finset.card_eq_zero]
              have split := Finset.card_sdiff_add_card_inter (support r) s
              omega
            exact (CNF.eval_eq_true_iff ..).mp wide r (rowsOn_mem.mpr ⟨used,Finset.mem_filter.mpr ⟨(covered r used).1,off⟩⟩)
    have into : patch g ⊆ es := by
      intro e used
      obtain ⟨r,hr,rfl⟩ := mem_patch.mp used
      exact (cover r hr).1
    exact localExact (patch g) into bounded g (fun r hr => ⟨mem_patch.mpr ⟨r,hr,rfl⟩,(cover r hr).2⟩) rfl tests
  · rintro ⟨b,agree,model⟩ t _ _
    exact ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (Short.mem_shortSource.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (rowsOn_mem.mp hr).1)⟩

def offers : Nat → CNF Nat → List (CNF Nat)
  | 0, _ => [[]]
  | k+1, f => [] :: f.flatMap fun r => (offers k f).map (r :: ·)

theorem offer_shape {k : Nat} {f select : CNF Nat} (used : select ∈ offers k f) : select ⊆ f ∧ select.length ≤ k := by
  induction k generalizing select with
  | zero => obtain rfl := List.mem_singleton.mp used; simp
  | succ k ih =>
    rcases List.mem_cons.mp used with rfl | listed
    · simp
    · obtain ⟨r,hr,tail⟩ := List.mem_flatMap.mp listed
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp tail
      obtain ⟨sub,n⟩ := ih hg
      exact ⟨fun c hc => (List.mem_cons.mp hc).elim (· ▸ hr) (fun h => sub h),Nat.succ_le_succ n⟩

private theorem patch_cons (r : Clause Nat) (g : CNF Nat) : patch (r :: g) = insert (support r) (patch g) := by
  simp [patch]

theorem offers_complete {k : Nat} {f : CNF Nat} {t : Hypergraph} (sub : t ⊆ patch f) (size : t.card ≤ k) :
    ∃ g ∈ offers k f, patch g = t := by
  induction k generalizing t with
  | zero =>
    have empty : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    exact ⟨[],by simp [offers],by simp [patch,empty]⟩
  | succ k ih =>
    by_cases live : t.Nonempty
    · obtain ⟨e,he⟩ := live
      obtain ⟨r,hr,same⟩ := mem_patch.mp (sub he)
      obtain ⟨g,used,tail⟩ := ih ((Finset.erase_subset ..).trans sub) (by rw [Finset.card_erase_of_mem he]; omega)
      refine ⟨r :: g,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem used⟩),?_⟩
      rw [patch_cons,tail,same,Finset.insert_erase he]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp live
      exact ⟨[],by simp [offers],by simp [patch,empty]⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
