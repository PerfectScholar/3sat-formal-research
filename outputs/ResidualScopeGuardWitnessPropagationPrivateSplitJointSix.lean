import ResidualScopeGuardWitnessPropagationPrivateSplitJointShort

/-! Above the five-name threshold, a free ternary row can only see unit demands. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six

open Cslib.Logic.PL
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Agrees Mixed degree)
open DistinctSupports (support support_mem)
open scoped BigOperators

set_option maxHeartbeats 1200000

def Trigger (f : CNF Nat) (s : Finset Nat) (a : Nat → Bool) (l : Literal Nat) : Prop :=
  ∃ r ∈ f, l ∈ r ∧ l.1 ∉ s ∧ ∀ q ∈ r, q ≠ l → q.1 ∈ s ∧ a q.1 ≠ q.2

def NoStar (f : CNF Nat) (s : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ r ∈ f, ∃ l ∈ r, ¬ Trigger f s a l.negate

private theorem noStar_mono {f g : CNF Nat} {s : Finset Nat} {a : Nat → Bool} (sub : g ⊆ f)
    (safe : NoStar f s a) : NoStar g s a := by
  intro r hr
  obtain ⟨l,used,no⟩ := safe r (sub hr)
  refine ⟨l,used,?_⟩
  rintro ⟨q,hq,t⟩
  exact no ⟨q,sub hq,t⟩

private theorem trigger_holds {f : CNF Nat} {s : Finset Nat} {a b : Nat → Bool} {l : Literal Nat}
    (t : Trigger f s a l) (same : Agrees s a b) (model : f.eval b = true) : b l.1 = l.2 := by
  obtain ⟨r,hr,_,_,why⟩ := t
  obtain ⟨q,hq,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  by_cases eq : q = l
  · simpa [eq] using yes
  · obtain ⟨on,wrong⟩ := why q hq eq
    exact (wrong ((same q.1 on).symm.trans yes)).elim

private theorem opposite {v : Nat} {a : Nat → Bool} {s : Bool} (no : a v ≠ s) : a v = !s := by
  cases s <;> cases h : a v <;> simp_all

theorem no_leaf_free_count {es : Hypergraph} {s : Finset Nat} (uniform : ThreeUniform es)
    (expand : 2*es.card+1 ≤ (es.biUnion id).card)
    (noLeaf : ¬ ∃ e ∈ es, ∃ v ∈ e, v ∉ s ∧ degree es v = 1) :
    ((es.biUnion id) \ s).card + 1 ≤ es.card := by
  let vs := es.biUnion id
  let free := vs \ s
  let pinned := vs ∩ s
  have atLeast := NAE.boundary_count_without_leaf es s uniform expand noLeaf
  have twice : 2*free.card ≤ ∑ v ∈ free, degree es v := by
    have lower (v : Nat) (hv : v ∈ free) : 2 ≤ degree es v := by
      obtain ⟨present,unset⟩ := Finset.mem_sdiff.mp hv
      have pos := NAE.degree_positive present
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp present
      have notOne : degree es v ≠ 1 := fun eq => noLeaf ⟨e,he,v,hv,unset,eq⟩
      omega
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := free) lower
  have once : pinned.card ≤ ∑ v ∈ pinned, degree es v := by
    simpa using Finset.sum_le_sum (s := pinned) (fun v hv => NAE.degree_positive (Finset.mem_inter.mp hv).1)
  have complement : vs \ pinned = free := by
    ext v
    simp only [pinned,free,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have sum := Finset.sum_sdiff (f := degree es) (show pinned ⊆ vs from Finset.inter_subset_left)
  rw [complement,NAE.degree_total es uniform] at sum
  change es.card+2 ≤ pinned.card at atLeast
  change free.card+1 ≤ es.card
  omega

theorem other_support_at_most_one {es : Hypergraph} {e q s : Finset Nat} (uniform : ThreeUniform es)
    (expands : LargeUnions es es.card) (he : e ∈ es) (hq : q ∈ es) (different : e ≠ q)
    (noLeaf : ¬ ∃ r ∈ es, ∃ v ∈ r, v ∉ s ∧ degree es v = 1)
    (six : s.card ≤ 6) (center : Disjoint e s) : (q \ s).card ≤ 1 := by
  have expand := expands es (fun _ h => h) ⟨e,he⟩ le_rfl
  have pins := NAE.boundary_count_without_leaf es s uniform expand noLeaf
  have atMost := Finset.card_le_card (show (es.biUnion id) ∩ s ⊆ s from Finset.inter_subset_right)
  have free := no_leaf_free_count uniform expand noLeaf
  have seen (t : Finset Nat) (ht : t ∈ es) : t ⊆ es.biUnion id := fun _ hv => Finset.mem_biUnion.mpr ⟨t,ht,hv⟩
  have contains : e ⊆ (es.biUnion id) \ s := by
    intro v used
    exact Finset.mem_sdiff.mpr ⟨seen e he used,Finset.disjoint_left.mp center used⟩
  have exactFree : (es.biUnion id) \ s = e := (Finset.eq_of_subset_of_card_le contains (by rw [uniform e he]; omega)).symm
  have inCenter : q \ s ⊆ e ∩ q := by
    intro v hv
    obtain ⟨inQ,off⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_inter.mpr ⟨exactFree ▸ Finset.mem_sdiff.mpr ⟨seen q hq inQ,off⟩,inQ⟩
  have two : 2 ≤ es.card := Finset.one_lt_card.mpr ⟨e,he,q,hq,different⟩
  exact (Finset.card_le_card inCenter).trans
    (NAE.overlap_small uniform (fun t sub live small => expands t sub live (small.trans two)) he hq different)

private theorem repair_center {f : CNF Nat} {es : Hypergraph} {s : Finset Nat} {a b : Nat → Bool} {r : Clause Nat}
    (cover : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es es.card)
    (noLeaf : ¬ ∃ e ∈ es, ∃ v ∈ e, v ∉ s ∧ degree es v = 1) (six : s.card ≤ 6)
    (agree : Agrees s a b) (short : (Short.shortSource f s 2).eval b = true)
    (stars : NoStar f s a) (used : r ∈ f) (miss : r.eval b ≠ true) :
    ∃ c, Agrees s a c ∧ f.eval c = true := by
  have center := (cover r used).1
  have three := uniform _ center
  have wide : ¬ (support r \ s).card ≤ 2 := fun small =>
    miss ((CNF.eval_eq_true_iff ..).mp short r (Short.mem_shortSource.mpr ⟨used,small⟩))
  have other : Disjoint (support r) s := by
    rw [Finset.disjoint_iff_inter_eq_empty,← Finset.card_eq_zero]
    have split := Finset.card_sdiff_add_card_inter (support r) s
    omega
  obtain ⟨l,hl,unforced⟩ := stars r used
  have onCenter : l.1 ∈ support r := support_mem.mpr ⟨l,hl,rfl⟩
  have unset : l.1 ∉ s := Finset.disjoint_left.mp other onCenter
  let c := Function.update b l.1 l.2
  have agrees : Agrees s a c := by
    intro x hx
    have ne : x ≠ l.1 := fun h => unset (h ▸ hx)
    exact (Function.update_of_ne ne ..).trans (agree x hx)
  have failed {m : Literal Nat} (hm : m ∈ r) : b m.1 ≠ m.2 := fun v =>
    miss ((Clause.eval_eq_true_iff ..).mpr ⟨m,hm,v⟩)
  have mixed : Mixed (support r) c := by
    obtain ⟨x,hx,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({l.1} : Finset Nat).card < (support r).card by simp [three])
    have ne : x ≠ l.1 := by simpa using off
    obtain ⟨m,hm,eq⟩ := support_mem.mp hx
    obtain ⟨sign,all⟩ := (cover r used).2
    have sameSign : m.2 = l.2 := (all m hm).trans (all l hl).symm
    have oppositeBit : c x = !l.2 := by
      change Function.update b l.1 l.2 x = _
      rw [Function.update_of_ne ne,← eq,← sameSign]
      exact opposite (failed hm)
    have updated : c l.1 = l.2 := Function.update_self ..
    cases signed : l.2
    · exact ⟨x,hx,l.1,onCenter,by simpa [signed] using oppositeBit,updated.trans signed⟩
    · exact ⟨l.1,onCenter,x,hx,updated.trans signed,by simpa [signed] using oppositeBit⟩
  refine ⟨c,agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q hq
  by_cases eq : support q = support r
  · exact mixed_model (eq.symm ▸ mixed) (cover q hq).2
  · have one := other_support_at_most_one uniform expands center (cover q hq).1 (Ne.symm eq) noLeaf six other
    have old := (CNF.eval_eq_true_iff ..).mp short q (Short.mem_shortSource.mpr ⟨hq,one.trans (by decide)⟩)
    by_contra! fail
    have falseLit (m : Literal Nat) (hm : m ∈ q) : c m.1 ≠ m.2 := fun bit =>
      fail ((Clause.eval_eq_true_iff ..).mpr ⟨m,hm,bit⟩)
    obtain ⟨m,hm,bit⟩ := (Clause.eval_eq_true_iff ..).mp old
    have name : m.1 = l.1 := by
      by_contra ne
      exact falseLit m hm ((Function.update_of_ne ne ..).trans bit)
    have sign : m.2 = l.negate.2 := by
      have denied := opposite (failed hl)
      change m.2 = !l.2
      exact bit.symm.trans ((congrArg b name).trans denied)
    have literal : m = l.negate := Prod.ext name sign
    have onlyName : support q \ s = {l.1} := by
      apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ?_) ?_).symm
      · exact Finset.mem_sdiff.mpr ⟨support_mem.mpr ⟨m,hm,name⟩,unset⟩
      · simpa using one
    apply unforced
    refine ⟨q,hq,literal ▸ hm,unset,?_⟩
    intro z hz different
    obtain ⟨same,all⟩ := (cover q hq).2
    have apart : z.1 ≠ l.1 := fun sameName => different (Prod.ext sameName ((all z hz).trans ((all m hm).symm.trans sign)))
    have pinned : z.1 ∈ s := by
      by_contra off
      have inside := Finset.mem_sdiff.mpr ⟨support_mem.mpr ⟨z,hz,rfl⟩,off⟩
      rw [onlyName] at inside
      exact apart (Finset.mem_singleton.mp inside)
    exact ⟨pinned,fun yes => falseLit z hz ((agrees z.1 pinned).trans yes)⟩

theorem projection_six {g : CNF Nat} {es : Hypergraph} {cap : Nat} (covers : Covers g es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (small : (patch g).card ≤ cap)
    (s : Finset Nat) (a : Nat → Bool) (six : s.card ≤ 6) :
    ((∃ b, Agrees s a b ∧ (Short.shortSource g s 2).eval b = true) ∧ NoStar g s a) ↔
      ∃ b, Agrees s a b ∧ g.eval b = true := by
  constructor
  · rintro ⟨model,stars⟩
    have localExact (q : Hypergraph) (sub : q ⊆ es) (size : q.card ≤ cap) (f : CNF Nat) (cover : Covers f q)
        (short : ∃ b, Agrees s a b ∧ (Short.shortSource f s 2).eval b = true) (safe : NoStar f s a) :
        ∃ b, Agrees s a b ∧ f.eval b = true := by
      induction q using Finset.strongInduction generalizing f with
      | H q ih =>
        have localUniform : ThreeUniform q := fun e he => uniform e (sub he)
        by_cases leaf : ∃ e ∈ q, ∃ v ∈ e, v ∉ s ∧ degree q v = 1
        · obtain ⟨e,he,v,used,unset,single⟩ := leaf
          let rest := f.filter fun r => decide (support r ≠ e)
          have kept : rest ⊆ f := fun _ hr => (List.mem_filter.mp hr).1
          have coverRest : Covers rest (q.erase e) := by
            intro r hr
            obtain ⟨source,other⟩ := List.mem_filter.mp hr
            exact ⟨Finset.mem_erase.mpr ⟨of_decide_eq_true other,(cover r source).1⟩,(cover r source).2⟩
          obtain ⟨b,agree,old⟩ := short
          have shortRest : (Short.shortSource rest s 2).eval b = true := (CNF.eval_eq_true_iff ..).mpr (by
            intro r hr
            obtain ⟨source,width⟩ := Short.mem_shortSource.mp hr
            exact (CNF.eval_eq_true_iff ..).mp old r (Short.mem_shortSource.mpr ⟨kept source,width⟩))
          exact Short.extend_after_leaf cover localUniform he used unset single
            (ih (q.erase e) (Finset.erase_ssubset he) ((Finset.erase_subset ..).trans sub)
              ((Finset.card_le_card (Finset.erase_subset ..)).trans size) rest coverRest ⟨b,agree,shortRest⟩ (noStar_mono kept safe))
        · obtain ⟨b,agree,old⟩ := short
          by_cases done : f.eval b = true
          · exact ⟨b,agree,done⟩
          · rw [CNF.eval_eq_true_iff] at done
            push Not at done
            obtain ⟨r,used,miss⟩ := done
            exact repair_center cover localUniform (fun t ht live n => expands t (ht.trans sub) live (n.trans size))
              leaf six agree old safe used (by simp [miss])
    have into : patch g ⊆ es := by
      intro e used
      obtain ⟨r,hr,rfl⟩ := mem_patch.mp used
      exact (covers r hr).1
    exact localExact (patch g) into small g
      (fun r hr => ⟨mem_patch.mpr ⟨r,hr,rfl⟩,(covers r hr).2⟩) model stars
  · rintro ⟨b,agree,yes⟩
    refine ⟨⟨b,agree,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (Short.mem_shortSource.mp hr).1⟩,?_⟩
    intro r used
    obtain ⟨l,hl,positive⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
    refine ⟨l,hl,fun t => ?_⟩
    have negative := trigger_holds t agree yes
    obtain ⟨name,sign⟩ := l
    cases sign <;> simp [Std.Sat.Literal.negate,positive] at negative

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six
