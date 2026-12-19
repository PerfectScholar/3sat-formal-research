import ResidualThreeGuardMatchingBudgetPadding
import ResidualGuardedLayerBankBranchPortVetoStarLinearSkip

/-! A wire-filled star can still realize each assignment on its guard and one other name. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair
open StarConsequences.LinearBarrier (Taut)

set_option maxHeartbeats 850000

def AnchoredFree (f : CNF Nat) : Prop :=
  ∀ l : Literal Nat, ∀ pins : Finset Nat, pins.card ≤ 2 → l.1 ∈ pins →
    ∀ a : Nat → Bool, ∃ b : Nat → Bool, (VetoPair.Star.star f l).eval b = true ∧ ∀ v ∈ pins,b v = a v

private theorem spare_of_pair {pins : Finset Nat} {u v w : Nat}
    (small : pins.card ≤ 2) (guard : u ∈ pins) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    v ∉ pins ∨ w ∉ pins := by
  by_contra! both
  have sub : ({u,v,w} : Finset Nat) ⊆ pins := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact guard
    · exact both.1
    · exact both.2
  have large := Finset.card_le_card sub
  have new : u ∉ ({v,w} : Finset Nat) := by simp [uv,uw]
  rw [Finset.card_insert_of_notMem new,Finset.card_pair vw] at large
  omega

theorem pad_anchored_free (k : Nat) {f : CNF Nat} (linear : HornPair.LinearThree f) : AnchoredFree (pad k f) := by
  intro l pins few member a
  let source := f.relabel (home k)
  have linearSource : HornPair.LinearThree source := StarConsequences.LinearEncoding.relabel_linear linear (home_injective k)
  obtain ⟨seed,model,agree⟩ := Star.Linear.extends_pinned_star (Star.Linear.of_linear linearSource) l pins few member a
  let b (v : Nat) := if v ∈ pins then a v else if l.1 < floor k ∨ v < floor k then l.2 else seed v
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ h => by simp [b,h]⟩
  intro r h
  obtain ⟨base,contains⟩ := List.mem_filter.mp h
  have guardIn : l ∈ r := List.contains_iff_mem.mp contains
  have allowed := (List.mem_filter.mp base).1
  rcases row_view allowed with body | ⟨i,hi,x,hx,s,rfl⟩
  · have sourceUse : r ∈ VetoPair.Star.star source l := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨body,by simp [LocalBinary.isBinary,(linearSource.1 r body).1]⟩,contains⟩
    have farL := anchor_far (body_name body guardIn)
    have same : r.eval b = r.eval seed := Clause.eval_congr fun t ht => by
      have farT := anchor_far (body_name body ht)
      have no : ¬ (l.1 < floor k ∨ t.1 < floor k) := by omega
      by_cases fixed : t.1 ∈ pins
      · simpa only [b,fixed,ite_true] using (agree t.1 fixed).symm
      · simp only [b,fixed,no,ite_false]
    exact same.trans ((CNF.eval_eq_true_iff ..).mp model r sourceUse)
  · obtain ⟨sign,position⟩ := wire_names guardIn
    obtain ⟨smallL,smallR⟩ := hub_small hi
    have xFar := anchor_far hx
    have xL : x ≠ left i := by omega
    have xR : x ≠ right i := by omega
    have lr : left i ≠ right i := by unfold left right; omega
    have finish {v : Nat} (there : (v,s) ∈ wire i x s) (free : v ∉ pins)
        (h : l.1 < floor k ∨ v < floor k) : (wire i x s).eval b = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),there,by simp [b,free,h,sign]⟩
    rcases position with q | q | q
    · have seen : x ∈ pins := q ▸ member
      rcases spare_of_pair few seen xL xR lr with free | free
      · exact finish (by simp [wire]) free (Or.inr smallL)
      · exact finish (by simp [wire]) free (Or.inr smallR)
    · have lh : l.1 < floor k := q.symm ▸ smallL
      have seen : left i ∈ pins := q ▸ member
      rcases spare_of_pair few seen (Ne.symm xL) lr xR with free | free
      · exact finish (by simp [wire]) free (Or.inl lh)
      · exact finish (by simp [wire]) free (Or.inl lh)
    · have rh : l.1 < floor k := q.symm ▸ smallR
      have seen : right i ∈ pins := q ▸ member
      rcases spare_of_pair few seen (Ne.symm xR) (Ne.symm lr) xL with free | free
      · exact finish (by simp [wire]) free (Or.inl rh)
      · exact finish (by simp [wire]) free (Or.inl rh)

private theorem empty_base {f : CNF Nat} (lengths : ∀ r ∈ f,r.length = 3) : (LocalBinary.start f).1 = [] :=
  List.filter_eq_nil_iff.mpr (fun r hr => by simp [LocalBinary.isBinary,lengths r hr])

theorem rounds_taut_of_free {f : CNF Nat} (lengths : ∀ r ∈ f,r.length = 3)
    (free : AnchoredFree f) (n : Nat) : ∀ r ∈ Star.rounds (Star.setup f) n,Taut r := by
  induction n with
  | zero => exact fun _ no => (List.not_mem_nil no).elim
  | succ n ih =>
    intro r used
    have part := (Star.rounds_sublist (Star.setup f) n).subset
    have width (c : Clause Nat) (hc : c ∈ f) : c.length ≤ 3 := (lengths c hc).le
    simp only [Star.rounds,Function.iterate_succ_apply'] at used
    obtain ⟨catalogued,old | ⟨l,_,anchor,entails⟩⟩ := (Star.grow_mem width part r).mp used
    · exact ih r old
    · intro a
      have few : (support r).card ≤ 2 := by
        have small := ((StarConsequences.catalog_mem f r).mp catalogued).1
        exact (List.toFinset_card_le (r.map Prod.fst)).trans (by simpa using small)
      have chosen : l.1 ∈ support r := by
        apply support_mem.mpr
        exact ⟨l,by rcases anchor with rfl | ⟨_,rfl⟩ <;> exact List.mem_cons_self,rfl⟩
      obtain ⟨b,ok,agree⟩ := free l (support r) few chosen a
      have core : ((LocalBinary.start f).1 ++ Star.rounds (Star.setup f) n : CNF Nat).eval b = true := by
        rw [empty_base lengths,List.nil_append]
        exact (CNF.eval_eq_true_iff ..).mpr fun c hc => ih c hc b
      have equal : r.eval b = r.eval a :=
        Clause.eval_congr (fun t ht => agree t.1 (support_mem.mpr ⟨t,ht,rfl⟩))
      exact equal.symm.trans (entails b core ok)

theorem star_none_of_free {f : CNF Nat} (exactThree : ∀ r ∈ f,r.length = 3 ∧ (support r).card = 3)
    (nonempty : f ≠ []) (free : AnchoredFree f) : Star.solve f = none := by
  let k := Star.closure f
  have lengths (r : Clause Nat) (hr : r ∈ f) : r.length = 3 := (exactThree r hr).1
  have binary : LocalBinary.Binary k := fun r hr =>
    ((StarConsequences.catalog_mem f r).mp ((Star.rounds_sublist (Star.setup f) _).subset hr)).1
  have taut (a : Nat → Bool) : k.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => rounds_taut_of_free lengths free _ r hr a)
  have initial : LocalBinary.start (f ++ k) = (k,f) := by
    have dropOrig : f.filter LocalBinary.isBinary = [] := empty_base lengths
    have keepOrig : f.filter (fun r => !LocalBinary.isBinary r) = f :=
      List.filter_eq_self.mpr (fun r h => by simp [LocalBinary.isBinary,lengths r h])
    have keepShort : k.filter LocalBinary.isBinary = k :=
      List.filter_eq_self.mpr (fun r h => by simp [LocalBinary.isBinary,binary r h])
    have dropShort : k.filter (fun r => !LocalBinary.isBinary r) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by simp [LocalBinary.isBinary,binary r h])
    simp only [LocalBinary.start,List.filter_append,dropOrig,keepOrig,keepShort,dropShort,List.nil_append,List.append_nil]
  have fixed : LocalBinary.Fixed (k,f) := by
    intro r hr
    obtain ⟨length,names⟩ := exactThree r hr
    exact LocalBinary.tryRow_none_of_free (background := fun _ => True) binary
      (fun a _ => taut a) length names (fun a => ⟨a,trivial,fun _ _ => rfl⟩)
  have final : LocalBinary.saturate (f ++ k) = (k,f) := by
    unfold LocalBinary.saturate
    rw [initial,Function.iterate_fixed (LocalBinary.sweep_of_fixed fixed)]
  have width : StarConsequences.widthCheck f = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (lengths r hr).le
  have live : TwoSAT.solve (Discovered.base f ++ k) = true := by
    change TwoSAT.solve ((LocalBinary.start f).1 ++ k) = true
    rw [empty_base lengths,List.nil_append]
    exact (TwoSAT.solve_eq_true_iff _).mpr ⟨binary,fun _ => false,taut _⟩
  change (if StarConsequences.widthCheck f then StarConsequences.finish f k else none) = none
  simp [width,StarConsequences.finish,live,LocalBinary.tryBinary,final,LocalBinary.finishBinary,nonempty]

theorem pad_star_none (k : Nat) {f : CNF Nat} (linear : HornPair.LinearThree f) : Star.solve (pad k f) = none :=
  star_none_of_free (pad_shape linear)
    (List.ne_nil_of_mem (wire_mem (Nat.zero_lt_succ _) (spare_anchor f (Nat.zero_lt_succ _)) true))
    (pad_anchored_free k linear)

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding
