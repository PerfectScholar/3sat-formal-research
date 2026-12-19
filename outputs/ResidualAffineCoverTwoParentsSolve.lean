import ResidualAffineCoverTwoParents

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoParents

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials SAT blocked mem_blocked support strict_partial_cover bottom strip strip_sublist)
open AffineClauseVolume (Covered Bits worlds extend mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage (mass mass_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (covered_append)

set_option maxRecDepth 15000
set_option maxHeartbeats 5300000

def left (t : Transfer) : Equations := t.1 ++ t.2.1

def right (t : Transfer) : Equations := t.1 ++ t.2.2

def joint (t : Transfer) : Equations := left t ++ t.2.2

def delta (k : Nat) (f : Equations) (t : Transfer) : Nat :=
  mass k (f,t.1) + mass k (f,joint t) -
    (mass k (f,left t) + mass k (f,right t))

def total (k : Nat) (f : Equations) (trail : Trail) : Nat := (trail.map (delta k f)).sum

def budget (q : Query) : Nat := 3 * (q.2.flatten.length + 1)

noncomputable def portion (s : Finset Nat) (f : Equations) (t : Transfer) : Finset (Bits s) := by
  classical
  exact worlds s (t.1 ++ f) \ (worlds s (left t ++ f) ∪ worlds s (right t ++ f))

private theorem mem_portion {s : Finset Nat} {f : Equations} {t : Transfer} {a : Bits s} :
    a ∈ portion s f t ↔
      f.Holds (extend s a) ∧ t.1.Holds (extend s a) ∧
        ¬ t.2.1.Holds (extend s a) ∧ ¬ t.2.2.Holds (extend s a) := by
  classical
  simp only [portion,Finset.mem_sdiff,Finset.mem_union,mem_worlds,left,right,holds_append]
  tauto

private theorem bottom_never (a : Assignment) : ¬ bottom.Holds a := by
  simp [bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

private theorem split_child {ds : Denials} {d : Equations} (used : d ∈ ds) (a : Assignment) :
    (∃ e ∈ ds, e.Holds a) ↔ d.Holds a ∨ ∃ e ∈ strip ds d, e.Holds a := by
  constructor
  · rintro ⟨e,he,on⟩
    by_cases eq : e = d
    · exact .inl (eq ▸ on)
    · exact .inr ⟨e,List.mem_filter.mpr ⟨he,by simp [eq]⟩,on⟩
  · rintro (on | ⟨e,he,on⟩)
    · exact ⟨d,used,on⟩
    · exact ⟨e,(strip_sublist ..).subset he,on⟩

theorem remove_exact (s : Finset Nat) {q : Query} {t : Transfer} (choice : pick q = some t) :
    (blocked s q.1 q.2 = portion s q.1 t ∪ blocked s q.1 (strip q.2 t.1)) ∧
      Disjoint (portion s q.1 t) (blocked s q.1 (strip q.2 t.1)) := by
  classical
  obtain ⟨used,l,r,dominates⟩ := pick_spec choice
  have inside (p : Equations) (allowed : p = bottom ∨ p ∈ strip q.2 t.1)
      (a : Bits s) (f : q.1.Holds (extend s a)) (on : p.Holds (extend s a)) :
      a ∈ blocked s q.1 (strip q.2 t.1) := by
    rcases allowed with rfl | listed
    · exact (bottom_never _ on).elim
    · exact mem_blocked.mpr ⟨f,p,listed,on⟩
  refine ⟨?_,Finset.disjoint_left.mpr ?_⟩
  · ext a
    rw [Finset.mem_union,mem_blocked,split_child used]
    constructor
    · rintro ⟨base,child | later⟩
      · by_cases lo : t.2.1.Holds (extend s a)
        · exact .inr (inside _ l a base lo)
        · by_cases hi : t.2.2.Holds (extend s a)
          · exact .inr (inside _ r a base hi)
          · exact .inl (mem_portion.mpr ⟨base,child,lo,hi⟩)
      · exact .inr (mem_blocked.mpr ⟨base,later⟩)
    · rintro (local_ | later)
      · obtain ⟨base,here,_,_⟩ := mem_portion.mp local_
        exact ⟨base,.inl here⟩
      · obtain ⟨base,after⟩ := mem_blocked.mp later
        exact ⟨base,.inr after⟩
  · intro a head tail
    obtain ⟨base,child,noL,noR⟩ := mem_portion.mp head
    obtain ⟨_,d,hd,blockedBy⟩ := mem_blocked.mp tail
    exact (dominates d hd (extend s a) base child blockedBy).elim noL noR

private theorem cover_subset {s : Finset Nat} {f d p : Equations} :
    worlds s ((d ++ p) ++ f) ⊆ worlds s (d ++ f) := by
  intro a on
  simp only [mem_worlds,holds_append] at on ⊢
  exact ⟨on.1.1,on.2⟩

private theorem overlap_eq (s : Finset Nat) (f : Equations) (t : Transfer) :
    worlds s (left t ++ f) ∩ worlds s (right t ++ f) =
      worlds s (joint t ++ f) := by
  classical
  ext a
  simp only [Finset.mem_inter,mem_worlds,left,right,joint,holds_append]
  tauto

theorem delta_exact {s : Finset Nat} {f : Equations} {k : Nat} {t : Transfer}
    (base : Covered s f) (child : Covered s t.1) (l : Covered s t.2.1) (r : Covered s t.2.2)
    (fits : (joint t).length ≤ k) :
    delta k f t * (worlds s f).card = 2^k * (portion s f t).card := by
  classical
  have sum : t.1.length + t.2.1.length + t.2.2.length ≤ k := by
    simpa only [joint,left,List.length_append] using fits
  have d := mass_exact base child (show t.1.length ≤ k by omega)
  have lo := mass_exact base (covered_append child l)
    (show (left t).length ≤ k by simp only [left,List.length_append]; omega)
  have hi := mass_exact base (covered_append child r)
    (show (right t).length ≤ k by simp only [right,List.length_append]; omega)
  have andBoth := mass_exact base (covered_append (covered_append child l) r) fits
  have unionSub : worlds s (left t ++ f) ∪ worlds s (right t ++ f) ⊆ worlds s (t.1 ++ f) :=
    Finset.union_subset cover_subset cover_subset
  have cards := Finset.card_union_add_card_inter (worlds s (left t ++ f)) (worlds s (right t ++ f))
  rw [overlap_eq] at cards
  change mass k (f,left t) * (worlds s f).card = 2^k * (worlds s (left t ++ f)).card at lo
  change mass k (f,right t) * (worlds s f).card = 2^k * (worlds s (right t ++ f)).card at hi
  change mass k (f,joint t) * (worlds s f).card = 2^k * (worlds s (joint t ++ f)).card at andBoth
  rw [delta,Nat.sub_mul,Nat.add_mul,Nat.add_mul,d,lo,hi,andBoth,portion,
    Finset.card_sdiff_of_subset unionSub,Nat.mul_sub]
  have equal := congrArg (2^k * ·) cards
  simp only [Nat.mul_add] at equal
  omega

private theorem row_count {q : Query} {d : Equations} (h : d ∈ q.2) :
    d.length ≤ q.2.flatten.length := by
  obtain ⟨before,after,shape⟩ := List.append_of_mem h
  rw [shape,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
  omega

private theorem term_count {q : Query} {t : Transfer} (valid : Supported q.2 t) :
    (joint t).length ≤ budget q := by
  have d := row_count valid.1
  have cap (e : Equations) (h : e = bottom ∨ e ∈ q.2) : e.length ≤ q.2.flatten.length+1 := by
    rcases h with rfl | used
    · simp [bottom]
    · exact (row_count used).trans (Nat.le_succ _)
  have l := cap _ valid.2.1
  have r := cap _ valid.2.2
  simp only [joint,left,budget,List.length_append]
  omega

private theorem term_scope {q : Query} {s : Finset Nat}
    (uses : ∀ d ∈ q.2,Covered s d) {t : Transfer} (valid : Supported q.2 t) :
    Covered s t.1 ∧ Covered s t.2.1 ∧ Covered s t.2.2 := by
  have check (e : Equations) (h : e = bottom ∨ e ∈ q.2) : Covered s e := by
    rcases h with rfl | used
    · simp [bottom,Covered]
    · exact uses e used
  exact ⟨uses _ valid.1,check _ valid.2.1,check _ valid.2.2⟩

theorem rounds_mass {q : Query} {s : Finset Nat}
    (scope : Covered s q.1 ∧ ∀ d ∈ q.2,Covered s d) (n : Nat) :
    let st := (advance^[n]) (initial q)
    total (budget q) q.1 st.2 * (worlds s q.1).card +
        2^(budget q) * (blocked s q.1 st.1.2).card =
      2^(budget q) * (blocked s q.1 q.2).card := by
  classical
  induction n with
  | zero => simp [total,initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let st := (advance^[n]) (initial q)
    have inv := rounds_invariants q n
    have base : st.1.1 = q.1 := inv.1
    have remaining : st.1.2 ⊆ q.2 := inv.2.1.subset
    cases hit : pick st.1 with
    | none =>
      have idle : advance st = st := by simp [advance,hit]
      change total (budget q) q.1 (advance st).2 * _ + _ * (blocked s q.1 (advance st).1.2).card = _
      rwa [idle]
    | some t =>
      obtain ⟨d,l,r,_⟩ := pick_spec hit
      have ok : Supported q.2 t :=
        ⟨remaining d,l.imp id (fun hp => remaining ((strip_sublist ..).subset hp)),
          r.imp id (fun hp => remaining ((strip_sublist ..).subset hp))⟩
      obtain ⟨child,leftScope,rightScope⟩ := term_scope scope.2 ok
      have counted := delta_exact scope.1 child leftScope rightScope (term_count ok)
      obtain ⟨shape,apart⟩ := remove_exact s hit
      rw [base] at shape apart
      have split : (blocked s q.1 st.1.2).card =
          (portion s q.1 t).card + (blocked s q.1 (strip st.1.2 t.1)).card := by
        rw [shape,Finset.card_union_of_disjoint apart]
      have next : advance st = ((st.1.1,strip st.1.2 t.1),t :: st.2) := by simp [advance,hit]
      change total (budget q) q.1 (advance st).2 * _ + _ * (blocked s q.1 (advance st).1.2).card = _
      change total (budget q) q.1 st.2 * _ + _ * (blocked s q.1 st.1.2).card = _ at ih
      rw [next]
      simp only [total,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      rw [split,Nat.mul_add] at ih
      rw [counted]
      omega

private theorem supported_scope (q : Query) :
    Covered (support q) q.1 ∧ ∀ d ∈ q.2,Covered (support q) d := by
  constructor
  · intro e used v hv
    simpa [support] using (XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ used,hv⟩ :
      v ∈ XORSAT.labels (q.2.flatten ++ q.1))
  · intro d hd e used v hv
    have p := List.mem_append_left q.1 (List.mem_flatten.mpr ⟨d,hd,used⟩)
    simpa [support] using (XORSAT.mem_labels.mpr ⟨e,p,hv⟩ :
      v ∈ XORSAT.labels (q.2.flatten ++ q.1))

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    let st := sweep q
    if st.1.2.isEmpty then some (decide (total (budget q) q.1 st.2 < 2^(budget q))) else none
  else some false

theorem run_exact {q : Query} {out : Bool} (hit : run q = some out) :
    out = true ↔ SAT q := by
  by_cases live : XORSAT.solve q.1 = true
  · have nonempty := (nonempty_worlds (supported_scope q).1).mpr ((XORSAT.solve_eq_true_iff _).mp live)
    have positive : 0 < (worlds (support q) q.1).card := Finset.card_pos.mpr nonempty
    unfold run at hit
    simp only [live,ite_true] at hit
    split at hit
    · rename_i done
      have empty : (sweep q).1.2 = [] := List.isEmpty_iff.mp done
      have measured := rounds_mass (supported_scope q) q.2.length
      change total (budget q) q.1 (sweep q).2 * _ + _ *
          (blocked (support q) q.1 (sweep q).1.2).card = _ at measured
      have none : blocked (support q) q.1 [] = ∅ := by classical simp [blocked]
      simp only [empty,none,Finset.card_empty,Nat.mul_zero,add_zero] at measured
      rw [← Option.some.inj hit,decide_eq_true_eq,← strict_partial_cover]
      constructor
      · intro lt
        have balance := Nat.mul_lt_mul_of_pos_right lt positive
        rw [measured] at balance
        exact Nat.lt_of_mul_lt_mul_left balance
      · intro lt
        have balance := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2^(budget q) by positivity)
        rw [← measured] at balance
        exact Nat.lt_of_mul_lt_mul_right balance
    · contradiction
  · have eq : some false = some out := by simpa [run,live] using hit
    rw [← Option.some.inj eq]
    exact iff_of_false Bool.false_ne_true (fun ⟨a,base,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩))

#print axioms remove_exact
#print axioms delta_exact
#print axioms rounds_mass
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineCoverTwoParents
