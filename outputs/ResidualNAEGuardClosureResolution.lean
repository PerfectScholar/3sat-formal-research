import ResidualNAEGuardClosureNative
import ResidualThreeLiteralClosure

/-! The guarded NAE closure expands into resolution with at most three distinct literals. -/
namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution

open Cslib.Logic.PL
open NAEMotif (Lit neg sameRow)
open BoundedInputResolution (join without opposite)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1450000

private theorem neg_neg (l : Lit) : neg (neg l) = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

private theorem neg_ne (l : Lit) : neg l ≠ l := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [neg]

def Taut (r : Clause Nat) : Prop := ∃ l ∈ r,neg l ∈ r

/-! A width-three line may cover a target by subsumption. Tautological targets need no line. -/
def Covered (f : CNF Nat) (r : Clause Nat) : Prop :=
  Taut r ∨ ∃ c ∈ ThreeLiteralClosure.closure f,c ⊆ r

theorem covered_mono {f : CNF Nat} {r s : Clause Nat} (hit : Covered f r) (larger : r ⊆ s) :
    Covered f s := by
  rcases hit with ⟨l,pos,op⟩ | ⟨c,hc,inside⟩
  · exact .inl ⟨l,larger pos,larger op⟩
  · exact .inr ⟨c,hc,fun _ hc => larger (inside hc)⟩

theorem covered_input {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (width : r.length ≤ 3) :
    Covered f r :=
  .inr ⟨_,ThreeLiteralClosure.original_in_closure used width,fun _ h => (ThreeLiteralClosure.in_ordered.mp h).2⟩

private theorem in_join_left {r s : Clause Nat} {p x : Lit} (hx : x ∈ r) (diff : x ≠ p) :
    x ∈ join r s p := List.mem_append_left _ (List.mem_filter.mpr ⟨hx,by simp [diff]⟩)

private theorem in_join_right {r s : Clause Nat} {p x : Lit} (hx : x ∈ s) (diff : x ≠ neg p) :
    x ∈ join r s p := List.mem_append_right _ (List.mem_filter.mpr ⟨hx,by simp [diff,show opposite p = neg p from rfl]⟩)

private theorem taut_left {r s : Clause Nat} {p : Lit} (h : Taut r) :
    Taut (join r s p) ∨ s ⊆ join r s p := by
  obtain ⟨l,found,other⟩ := h
  have carry (retained : neg p ∈ r) : s ⊆ join r s p := by
    intro x hx
    by_cases same : x = neg p
    · subst x
      exact in_join_left retained (neg_ne p)
    · exact in_join_right hx same
  by_cases same : l = p
  · exact .inr (carry (same ▸ other))
  by_cases reverse : neg l = p
  · have eq : l = neg p := (neg_neg l).symm.trans (congrArg neg reverse)
    exact .inr (carry (eq ▸ found))
  exact .inl ⟨l,in_join_left found same,in_join_left other reverse⟩

private theorem swap_join (r s : Clause Nat) (p : Lit) :
    join s r (neg p) ⊆ join r s p := by
  intro l h
  simp only [join,List.mem_append,show ∀ x,opposite x = neg x from fun _ => rfl,neg_neg] at *
  exact h.symm

theorem covered_resolve {f : CNF Nat} {r s wanted : Clause Nat} {p : Lit}
    (left : Covered f r) (right : Covered f s)
    (below : join r s p ⊆ wanted) (width : wanted.length ≤ 3) : Covered f wanted := by
  rcases left with tautR | ⟨c,hc,subC⟩
  · rcases taut_left (s := s) (p := p) tautR with preserved | brings
    · exact covered_mono (.inl preserved) below
    · exact covered_mono right (fun _ hx => below (brings hx))
  rcases right with tautS | ⟨d,hd,subD⟩
  · rcases taut_left (s := r) (p := neg p) tautS with preserved | brings
    · exact covered_mono (.inl preserved) (fun _ hx => below (swap_join r s p hx))
    · exact covered_mono (.inr ⟨c,hc,subC⟩) (fun _ hx => below (swap_join r s p (brings hx)))
  by_cases cutL : p ∈ c
  swap
  · exact .inr ⟨c,hc,fun l hl => below (in_join_left (subC hl) (fun eq => cutL (eq ▸ hl)))⟩
  by_cases cutR : neg p ∈ d
  swap
  · exact .inr ⟨d,hd,fun l hl => below (in_join_right (subD hl) (fun eq => cutR (eq ▸ hl)))⟩
  let nr := ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet f) (join c d p)
  have scope : nr ⊆ wanted := by
    intro l h
    rcases List.mem_append.mp (ThreeLiteralClosure.in_ordered.mp h).2 with lh | rh
    · have both := List.mem_filter.mp lh
      exact below (in_join_left (subC both.1) (bne_iff_ne.mp both.2))
    · have both := List.mem_filter.mp rh
      exact below (in_join_right (subD both.1) (bne_iff_ne.mp both.2))
  have unique : nr.Nodup := (List.nodup_dedup _).filter _
  have bound := (unique.length_le_of_subset scope).trans width
  exact .inr ⟨nr,ThreeLiteralClosure.closure_has_join hc hd cutL cutR bound,scope⟩

def guarded (guard u v : Lit) : Clause Nat := [guard,neg u,v]

private theorem guarded_chain {f : CNF Nat} {g u m v : Lit}
    (left : Covered f (guarded g u m)) (right : Covered f (guarded g m v)) :
    Covered f (guarded g u v) := by
  apply covered_resolve (p := m) left right
  · intro l hl
    simp only [join,without,List.mem_append,List.mem_filter,bne_iff_ne,guarded,
      List.mem_cons,List.not_mem_nil,or_false,show ∀ x,opposite x = neg x from fun _ => rfl] at hl ⊢
    tauto
  · rfl

private theorem both_guarded_edge {base current : CNF Nat} {g : Nat} {u v : Lit}
    (sources : ∀ r ∈ current,Covered base r)
    (arc : (board (current,g)).Implies u v) :
    Covered base (guarded (g,false) u v) ∧ Covered base (guarded (g,true) (neg u) (neg v)) := by
  obtain ⟨c,hc,left,right,only⟩ := arc
  rcases List.mem_cons.mp hc with rfl | rest
  · have same : neg u = (g,true) := List.mem_singleton.mp left
    have undo : u = (g,false) := (neg_neg u).symm.trans (congrArg neg same)
    exact ⟨.inl ⟨(g,false),by simp [guarded],by simp [guarded,neg,undo]⟩,
      .inl ⟨(g,true),by simp [guarded],by simp [guarded,undo,neg]⟩⟩
  · obtain ⟨r,hr,_,rfl⟩ := CNF.mem_restrict.mp rest
    obtain ⟨old,_,_,mate,hm,matchRows⟩ := paired_spec hr
    have under : r ⊆ guarded (g,false) u v := by
      intro l hl
      by_cases single : l = (g,false)
      · simp [guarded,single]
      · have kept : l ∈ r.filter (fun j => decide (j ≠ (g,!true))) :=
          List.mem_filter.mpr ⟨hl,by simpa using single⟩
        rcases only l kept with h | h
        · simp [guarded,show u.negate = neg u from rfl,h]
        · simp [guarded,h]
    refine ⟨covered_mono (sources r old) under,covered_mono (sources mate hm) ?_⟩
    intro l hl
    have both := (Bool.and_eq_true_iff.mp matchRows).2
    obtain ⟨orig,ho,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp both l hl))
    have src := under ho
    simp only [guarded,List.mem_cons,List.not_mem_nil,or_false] at src
    rcases src with rfl | rfl | rfl <;> rw [← eq] <;> simp [guarded,neg]

theorem both_guarded_path {base current : CNF Nat} {g : Nat} {u v : Lit}
    (sources : ∀ r ∈ current,Covered base r)
    (path : Relation.ReflTransGen (board (current,g)).Implies u v) :
    Covered base (guarded (g,false) u v) ∧ Covered base (guarded (g,true) (neg u) (neg v)) := by
  induction path with
  | refl =>
    exact ⟨.inl ⟨u,by simp [guarded],by simp [guarded]⟩,
      .inl ⟨neg u,by simp [guarded],by simp [guarded]⟩⟩
  | tail _ e ih =>
    have edge := both_guarded_edge sources e
    exact ⟨guarded_chain ih.1 edge.1,guarded_chain ih.2 edge.2⟩

theorem path_covered {base current : CNF Nat} {e : Arc}
    (sources : ∀ r ∈ current,Covered base r)
    (found : GuardImplicationTable.path (table (current,e.1)) e.2.1 e.2.2 = true) :
    ∀ r ∈ emit e,Covered base r := by
  obtain ⟨forward,backward⟩ := both_guarded_path sources
    ((GuardImplicationTable.path_exact (board (current,e.1)) e.2.1 e.2.2).mp found)
  intro r hr
  simp only [emit,NAEMotif.nae,List.mem_cons,List.not_mem_nil,or_false,neg_neg] at hr
  rcases hr with rfl | rfl
  · simpa only [guarded,neg_neg] using backward
  · exact forward

theorem rounds_covered {s : Setup} (width : ∀ r ∈ s.1,r.length ≤ 3) (k : Nat) :
    ∀ r ∈ materialize (rounds s k),Covered s.1 r := by
  induction k with
  | zero =>
    intro r hr
    exact (List.not_mem_nil hr).elim
  | succ k ih =>
    intro r hr
    rw [rounds,Function.iterate_succ_apply'] at hr
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hr
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp he).2 with old | hit
    · exact ih r (List.mem_flatMap.mpr ⟨e,List.contains_iff_mem.mp old,h⟩)
    · obtain ⟨report,seen,checked⟩ := List.any_eq_true.mp hit
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp seen
      obtain ⟨guard,route⟩ := Bool.and_eq_true_iff.mp checked
      have same : g = e.1 := beq_iff_eq.mp guard
      subst g
      apply path_covered ?_ route r h
      intro row used
      exact (List.mem_append.mp used).elim (fun old => covered_input old (width _ old)) (ih _)

theorem closure_covered {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ materialize (closure f),Covered f r :=
  rounds_covered (s := setup f) width _

end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution
