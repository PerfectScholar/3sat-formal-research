import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import Mathlib.Data.List.Nodup

namespace CanonicalResidual.NAE.LowOccurrence

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Formula := CNF Nat

def Mix (a : Nat → Bool) (r : Row) : Prop :=
  r.eval a = true ∧ r.eval (fun x => !(a x)) = true

def DistinctNames (f : Formula) : Prop := ∀ r ∈ f, (r.map Prod.fst).Nodup

theorem models_iff (a : Nat → Bool) (f : Formula) :
    f.evalNAE a = true ↔ ∀ r ∈ f, Mix a r := by
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff,Mix]
  exact ⟨fun ⟨p,n⟩ r hr => ⟨p r hr,n r hr⟩,fun all => ⟨fun r hr => (all r hr).1,fun r hr => (all r hr).2⟩⟩

def opposite (l : Lit) : Lit := (l.1,!l.2)

private theorem opposite_eval (a : Nat → Bool) (l : Lit) :
    (opposite l).eval a = !(l.eval a) := by
  obtain ⟨x,b⟩ := l
  cases b <;> cases h : a x <;> simp [Literal.eval,opposite,h]

def tautology (r : Row) : Bool := r.any (fun l => r.contains (opposite l))

def clean (r : Row) : Formula := if tautology r then [] else [r.dedup]

theorem clean_exact (a : Nat → Bool) (r : Row) :
    (clean r).evalNAE a = true ↔ Mix a r := by
  by_cases marked : tautology r = true
  · obtain ⟨l,hl,other⟩ := List.any_eq_true.mp marked
    have taut (b : Nat → Bool) : r.eval b = true := by
      apply (Clause.eval_eq_true_iff ..).mpr
      cases bit : l.eval b
      · have yes : (opposite l).eval b = true := by simp [opposite_eval,bit]
        exact ⟨opposite l,List.contains_iff_mem.mp other,by simpa [Literal.eval] using yes⟩
      · exact ⟨l,hl,by simpa [Literal.eval] using bit⟩
    simp [clean,marked,CNF.evalNAE,CNF.eval_nil,Mix,taut]
  · rw [models_iff,clean,ite_eq_right marked]
    have same (b : Nat → Bool) : Clause.eval b r.dedup = true ↔ r.eval b = true := by
      simp only [Clause.eval_eq_true_iff,List.mem_dedup]
    simp only [List.forall_mem_singleton,Mix,same]

theorem clean_distinct (r : Row) : DistinctNames (clean r) := by
  intro s used
  unfold clean at used
  split at used
  · exact (List.not_mem_nil used).elim
  · rename_i h
    obtain rfl := List.mem_singleton.mp used
    apply (List.nodup_map_iff_inj_on (List.nodup_dedup _)).mpr
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy same
    change x = y at same
    subst y
    cases b <;> cases c
    all_goals first | rfl | exact (h (List.any_eq_true.mpr ⟨_,List.mem_dedup.mp hx,
      List.contains_iff_mem.mpr (List.mem_dedup.mp hy)⟩)).elim

def normalize (f : Formula) : Formula := f.flatMap clean

theorem normalize_distinct (f : Formula) : DistinctNames (normalize f) := by
  intro r used
  obtain ⟨q,_,hr⟩ := List.mem_flatMap.mp used
  exact clean_distinct q r hr

theorem normalize_exact (a : Nat → Bool) (f : Formula) :
    (normalize f).evalNAE a = true ↔ f.evalNAE a = true := by
  rw [normalize,CNF.evalNAE_flatMap_eq_true_iff,models_iff]
  exact forall_congr' (fun r => forall_congr' (fun (_ : r ∈ f) => clean_exact a r))

def carries (v : Nat) (r : Row) : Bool := (r.map Prod.fst).contains v

def hitRows (f : Formula) (v : Nat) : Formula := f.filter (carries v)

def restRows (f : Formula) (v : Nat) : Formula := f.filter (fun r => !carries v r)

def tailAt (v : Nat) (r : Row) : Row := r.filter (fun l => l.1 != v)

def signAt (v : Nat) (r : Row) : Bool := r.contains (v,true)

def fused (v : Nat) (r s : Row) : Row :=
  tailAt v r ++ (if signAt v r == signAt v s then (tailAt v s).map opposite else tailAt v s)

def assignAt (a : Nat → Bool) (v : Nat) (b : Bool) (x : Nat) : Bool :=
  if x = v then b else a x

theorem carries_exact {v : Nat} {r : Row} :
    carries v r = true ↔ ∃ l ∈ r,l.1 = v := by
  simp only [carries,List.contains_iff_mem,List.mem_map]

theorem mem_hitRows {f : Formula} {v : Nat} {r : Row} :
    r ∈ hitRows f v ↔ r ∈ f ∧ carries v r = true := List.mem_filter

theorem mem_restRows {f : Formula} {v : Nat} {r : Row} :
    r ∈ restRows f v ↔ r ∈ f ∧ carries v r = false := by
  simp [restRows]

theorem hit_rest_perm (f : Formula) (v : Nat) : (hitRows f v ++ restRows f v).Perm f :=
  List.filter_append_perm (carries v) f

private theorem tagged_literal {v : Nat} {r : Row} (hit : carries v r = true) :
    (v,signAt v r) ∈ r := by
  obtain ⟨⟨x,b⟩,used,eq⟩ := carries_exact.mp hit
  change x = v at eq
  subst x
  by_cases pos : (v,true) ∈ r
  · have bit : signAt v r = true := List.contains_iff_mem.mpr pos
    rw [bit]
    exact pos
  · have bit : signAt v r = false := Bool.eq_false_iff.mpr (fun yes => pos (List.contains_iff_mem.mp yes))
    rw [bit]
    cases b
    · exact used
    · exact (pos used).elim

private theorem literal_sign {v : Nat} {r : Row} (shape : (r.map Prod.fst).Nodup)
    (hit : carries v r = true) {l : Lit} (used : l ∈ r) (name : l.1 = v) :
    l = (v,signAt v r) :=
  List.inj_on_of_nodup_map shape used (tagged_literal hit) name

private theorem tail_nonempty {v : Nat} {r : Row} (shape : (r.map Prod.fst).Nodup)
    (hit : carries v r = true) (wide : 2 ≤ r.length) :
    tailAt v r ≠ [] := by
  intro empty
  have forced (l : Lit) (used : l ∈ r) : l = (v,signAt v r) := by
    by_cases name : l.1 = v
    · exact literal_sign shape hit used name
    · have inTail : l ∈ tailAt v r := List.mem_filter.mpr ⟨used,bne_iff_ne.mpr name⟩
      exact (List.not_mem_nil (empty ▸ inTail)).elim
  have unique : r.Nodup := List.Nodup.of_map Prod.fst shape
  have part : r ⊆ [(v,signAt v r)] := fun l used => List.mem_singleton.mpr (forced l used)
  have one := unique.length_le_of_subset part
  simp only [List.length_singleton] at one
  omega

private theorem some_polarity {r : Row} (live : r ≠ []) (a : Nat → Bool) :
    (r.eval a || r.eval (fun x => !(a x))) = true := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ live
  apply Bool.or_eq_true_iff.mpr
  cases bit : l.eval a
  · have yes : l.eval (fun x => !(a x)) = true := by simp [Literal.eval_complement,bit]
    exact Or.inr ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using yes⟩)
  · exact Or.inl ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using bit⟩)

private theorem restricted_row {r : Row} {v : Nat} (shape : (r.map Prod.fst).Nodup)
    (hit : carries v r = true) (a : Nat → Bool) (b : Bool) :
    Mix (assignAt a v b) r ↔
      (((b == signAt v r) || (tailAt v r).eval a) = true ∧
       (!(b == signAt v r) || (tailAt v r).eval (fun x => !(a x))) = true) := by
  have present := tagged_literal hit
  have ordinary (a : Nat → Bool) (b : Bool) :
      r.eval (assignAt a v b) = true ↔ ((b == signAt v r) || (tailAt v r).eval a) = true := by
    rw [Clause.eval_eq_true_iff,Bool.or_eq_true_iff]
    constructor
    · rintro ⟨l,used,yes⟩
      by_cases same : l.1 = v
      · rw [literal_sign shape hit used same] at yes
        exact Or.inl (by simpa [Literal.eval,assignAt] using yes)
      · exact Or.inr ((Clause.eval_eq_true_iff ..).mpr
          ⟨l,List.mem_filter.mpr ⟨used,bne_iff_ne.mpr same⟩,by simpa [Literal.eval,assignAt,same] using yes⟩)
    · rintro (chosen | model)
      · exact ⟨(v,signAt v r),present,by simpa [Literal.eval,assignAt] using chosen⟩
      · obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
        obtain ⟨original,off⟩ := List.mem_filter.mp used
        exact ⟨l,original,by simpa [Literal.eval,assignAt,bne_iff_ne.mp off] using yes⟩
  have complement : (fun x => !(assignAt a v b x)) = assignAt (fun x => !(a x)) v (!b) := by
    funext x
    by_cases h : x = v <;> simp [assignAt,h]
  have swap : ((!b) == signAt v r) = !(b == signAt v r) := by
    cases b <;> cases signAt v r <;> decide
  rw [Mix,complement,ordinary a b,ordinary (fun x => !(a x)) (!b),swap]

private theorem one_bit :
    ∀ p n s : Bool, (p || n) = true →
      ∃ b : Bool, ((b == s) || p) = true ∧ (!(b == s) || n) = true := by decide

theorem single_row_free {r : Row} {v : Nat} (shape : (r.map Prod.fst).Nodup)
    (hit : carries v r = true) (wide : 2 ≤ r.length) (a : Nat → Bool) :
    ∃ b, Mix (assignAt a v b) r := by
  obtain ⟨b,works⟩ := one_bit _ _ (signAt v r) (some_polarity (tail_nonempty shape hit wide) a)
  exact ⟨b,(restricted_row shape hit a b).mpr works⟩

private theorem two_bits : ∀ p n q m s t : Bool, (p || n) = true → (q || m) = true →
    ((∃ b : Bool, (((b == s) || p) = true ∧ (!(b == s) || n) = true) ∧
         (((b == t) || q) = true ∧ (!(b == t) || m) = true)) ↔
      ((p || (if s == t then m else q)) = true ∧ (n || (if s == t then q else m)) = true)) := by
  decide

private theorem opposite_row (a : Nat → Bool) (r : Row) :
    Clause.eval a (r.map opposite) = r.eval (fun x => !(a x)) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,Clause.eval_cons,opposite_eval,Literal.eval_complement,ih]

private theorem clause_append (a : Nat → Bool) (r s : Row) :
    Clause.eval a (r ++ s) = (r.eval a || s.eval a) := by
  induction r with
  | nil => rfl
  | cons l r ih => simp only [List.cons_append,Clause.eval_cons,ih,Bool.or_assoc]

theorem two_rows_fuse {r s : Row} {v : Nat} (rShape : (r.map Prod.fst).Nodup)
    (sShape : (s.map Prod.fst).Nodup) (rHit : carries v r = true) (sHit : carries v s = true)
    (rWide : 2 ≤ r.length) (sWide : 2 ≤ s.length) (a : Nat → Bool) :
    (∃ b, Mix (assignAt a v b) r ∧ Mix (assignAt a v b) s) ↔ Mix a (fused v r s) := by
  simp only [restricted_row rShape rHit,restricted_row sShape sHit]
  have rLive := some_polarity (tail_nonempty rShape rHit rWide) a
  have sLive := some_polarity (tail_nonempty sShape sHit sWide) a
  rw [two_bits _ _ _ _ _ _ rLive sLive]
  unfold Mix fused
  by_cases same : (signAt v r == signAt v s) = true
  · simp only [same,ite_true,clause_append,opposite_row,Bool.not_not]
  · simp only [same,Bool.false_eq_true,ite_false,clause_append]

theorem models_append (a : Nat → Bool) (f g : Formula) :
    (f ++ g).evalNAE a = true ↔ f.evalNAE a = true ∧ g.evalNAE a = true := by
  rw [models_iff,models_iff,models_iff]
  simp only [List.mem_append,or_imp,forall_and]

private theorem models_perm {f g : Formula} (same : f.Perm g) (a : Nat → Bool) :
    f.evalNAE a = true ↔ g.evalNAE a = true := by
  simp only [models_iff,same.mem_iff]

theorem rest_assignment_exact (f : Formula) (v : Nat) (a : Nat → Bool) (b : Bool) :
    (restRows f v).evalNAE (assignAt a v b) = (restRows f v).evalNAE a := by
  apply CNF.evalNAE_congr
  intro x used
  obtain ⟨r,inRest,direction,seen⟩ := CNF.mem_vars.mp used
  have off := (mem_restRows.mp inRest).2
  have away : x ≠ v := fun eq => Bool.false_ne_true
    (off.symm.trans (carries_exact.mpr ⟨(x,direction),seen,eq⟩))
  exact ite_eq_right away

def Wide (f : Formula) : Prop := ∀ r ∈ f, 2 ≤ r.length

def attempt (f : Formula) (v : Nat) : Option Formula :=
  match hitRows f v with
  | [_] => some (restRows f v)
  | [r,s] => some (clean (fused v r s) ++ restRows f v)
  | _ => none

private theorem replace_hit_exact {f : Formula} {v : Nat} {summary : Formula} (a : Nat → Bool)
    (summaryExact : (∃ b, (hitRows f v).evalNAE (assignAt a v b) = true) ↔ summary.evalNAE a = true) :
    (∃ b, f.evalNAE (assignAt a v b) = true) ↔ (summary ++ restRows f v).evalNAE a = true := by
  have split (b : Bool) : f.evalNAE (assignAt a v b) = true ↔
      (hitRows f v).evalNAE (assignAt a v b) = true ∧ (restRows f v).evalNAE a = true := by
    rw [← models_perm (hit_rest_perm f v),models_append,rest_assignment_exact]
  rw [models_append,← summaryExact]
  simp_rw [split,exists_and_right]

theorem attempt_exact {f g : Formula} {v : Nat} (shape : DistinctNames f) (wide : Wide f)
    (found : attempt f v = some g) (a : Nat → Bool) :
    (∃ b, f.evalNAE (assignAt a v b) = true) ↔ g.evalNAE a = true := by
  unfold attempt at found
  generalize hc : hitRows f v = rows at found
  rcases rows with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    have hr := mem_hitRows.mp (hc.symm ▸ List.mem_cons_self)
    exact replace_hit_exact (f := f) (v := v) (summary := []) a (by
      simp only [hc,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
      exact iff_of_true (by simpa [Mix,Bool.and_eq_true] using single_row_free (shape r hr.1) hr.2 (wide r hr.1) a) True.intro)
  · obtain rfl := (Option.some.inj found).symm
    have hr := mem_hitRows.mp (hc.symm ▸ List.mem_cons_self)
    have hs := mem_hitRows.mp (hc.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    apply replace_hit_exact (f := f) (v := v) a
    rw [clean_exact,hc]
    have fusion := two_rows_fuse (shape r hr.1) (shape s hs.1) hr.2 hs.2 (wide r hr.1) (wide s hs.1) a
    exact (exists_congr (fun _ => by simp [models_iff])).trans fusion
  · contradiction

#print axioms clean_exact
#print axioms normalize_exact
#print axioms single_row_free
#print axioms two_rows_fuse
#print axioms attempt_exact

end CanonicalResidual.NAE.LowOccurrence
