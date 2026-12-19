import ResidualLocalBinaryProjectionNative
import CslibFrontier.Computability.Complexity.Problems.HornSAT

namespace CanonicalResidual.LocalClauseRepair.HornProjection

open Cslib.Logic.PL Cslib.Complexity
open BinaryProjection (Allowed WidthThree family family_budget family_thin learned_exact phaseTables learned shape shape_exact)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle)

set_option maxRecDepth 6100
set_option maxHeartbeats 1280000

def mix (sign : Bool) (a b : Bool) : Bool := if sign then a && b else a || b

def Closed (sign : Bool) (models : (Nat → Bool) → Prop) : Prop :=
  ∀ a b, models a → models b → models (fun v => mix sign (a v) (b v))

def selected (sign : Bool) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => l.2 == sign)

def common (sign : Bool) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => l.2 != sign)

def options (sign : Bool) (r : Clause Nat) : CNF Nat :=
  let rest := common sign r
  rest :: (selected sign r).map (fun l => l :: rest)

def AtMostOne (sign : Bool) (r : Clause Nat) : Prop :=
  (selected sign r).length ≤ 1

private theorem falsifies_iff (r : Clause Nat) (a : Nat → Bool) :
    r.eval a = false ↔ ∀ l ∈ r, a l.1 ≠ l.2 := by
  rw [Bool.eq_false_iff]
  change (¬ r.eval a = true) ↔ _
  rw [not_congr (Clause.eval_eq_true_iff ..)]
  exact ⟨fun no l used eq => no ⟨l,used,eq⟩,
    fun all ⟨l,used,eq⟩ => all l used eq⟩

private theorem selected_mem {sign : Bool} {r : Clause Nat} {l : Literal Nat} :
    l ∈ selected sign r ↔ l ∈ r ∧ l.2 = sign := by
  simp [selected,List.mem_filter]

private theorem common_mem {sign : Bool} {r : Clause Nat} {l : Literal Nat} :
    l ∈ common sign r ↔ l ∈ r ∧ l.2 ≠ sign := by
  simp [common,List.mem_filter]

private theorem mix_other_left (s p a b : Bool) (other : p ≠ s) (on : a = p) : mix s a b = p := by
  cases s <;> cases p <;> cases a <;> cases b <;> simp_all [mix]

private theorem mix_other_right (s p a b : Bool) (other : p ≠ s) (on : b = p) : mix s a b = p := by
  cases s <;> cases p <;> cases a <;> cases b <;> simp_all [mix]

private theorem mix_other_off (s p a b : Bool) (other : p ≠ s) (offa : a ≠ p) (offb : b ≠ p) :
    mix s a b ≠ p := by
  cases s <;> cases p <;> cases a <;> cases b <;> simp_all [mix]

private theorem mix_sign_off_left (s a b : Bool) (off : a ≠ s) : mix s a b ≠ s := by
  cases s <;> cases a <;> cases b <;> simp_all [mix]

private theorem mix_sign_off_right (s a b : Bool) (off : b ≠ s) : mix s a b ≠ s := by
  cases s <;> cases a <;> cases b <;> simp_all [mix]

private theorem mix_both_on (s p a b : Bool) (left : a = p) (right : b = p) : mix s a b = p := by
  cases s <;> cases p <;> cases a <;> cases b <;> simp_all [mix]

theorem options_rows {sign : Bool} {r c : Clause Nat} (used : c ∈ options sign r) :
    c ⊆ r ∧ AtMostOne sign c := by
  have noSelected : selected sign (common sign r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    exact fun hb => (common_mem.mp hl).2 (beq_iff_eq.mp hb)
  rcases List.mem_cons.mp used with rfl | later
  · exact ⟨fun _ hl => (common_mem.mp hl).1,by simp [AtMostOne,noSelected]⟩
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp later
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact (selected_mem.mp hl).1
      · exact (common_mem.mp tail).1
    · unfold AtMostOne
      have push : selected sign (l :: common sign r) = l :: selected sign (common sign r) := by
        simp [selected,(selected_mem.mp hl).2]
      rw [push,noSelected]
      exact le_rfl

theorem horn_weakening {sign : Bool} {models : (Nat → Bool) → Prop} (closed : Closed sign models)
    {r : Clause Nat} (forced : ∀ a, models a → r.eval a = true) :
    ∃ c ∈ options sign r, ∀ a, models a → c.eval a = true := by
  classical
  by_contra missing
  have not_entailed (c : Clause Nat) (listed : c ∈ options sign r) :
      ∃ a, models a ∧ c.eval a = false := by
    by_contra! no
    exact missing ⟨c,listed,fun a live => Bool.eq_true_of_not_eq_false (no a live)⟩
  have combine (ls : Clause Nat) (used : ls ⊆ selected sign r) :
      ∃ a, models a ∧ (common sign r).eval a = false ∧ ∀ l ∈ ls, a l.1 ≠ sign := by
    induction ls with
    | nil =>
      obtain ⟨a,live,off⟩ := not_entailed (common sign r) List.mem_cons_self
      exact ⟨a,live,off,fun _ h => (List.not_mem_nil h).elim⟩
    | cons l ls ih =>
      obtain ⟨a,ha,old,holds⟩ := ih (fun t ht => used (List.mem_cons_of_mem _ ht))
      have hl := used List.mem_cons_self
      have inOptions : l :: common sign r ∈ options sign r :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hl)
      obtain ⟨b,hb,new⟩ := not_entailed (l :: common sign r) inOptions
      let m (v : Nat) := mix sign (a v) (b v)
      refine ⟨m,closed a b ha hb,(falsifies_iff ..).mpr ?_,?_⟩
      · intro t ht
        exact mix_other_off _ _ _ _ (common_mem.mp ht).2 ((falsifies_iff ..).mp old t ht)
          ((falsifies_iff ..).mp new t (List.mem_cons_of_mem _ ht))
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | tail
        · have fail := (falsifies_iff ..).mp new t List.mem_cons_self
          exact mix_sign_off_right _ _ _ (by simpa only [(selected_mem.mp hl).2] using fail)
        · exact mix_sign_off_left _ _ _ (holds t tail)
  obtain ⟨a,live,negativeOff,positiveOff⟩ := combine (selected sign r) (fun _ h => h)
  obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp (forced a live)
  by_cases signEq : l.2 = sign
  · exact positiveOff l (selected_mem.mpr ⟨used,signEq⟩) (hit.trans signEq)
  · exact (falsifies_iff ..).mp negativeOff l (common_mem.mpr ⟨used,signEq⟩) hit

theorem one_sign_closed {sign : Bool} {f : CNF Nat} (valid : ∀ r ∈ f, AtMostOne sign r) :
    Closed sign (fun a => f.eval a = true) := by
  intro a b ha hb
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨l,hl,yesa⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ha r used)
  obtain ⟨k,hk,yesb⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp hb r used)
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases left : l.2 = sign
  · by_cases right : k.2 = sign
    · have same : l = k := by
        have inside := selected_mem.mpr ⟨hl,left⟩
        have also := selected_mem.mpr ⟨hk,right⟩
        have size := valid r used
        unfold AtMostOne at size
        cases chosen : selected sign r with
        | nil => simp [chosen] at inside
        | cons p rest =>
          cases rest with
          | nil => exact (List.mem_singleton.mp (chosen ▸ inside)).trans (List.mem_singleton.mp (chosen ▸ also)).symm
          | cons q rest => simp [chosen] at size
      subst k
      exact ⟨l,hl,mix_both_on _ _ _ _ yesa yesb⟩
    · exact ⟨k,hk,mix_other_right _ _ _ _ right yesb⟩
  · exact ⟨l,hl,mix_other_left _ _ _ _ left yesa⟩

def joinRows (p q : CNF Nat) : CNF Nat :=
  (p.flatMap (fun r => q.map (fun s => (r ++ s).dedup))).dedup

private theorem merged_clause_exact (r s : Clause Nat) (a : Nat → Bool) :
    Clause.eval a ((r ++ s).dedup) = true ↔ r.eval a = true ∨ s.eval a = true := by
  simp only [Clause.eval_eq_true_iff,List.mem_dedup,List.mem_append]
  constructor
  · rintro ⟨l,h,yes⟩
    exact h.elim (fun hl => .inl ⟨l,hl,yes⟩) (fun hl => .inr ⟨l,hl,yes⟩)
  · rintro (⟨l,hl,yes⟩ | ⟨l,hl,yes⟩)
    · exact ⟨l,.inl hl,yes⟩
    · exact ⟨l,.inr hl,yes⟩

theorem joinRows_exact (p q : CNF Nat) (a : Nat → Bool) :
    (joinRows p q).eval a = true ↔ p.eval a = true ∨ q.eval a = true := by
  constructor
  · intro all
    by_cases pTrue : p.eval a = true
    · exact .inl pTrue
    · have failed : ∃ r ∈ p, r.eval a = false := by
        by_contra! each
        exact pTrue ((CNF.eval_eq_true_iff ..).mpr (fun r used => Bool.eq_true_of_not_eq_false (each r used)))
      obtain ⟨r,hr,off⟩ := failed
      apply Or.inr
      apply (CNF.eval_eq_true_iff ..).mpr
      intro s hs
      have used : (r ++ s).dedup ∈ joinRows p q :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem hs⟩)
      exact ((merged_clause_exact r s a).mp ((CNF.eval_eq_true_iff ..).mp all _ used)).resolve_left
        (Bool.false_ne_true ∘ off.symm.trans)
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro t ht
    obtain ⟨r,hr,remaining⟩ := List.mem_flatMap.mp (List.mem_dedup.mp ht)
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp remaining
    exact (merged_clause_exact ..).mpr
      (yes.elim (fun model => .inl ((CNF.eval_eq_true_iff ..).mp model r hr))
        (fun model => .inr ((CNF.eval_eq_true_iff ..).mp model s hs)))

def unionAt : Nat → Profiles → CNF Nat
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | n+1, p :: ps => joinRows p (unionAt n ps)

theorem unionAt_exact {n : Nat} {ps : Profiles} (budget : ps.length ≤ n) (a : Nat → Bool) :
    (unionAt n ps).eval a = true ↔ ∃ p ∈ ps, p.eval a = true := by
  induction n generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [unionAt,CNF.eval_cons]
    | cons p ps => simp at budget
  | succ n ih =>
    cases ps with
    | nil => simp [unionAt,CNF.eval_cons]
    | cons p ps =>
      rw [unionAt,joinRows_exact,ih (Nat.le_of_succ_le_succ budget)]
      constructor
      · rintro (yes | ⟨g,used,yes⟩)
        · exact ⟨p,List.mem_cons_self,yes⟩
        · exact ⟨g,List.mem_cons_of_mem _ used,yes⟩
      · rintro ⟨g,used,yes⟩
        rcases List.mem_cons.mp used with rfl | tail
        · exact .inl yes
        · exact .inr ⟨g,tail,yes⟩

theorem unionAt_width (n : Nat) (ps : Profiles)
    (thin : ∀ p ∈ ps, ∀ r ∈ p, r.length ≤ 2) : ∀ c ∈ unionAt n ps, c.length ≤ 2*n := by
  induction n generalizing ps with
  | zero =>
    intro c seen
    obtain rfl := List.mem_singleton.mp seen
    exact le_rfl
  | succ n ih =>
    cases ps with
    | nil =>
      intro c seen
      obtain rfl := List.mem_singleton.mp seen
      exact Nat.zero_le _
    | cons p ps =>
      intro c seen
      obtain ⟨r,hr,more⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp more
      have low := thin p List.mem_cons_self r hr
      have high := ih ps (fun g hg => thin g (List.mem_cons_of_mem _ hg)) s hs
      have count := (List.dedup_sublist (r ++ s)).length_le
      rw [List.length_append] at count
      omega

def rawWith (q : Job) (ps : Profiles) : CNF Nat := exteriorBinary q ++ unionAt 8 ps

theorem raw_exact (q : Job) (a : Nat → Bool) :
    (rawWith q (family q)).eval a = true ↔ Allowed q a := by
  rw [rawWith,CNF.eval_append,Bool.and_eq_true_iff,unionAt_exact (family_budget q)]
  rfl

theorem raw_width {q : Job} (three : q.2.length = 3) (short : WidthThree q) :
    ∀ r ∈ rawWith q (family q), r.length ≤ 16 := by
  intro r hr
  rcases List.mem_append.mp hr with external | inner
  · exact (of_decide_eq_true (List.mem_filter.mp external).2 : r.length ≤ 2).trans (by decide)
  · exact unionAt_width 8 _ (fun _ used => family_thin three short used) r inner

end CanonicalResidual.LocalClauseRepair.HornProjection
