import ResidualBoundedInputResolution
import ResidualSignedAffineFeedbackNative

/-! Close a fixed finite catalog under resolution whose normalized result has width at most three. -/
namespace CanonicalResidual.ThreeLiteralClosure

open Cslib.Logic.PL Cslib.Complexity
open BoundedInputResolution (resolve join join_sound opposite learn)

set_option maxHeartbeats 1100000

abbrev Lit := Literal Nat
abbrev Clause := Cslib.Logic.PL.Clause Nat
abbrev Frame := Clause × CNF Nat

def alphabet (f : CNF Nat) : Clause := f.flatten.dedup

def ordered (letters r : Clause) : Clause := letters.filter r.contains

theorem in_ordered {letters r : Clause} {l : Lit} :
    l ∈ ordered letters r ↔ l ∈ letters ∧ l ∈ r := by
  simp [ordered]

theorem ordered_idem (letters r : Clause) : ordered letters (ordered letters r) = ordered letters r := by
  apply List.filter_congr
  intro l inside
  exact Bool.eq_iff_iff.mpr (by simp [in_ordered,inside])

theorem ordered_eval {letters r : Clause} (inside : r ⊆ letters) (a : Nat → Bool) :
    (ordered letters r).eval a = true ↔ r.eval a = true := by
  simp only [Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l,h,yes⟩ => ⟨l,(in_ordered.mp h).2,yes⟩,
    fun ⟨l,h,yes⟩ => ⟨l,in_ordered.mpr ⟨inside h,h⟩,yes⟩⟩

def words (letters : Clause) : CNF Nat :=
  [[]] ++ letters.flatMap fun x =>
    [[x]] ++ letters.flatMap fun y => [[x,y]] ++ letters.map fun z => [x,y,z]

theorem words_count (letters : Clause) :
    (words letters).length = 1 + letters.length*(1 + letters.length*(1 + letters.length)) := by
  have count {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
      (size : ∀ x ∈ xs,(f x).length = n) : (xs.flatMap f).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      rw [size x List.mem_cons_self,ih (fun y h => size y (List.mem_cons_of_mem _ h)),Nat.add_comm]
  unfold words
  rw [List.length_append,count _ _ (1 + letters.length*(1 + letters.length))]
  · rfl
  · intro x _
    rw [List.length_append,count _ _ (1+letters.length)]
    · rfl
    · intro y _
      simp [Nat.add_comm]

theorem words_spec {letters r : Clause} : r ∈ words letters ↔ r.length ≤ 3 ∧ r ⊆ letters := by
  constructor
  · intro h
    rcases List.mem_append.mp h with nil | nonempty
    · obtain rfl := List.mem_singleton.mp nil
      simp
    obtain ⟨x,hx,listed⟩ := List.mem_flatMap.mp nonempty
    rcases List.mem_append.mp listed with one | more
    · obtain rfl := List.mem_singleton.mp one
      simp [hx]
    obtain ⟨y,hy,listed⟩ := List.mem_flatMap.mp more
    rcases List.mem_append.mp listed with two | three
    · obtain rfl := List.mem_singleton.mp two
      simp [hx,hy]
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp three
    simp [hx,hy,hz]
  · rintro ⟨small,inside⟩
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨x,inside List.mem_cons_self,List.mem_append_left _ List.mem_cons_self⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,inside List.mem_cons_self,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,inside (by simp),List.mem_append_left _ List.mem_cons_self⟩)⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,inside List.mem_cons_self,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,inside (by simp),
          List.mem_append_right _ (List.mem_map_of_mem (f := fun z => [x,y,z]) (inside (by simp)))⟩)⟩)
    · simp at small
      omega

def catalog (letters : Clause) : CNF Nat := ((words letters).map (ordered letters)).dedup

theorem catalog_count (letters : Clause) :
    (catalog letters).length ≤ 1 + letters.length*(1 + letters.length*(1 + letters.length)) := by
  have bound := (List.dedup_sublist ((words letters).map (ordered letters))).length_le
  simpa [catalog,words_count] using bound

theorem catalog_fixed {letters r : Clause} (hr : r ∈ catalog letters) : ordered letters r = r := by
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact ordered_idem letters old

theorem catalog_scope {letters r : Clause} (hr : r ∈ catalog letters) : r ⊆ letters := by
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact fun _ hl => (in_ordered.mp hl).1

theorem catalog_wide_bound {letters r : Clause} (unique : letters.Nodup) (hr : r ∈ catalog letters) :
    r.length ≤ 3 := by
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact ((unique.filter _).length_le_of_subset (fun _ h => (in_ordered.mp h).2)).trans (words_spec.mp used).1

theorem in_catalog {letters r : Clause} (wid : r.length ≤ 3) (scope : r ⊆ letters)
    (fixed : ordered letters r = r) : r ∈ catalog letters := by
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨r,words_spec.mpr ⟨wid,scope⟩,fixed⟩)

def frame (f : CNF Nat) : Frame :=
  let ls := alphabet f
  (ls,catalog ls)

def keep (p : Frame) (g : CNF Nat) : CNF Nat :=
  let seen := g.map (ordered p.1)
  p.2.filter seen.contains

def step (p : Frame) (g : CNF Nat) : CNF Nat := keep p (learn g 1)

def run (p : Frame) (f : CNF Nat) : CNF Nat := (step p)^[p.2.length] (keep p f)

def closure (f : CNF Nat) : CNF Nat := run (frame f) f

def enrich (f : CNF Nat) : CNF Nat := f ++ closure f

theorem alphabet_contains {f : CNF Nat} {r : Clause} (hr : r ∈ f) : r ⊆ alphabet f := by
  intro l hl
  exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,hr,hl⟩)

theorem keep_membership {p : Frame} {g : CNF Nat} {r : Clause} :
    r ∈ keep p g ↔ r ∈ p.2 ∧ ∃ c ∈ g, ordered p.1 c = r := by
  simp [keep]

private theorem keep_sound {p : Frame} {g : CNF Nat}
    (inside : ∀ r ∈ g, r ⊆ p.1) {a : Nat → Bool} (model : g.eval a = true) :
    (keep p g).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨_,c,hc,rfl⟩ := keep_membership.mp used
  exact (ordered_eval (inside c hc) a).mpr ((CNF.eval_eq_true_iff ..).mp model c hc)

private theorem learned_scope {p : Frame} {g : CNF Nat} (inside : ∀ r ∈ g, r ⊆ p.1) :
    ∀ r ∈ learn g 1,r ⊆ p.1 := by
  intro r hr
  rcases List.mem_append.mp hr with old | fresh
  · exact inside r old
  · obtain ⟨x,hx,fromX⟩ := List.mem_flatMap.mp fresh
    obtain ⟨y,hy,fromY⟩ := List.mem_flatMap.mp fromX
    obtain ⟨pivot,_,rfl⟩ := List.mem_map.mp fromY
    intro l hl
    rcases List.mem_append.mp hl with left | right
    · exact inside x hx (List.mem_filter.mp left).1
    · exact inside y hy (List.mem_filter.mp right).1

theorem step_sublist (p : Frame) (g : CNF Nat) : (step p g).Sublist p.2 := List.filter_sublist

theorem step_sound {letters : Clause} {g : CNF Nat} (inside : g ⊆ catalog letters)
    {a : Nat → Bool} (model : g.eval a = true) : (step (letters,catalog letters) g).eval a = true :=
  keep_sound (learned_scope (p := (letters,catalog letters)) (fun _ hr => catalog_scope (inside hr)))
    ((BoundedInputResolution.learn_eval g 1 a).mpr model)

private theorem run_restricts (f : CNF Nat) (k : Nat) :
    ((step (frame f))^[k] (keep (frame f) f)).Sublist (frame f).2 := by
  cases k with
  | zero => exact List.filter_sublist
  | succ k => rw [Function.iterate_succ_apply']; exact step_sublist _ _

theorem closure_sublist (f : CNF Nat) : (closure f).Sublist (frame f).2 := run_restricts _ _

theorem enrich_exact (f : CNF Nat) (a : Nat → Bool) :
    (enrich f).eval a = true ↔ f.eval a = true := by
  rw [enrich,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun yes => ⟨yes,?_⟩⟩
  have each (k : Nat) : ((step (frame f))^[k] (keep (frame f) f)).eval a = true := by
    induction k with
    | zero => exact keep_sound (fun _ hr => alphabet_contains hr) yes
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_sound (run_restricts f k).subset ih
  exact each _

theorem closure_width (f : CNF Nat) :
    ∀ r ∈ closure f, r.length ≤ 3 := fun _ hr =>
  catalog_wide_bound (List.nodup_dedup _) ((closure_sublist f).subset hr)

theorem step_increases {letters : Clause} {g : CNF Nat} (inside : g ⊆ catalog letters) :
    g ⊆ step (letters,catalog letters) g := by
  intro r hr
  exact keep_membership.mpr ⟨inside hr,r,List.mem_append_left _ hr,catalog_fixed (inside hr)⟩

theorem step_has_join {letters : Clause} {g : CNF Nat} {r s : Clause} {l : Lit}
    (left : r ∈ g) (right : s ∈ g) (pos : l ∈ r) (neg : opposite l ∈ s)
    (bound : (ordered letters (join r s l)).length ≤ 3) :
    ordered letters (join r s l) ∈ step (letters,catalog letters) g := by
  have found : join r s l ∈ learn g 1 := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r,left,List.mem_flatMap.mpr ⟨s,right,List.mem_map_of_mem
      (List.mem_filter.mpr ⟨pos,List.contains_iff_mem.mpr neg⟩)⟩⟩)
  exact keep_membership.mpr ⟨in_catalog bound (fun _ h => (in_ordered.mp h).1) (ordered_idem ..),_,found,rfl⟩

private theorem step_extends {letters : Clause} {g : CNF Nat}
    (form : ∃ test : Clause → Bool,g = (catalog letters).filter test) :
    g.Sublist (step (letters,catalog letters) g) := by
  obtain ⟨test,equal⟩ := form
  let next := step (letters,catalog letters) g
  let present := ((learn g 1).map (ordered letters)).contains
  have next_eq : next = (catalog letters).filter present := rfl
  have inclusion : g ⊆ next := step_increases (equal ▸ List.filter_sublist.subset)
  have eq : next.filter test = g := by
    calc
      next.filter test = (catalog letters).filter (fun r => test r && present r) := by
        rw [next_eq,List.filter_filter]
      _ = (catalog letters).filter test := by
        apply List.filter_congr
        intro r hr
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true]
        refine ⟨And.left,fun h => ⟨h,?_⟩⟩
        have listed : r ∈ (catalog letters).filter present := next_eq ▸
          inclusion (equal.symm ▸ List.mem_filter.mpr ⟨hr,h⟩)
        exact (List.mem_filter.mp listed).2
      _ = g := equal.symm
  have sub : (next.filter test).Sublist next := List.filter_sublist
  exact Eq.subst (motive := fun r => r.Sublist next) eq sub

theorem run_stable (letters : Clause) (f : CNF Nat) :
    step (letters,catalog letters) (run (letters,catalog letters) f) = run (letters,catalog letters) f := by
  let p : Frame := (letters,catalog letters)
  have stop (fuel : Nat) (g : CNF Nat)
      (form : ∃ test : Clause → Bool,g = (catalog letters).filter test)
      (size : (catalog letters).length ≤ g.length + fuel) :
      step p ((step p)^[fuel] g) = (step p)^[fuel] g := by
    induction fuel generalizing g with
    | zero =>
      have same : step p g = g := by
        have larger := step_extends form
        change g.Sublist (step p g) at larger
        have lower := larger.length_le
        have upper := (step_sublist p g).length_le
        change (step p g).length ≤ (catalog letters).length at upper
        exact (larger.eq_of_length (by omega)).symm
      exact same
    | succ n ih =>
      by_cases same : step p g = g
      · simpa only [Function.iterate_fixed same] using same
      · have sub := step_extends form
        change g.Sublist (step p g) at sub
        have strict : g.length < (step p g).length := Nat.lt_of_le_of_ne sub.length_le
          (fun eq => same (sub.eq_of_length eq).symm)
        rw [Function.iterate_succ_apply]
        exact ih (step p g) ⟨_,rfl⟩ (by omega)
  exact stop _ _ ⟨_,rfl⟩ (Nat.le_add_left ..)

theorem closure_stable (f : CNF Nat) : step (frame f) (closure f) = closure f :=
  run_stable (alphabet f) f

theorem closure_has_join {f : CNF Nat} {r s : Clause} {l : Lit}
    (left : r ∈ closure f) (right : s ∈ closure f) (pos : l ∈ r) (neg : opposite l ∈ s)
    (bound : (ordered (alphabet f) (join r s l)).length ≤ 3) :
    ordered (alphabet f) (join r s l) ∈ closure f := by
  rw [← closure_stable f]
  exact step_has_join left right pos neg bound

theorem original_in_closure {f : CNF Nat} {r : Clause} (hr : r ∈ f) (width : r.length ≤ 3) :
    ordered (alphabet f) r ∈ closure f := by
  let p := frame f
  let result := ordered (alphabet f) r
  have small : result.length ≤ 3 :=
    ((List.nodup_dedup _ |>.filter _).length_le_of_subset
      (fun _ h => (in_ordered.mp h).2)).trans width
  have original : result ∈ keep p f :=
    keep_membership.mpr ⟨in_catalog small (fun _ h => (in_ordered.mp h).1) (ordered_idem ..),r,hr,rfl⟩
  have trace (k : Nat) : result ∈ (step p)^[k] (keep p f) := by
    induction k with
    | zero => exact original
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_increases (run_restricts f k).subset ih
  exact trace _

end CanonicalResidual.ThreeLiteralClosure

