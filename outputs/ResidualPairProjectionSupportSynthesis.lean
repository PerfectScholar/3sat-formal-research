import ResidualPairProjectionSupport

/-! Synthesize bounded-size CNFs after finding the support of the projection. -/
namespace CanonicalResidual.PairProjectionSupport

open Cslib.Logic.PL
open PairProjection (Input)

def lists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, pool => [] :: pool.flatMap (fun a => (lists n pool).map (a :: ·))

theorem mem_lists {α : Type} (n : Nat) (pool : List α) (xs : List α) :
    xs ∈ lists n pool ↔ xs.length ≤ n ∧ xs ⊆ pool := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp [lists]
  | succ n ih =>
    cases xs with
    | nil => simp [lists]
    | cons a as =>
      simp only [lists,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff,List.cons_subset]
      constructor
      · rintro ⟨_,ha,tail,ht,rfl,rfl⟩
        have rest := (ih tail).mp ht
        exact ⟨rest.1,ha,rest.2⟩
      · rintro ⟨len,ha,sub⟩
        exact ⟨a,ha,as,(ih as).mpr ⟨len,sub⟩,rfl,rfl⟩

def masks : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _n+1, [] => [[]]
  | n+1, a::as => let prior := masks n as; prior ++ prior.map (a :: ·)

theorem masks_capture (n : Nat) (vs : List Nat) (a : Nat → Bool) (fits : vs.length ≤ n) :
    vs.filter a ∈ masks n vs := by
  induction n generalizing vs with
  | zero =>
    have empty : vs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst vs
    simp [masks]
  | succ n ih =>
    cases vs with
    | nil => simp [masks]
    | cons v vs =>
      have found := ih vs (Nat.le_of_succ_le_succ fits)
      simp only [masks,List.filter_cons]
      cases h : a v
      · simp [found]
      · simp only [ite_true]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨vs.filter a,found,rfl⟩)

theorem masks_count (n : Nat) (vs : List Nat) :
    (masks n vs).length = 2^(min n vs.length) := by
  induction n generalizing vs with
  | zero => simp [masks]
  | succ n ih =>
    cases vs with
    | nil => simp [masks]
    | cons v vs =>
      have next : min (n+1) (vs.length+1) = min n vs.length+1 := by omega
      simp only [masks,List.length_append,List.length_map,ih,List.length_cons,next,pow_succ,Nat.mul_two]

def alphabet (vs : List Nat) : Clause Nat := vs.flatMap fun v => [(v,false),(v,true)]

theorem mem_alphabet {vs : List Nat} {l : Literal Nat} : l ∈ alphabet vs ↔ l.1 ∈ vs := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [alphabet,List.mem_flatMap]

def options (k w : Nat) (vs : List Nat) : List (CNF Nat) :=
  lists k (lists w (alphabet vs))

theorem mem_options {k w : Nat} {vs : List Nat} {g : CNF Nat} : g ∈ options k w vs ↔
    g.length ≤ k ∧ ∀ r ∈ g, r.length ≤ w ∧ ∀ l ∈ r,l.1 ∈ vs := by
  simp [options,mem_lists,List.subset_def,mem_alphabet]

def trim (vs : List Nat) (g : CNF Nat) : CNF Nat :=
  (g.filter (fun r => !r.any (fun l => !vs.contains l.1 && !l.2))).map
    (fun r => r.filter (fun l => vs.contains l.1))

theorem trim_length (vs : List Nat) (g : CNF Nat) : (trim vs g).length ≤ g.length := by
  simpa [trim] using List.length_filter_le (fun r : Clause Nat => !r.any (fun l => !vs.contains l.1 && !l.2)) g

theorem trim_in_options {vs : List Nat} {g : CNF Nat} {k w : Nat} (few : g.length ≤ k)
    (small : ∀ r ∈ g,r.length ≤ w) : trim vs g ∈ options k w vs := by
  refine mem_options.mpr ⟨(trim_length vs g).trans few,?_⟩
  intro r hr
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  exact ⟨(List.length_filter_le ..).trans (small old (List.mem_filter.mp used).1),
    fun _ here => List.contains_iff_mem.mp (List.mem_filter.mp here).2⟩

theorem trim_eval (vs : List Nat) (g : CNF Nat) (a : Nat → Bool) :
    (trim vs g).eval a = g.eval (fun v => vs.contains v && a v) := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro good r used
    cases test : r.any (fun l => !vs.contains l.1 && !l.2)
    · have kept : (r.filter (fun l => vs.contains l.1)) ∈ trim vs g :=
        List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨used,by rw [test,Bool.not_false]⟩,rfl⟩
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (good _ kept)
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨l,(List.mem_filter.mp hl).1,by rw [(List.mem_filter.mp hl).2,Bool.true_and,yes]⟩
    · obtain ⟨l,hl,out⟩ := List.any_eq_true.mp test
      have info : vs.contains l.1 = false ∧ l.2 = false := by simpa [Bool.and_eq_true] using out
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by rw [info.1,Bool.false_and,info.2]⟩
  · intro good r used
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp used
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (good old (List.mem_filter.mp ho).1)
    have inside : vs.contains l.1 = true := by
      cases h : vs.contains l.1
      · have neg : l.2 = false := by simpa only [h,Bool.false_and] using yes.symm
        have prevented := (List.mem_filter.mp ho).2
        have atL : old.any (fun l => !vs.contains l.1 && !l.2) = true :=
          List.any_eq_true.mpr ⟨l,hl,by rw [h,neg,Bool.not_false,Bool.true_and]⟩
        rw [atL] at prevented
        exact prevented
      · rfl
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,inside⟩,
      by simpa only [inside,Bool.true_and] using yes⟩

def check (cap : Nat) (p : Input) (vs : List Nat) (g : CNF Nat) : Bool :=
  (masks cap vs).all (fun chosen => g.eval chosen.contains == eval p chosen.contains)

theorem check_exact {cap k w : Nat} {p : Input} {g : CNF Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (enough : (support p).length ≤ cap)
    (fits : g ∈ options k w (support p)) :
    check cap p (support p) g = true ↔ ∀ a : Nat → Bool,g.eval a = eval p a := by
  refine ⟨fun good a => ?_,fun h => List.all_eq_true.mpr fun chosen _ => beq_iff_eq.mpr (h chosen.contains)⟩
  let chosen := (support p).filter a
  have tested := beq_iff_eq.mp (List.all_eq_true.mp good chosen (masks_capture cap _ a enough))
  have agree (v : Nat) (used : v ∈ support p) : chosen.contains v = a v := by
    apply Bool.eq_iff_iff.mpr
    simp [chosen,used]
  have sameG : g.eval chosen.contains = g.eval a := by
    apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    exact agree v ((mem_options.mp fits).2 r hr |>.2 (v,b) hl)
  exact sameG.symm.trans (tested.trans (agree_on_support width agree))

def synthesizeOn (k w : Nat) (p : Input) (vs : List Nat) : Option (CNF Nat) :=
  if vs.length ≤ k*w then (options k w vs).find? (check (k*w) p vs) else none

def synthesize (k w : Nat) (p : Input) : Option (CNF Nat) :=
  synthesizeOn k w p (support p)

theorem trim_representative {p : Input} {g : CNF Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (rep : ∀ a : Nat → Bool,g.eval a = eval p a)
    (a : Nat → Bool) : (trim (support p) g).eval a = eval p a := by
  rw [trim_eval,rep]
  exact agree_on_support width (fun v hv => by rw [List.contains_iff_mem.mpr hv,Bool.true_and])

theorem synthesize_exact {k w : Nat} {p : Input} {g : CNF Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (found : synthesize k w p = some g) :
    g.length ≤ k ∧ (∀ r ∈ g,r.length ≤ w) ∧
      (∀ a : Nat → Bool,g.eval a = (PairProjection.localProjection p).eval a) := by
  unfold synthesize synthesizeOn at found
  split at found
  · rename_i fits
    have used := List.mem_of_find?_eq_some found
    have h := (check_exact width fits used).mp (List.find?_some (p:=check (k*w) p (support p)) found)
    exact ⟨(mem_options.mp used).1,fun r hr => ((mem_options.mp used).2 r hr).1,fun a => (h a).trans (eval_eq p a)⟩
  · simp at found

theorem synthesize_complete {k w : Nat} {p : Input} {g : CNF Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (few : g.length ≤ k) (small : ∀ r ∈ g,r.length ≤ w)
    (exactly : ∀ a : Nat → Bool,g.eval a = (PairProjection.localProjection p).eval a) :
    (synthesize k w p).isSome = true := by
  have rep (a : Nat → Bool) := (exactly a).trans (eval_eq p a).symm
  have fits := support_bound width rep few small
  let trimmed := trim (support p) g
  have used : trimmed ∈ options k w (support p) := trim_in_options few small
  have tested : check (k*w) p (support p) trimmed = true :=
    (check_exact width fits used).mpr (trim_representative width rep)
  simp only [synthesize,synthesizeOn,fits,ite_true]
  cases selected : (options k w (support p)).find? (check (k*w) p (support p))
  · exact (List.find?_eq_none.mp selected trimmed used tested).elim
  · rfl

theorem synthesize_decides (k w : Nat) (p : Input) (width : ∀ r ∈ p.1,r.length ≤ 3) :
    (synthesize k w p).isSome = true ↔ ∃ g : CNF Nat, g.length ≤ k ∧ (∀ r ∈ g,r.length ≤ w) ∧
      ∀ a : Nat → Bool,g.eval a = (PairProjection.localProjection p).eval a := by
  constructor
  · cases h : synthesize k w p with
    | none => simp
    | some g => exact fun _ => ⟨g,synthesize_exact width h⟩
  · rintro ⟨g,few,wide,rep⟩
    exact synthesize_complete width few wide rep

end CanonicalResidual.PairProjectionSupport
