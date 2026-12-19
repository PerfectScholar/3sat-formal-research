import ResidualSemanticSupportParityCatalogPermutation
import ResidualSemanticSupportParityCatalogNative

/-! Fixed rounds of resolution with one original premise at each step. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport

def opposite (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def without (l : Literal Nat) (r : Clause Nat) : Clause Nat := r.filter (· != l)

def join (r s : Clause Nat) (l : Literal Nat) : Clause Nat := without l r ++ without (opposite l) s

def resolve (r s : Clause Nat) : CNF Nat :=
  (r.filter fun l => s.contains (opposite l)).map (join r s)

def advance (f g : CNF Nat) : CNF Nat :=
  g ++ f.flatMap fun r => g.flatMap (resolve r)

def learn (f : CNF Nat) : Nat → CNF Nat
  | 0 => f
  | n+1 => advance f (learn f n)

theorem learn_step (f : CNF Nat) (n : Nat) : learn f n ⊆ learn f (n+1) :=
  fun _ used => List.mem_append_left _ used

theorem learn_le (f : CNF Nat) {n m : Nat} (le : n ≤ m) : learn f n ⊆ learn f m := by
  induction le with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ hr => learn_step f _ (ih hr)

theorem join_sound (r s : Clause Nat) (l : Literal Nat) (a : Nat → Bool)
    (left : r.eval a = true) (right : s.eval a = true) : (join r s l).eval a = true := by
  have opposite_eval : (opposite l).eval a = !(l.eval a) := by
    cases l with
    | mk v b => cases b <;> cases h : a v <;> simp [opposite,Literal.eval,h]
  cases bit : l.eval a
  · obtain ⟨p,hp,h⟩ := (Clause.eval_eq_true_iff ..).mp left
    have skip : p ≠ l := by
      rintro rfl
      have yes : Literal.eval a p = true := by simp [Literal.eval,h]
      rw [bit] at yes
      contradiction
    exact (Clause.eval_eq_true_iff ..).mpr ⟨p,List.mem_append_left _
      (List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr skip⟩),h⟩
  · obtain ⟨p,hp,h⟩ := (Clause.eval_eq_true_iff ..).mp right
    have skip : p ≠ opposite l := by
      rintro rfl
      have yes : Literal.eval a (opposite l) = true := by simp [Literal.eval,h]
      rw [opposite_eval,bit] at yes
      contradiction
    exact (Clause.eval_eq_true_iff ..).mpr ⟨p,List.mem_append_right _
      (List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr skip⟩),h⟩

theorem learn_eval (f : CNF Nat) (k : Nat) (a : Nat → Bool) :
    (learn f k).eval a = true ↔ f.eval a = true := by
  constructor
  · intro yes
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (learn_le f (Nat.zero_le k) hr)
  · intro yes
    induction k with
    | zero => exact yes
    | succ k ih =>
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      rcases List.mem_append.mp hc with old | added
      · exact (CNF.eval_eq_true_iff ..).mp ih c old
      · obtain ⟨r,hr,outer⟩ := List.mem_flatMap.mp added
        obtain ⟨s,hs,inner⟩ := List.mem_flatMap.mp outer
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp inner
        exact join_sound r s l a ((CNF.eval_eq_true_iff ..).mp yes r hr) ((CNF.eval_eq_true_iff ..).mp ih s hs)

private theorem length_flatMap_le {A B : Type} (xs : List A) (op : A → List B) (cap : Nat)
    (bound : ∀ x ∈ xs, (op x).length ≤ cap) : (xs.flatMap op).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have one := bound x List.mem_cons_self
    have rest := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    omega

theorem learn_length {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (k : Nat) :
    (learn f k).length ≤ f.length * (1+3*f.length)^k := by
  induction k with
  | zero => simp [learn]
  | succ k ih =>
    let g := learn f k
    have emitted : (f.flatMap fun r => g.flatMap (resolve r)).length ≤ f.length*(g.length*3) := by
      apply length_flatMap_le
      intro r hr
      apply length_flatMap_le
      intro s _
      exact (by simpa only [resolve,List.length_map] using List.length_filter_le _ r : (resolve r s).length ≤ r.length).trans (width r hr)
    calc
      _ ≤ g.length + f.length*(g.length*3) := by
        simp only [learn,advance,List.length_append]
        exact Nat.add_le_add_left emitted _
      _ = g.length * (1+3*f.length) := by ring
      _ ≤ _ := by
        rw [pow_succ,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ih

private theorem without_length (l : Literal Nat) (r : Clause Nat) (inside : l ∈ r) :
    (without l r).length < r.length := by
  have below := List.length_filter_le (· != l) r
  by_contra! full
  have eq := (List.filter_sublist (p := (· != l)) (l := r)).eq_of_length (Nat.le_antisymm below full)
  have listed : l ∈ without l r := by rw [without,eq]; exact inside
  have sign := (List.mem_filter.mp listed).2
  simp at sign

theorem learn_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (k : Nat) :
    ∀ r ∈ learn f k, r.length ≤ 3+k := by
  induction k with
  | zero => simpa only [learn,Nat.add_zero] using width
  | succ k ih =>
    intro c hc
    rcases List.mem_append.mp hc with old | added
    · exact (ih c old).trans (Nat.le_succ _)
    · obtain ⟨r,hr,outer⟩ := List.mem_flatMap.mp added
      obtain ⟨s,hs,inner⟩ := List.mem_flatMap.mp outer
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inner
      have left := without_length l r (List.mem_filter.mp hl).1
      have right := without_length (opposite l) s (List.contains_iff_mem.mp (List.mem_filter.mp hl).2)
      have x := width r hr
      have y := ih s hs
      simp only [join,List.length_append]
      omega

def attempt (k : Nat) (f : CNF Nat) : Option Bool := ParityCatalog.attempt (learn f k)

theorem attempt_sound {k : Nat} {f : CNF Nat} {b : Bool} (got : attempt k f = some b) :
    b = true ↔ f.Satisfiable :=
  (ParityCatalog.attempt_sound got).trans (exists_congr (learn_eval f k))

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C C
private abbrev J := encPair R R

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem without_poly : ComputableInPolyTime (fun p : Literal Nat × Clause Nat => without p.1 p.2)
    (encPair L R) R := by
  have same := decide_eq' (snd (encPair L R) L) (fst (encPair L R) L).fst'
  exact filterWithInput (snd L R) ((bool_not.comp same).of_enc_eq fun p => by
    apply congrArg encBool
    by_cases eq : p.2 = p.1.1 <;> simp [eq])

private theorem join_poly : ComputableInPolyTime (fun p : (Clause Nat × Clause Nat) × Literal Nat =>
    join p.1.1 p.1.2 p.2) (encPair J L) R :=
  listAppend' (without_poly.comp ((snd J L).prod (fst J L).fst'))
    (without_poly.comp ((opposite_poly.comp (snd J L)).prod (fst J L).snd'))

private theorem resolve_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => resolve p.1 p.2) J C := by
  have chosen : ComputableInPolyTime (fun p : Clause Nat × Clause Nat =>
      p.1.filter (fun l => p.2.contains (opposite l))) J R :=
    filterWithInput (fst R R) (PureSweep.contains_poly.comp ((fst J L).snd'.prod (opposite_poly.comp (snd J L))))
  exact mapWithInput chosen join_poly

private theorem advance_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => advance p.1 p.2) P C := by
  have inner : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat =>
      p.1.2.flatMap (resolve p.2)) (encPair P R) C :=
    flatMapWithInput (fst P R).snd' (resolve_poly.comp ((fst (encPair P R) R).snd'.prod (snd (encPair P R) R)))
  exact listAppend' (snd C C) (flatMapWithInput (fst C C) inner)

theorem learn_poly (k : Nat) : ComputableInPolyTime (fun f => learn f k) C C := by
  induction k with
  | zero => exact id'
  | succ k ih => exact advance_poly.comp (id'.prod ih)

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) C (encOption encBool) :=
  ParityCatalog.attempt_poly.comp (learn_poly k)

end CanonicalResidual.BoundedInputResolution
