import ResidualPhaseRelativeBorderGuardClean
import ResidualPhaseSubclauseNative

/-! Replace a clause by a stronger resolvent before constructing its variable graph. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Learn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PhaseSubclause (removeLiteral remove_subset)
open WidthThreeProjection (subsumes)

def canDrop (f : CNF Nat) (r : Clause Nat) (l : Literal Nat) : Bool :=
  f.any fun d => subsumes (d,Unate.flip l :: removeLiteral r l)

theorem canDrop_iff {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} : canDrop f r l = true ↔
    ∃ d ∈ f, d ⊆ Unate.flip l :: removeLiteral r l := by
  simp only [canDrop,subsumes,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor <;> rintro ⟨d,hd,keeps⟩
  · exact ⟨d,hd,fun _ h => keeps _ h⟩
  · exact ⟨d,hd,fun _ h => keeps h⟩

theorem drop_exact {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (seen : r∈f)
    (witness : canDrop f r l = true) {a : Nat → Bool} (valid : f.eval a = true) :
    (removeLiteral r l).eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  have missed : ∀ x ∈ removeLiteral r l, a x.1 ≠ x.2 := by
    intro x hx good
    have passes := (Clause.eval_eq_true_iff ..).mpr ⟨x,hx,good⟩
    rw [no] at passes
    contradiction
  obtain ⟨x,hx,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid r seen)
  have eq : x = l := by
    by_contra away
    exact missed x (List.mem_filter.mpr ⟨hx,by simp [away]⟩) good
  subst x
  obtain ⟨d,hd,sub⟩ := canDrop_iff.mp witness
  obtain ⟨x,hx,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid d hd)
  rcases List.mem_cons.mp (sub hx) with rfl | inside
  · rcases l with ⟨v,b⟩
    cases b <;> simp_all [Unate.flip]
  · exact missed x inside yes

def shorten (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  (r.find? (canDrop f r)).elim r (removeLiteral r)

theorem shorten_sublist (f : CNF Nat) (r : Clause Nat) : (shorten f r).Sublist r := by
  cases h : r.find? (canDrop f r) with
  | none => simp [shorten,h]
  | some l =>
    rw [shorten,h]
    exact List.filter_sublist

theorem shorten_sound {f : CNF Nat} {r : Clause Nat} (seen : r∈f) {a : Nat → Bool}
    (valid : f.eval a=true) : (shorten f r).eval a=true := by
  cases h : r.find? (canDrop f r) with
  | none => simpa [shorten,h] using (CNF.eval_eq_true_iff ..).mp valid r seen
  | some l =>
    have yes : canDrop f r l=true := List.find?_some h
    simpa [shorten,h] using drop_exact seen yes valid

def sweep (f : CNF Nat) : CNF Nat := f.map (shorten f)

theorem sweep_eval (f : CNF Nat) (a : Nat → Bool) : (sweep f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro valid r hr
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp (valid _ (List.mem_map_of_mem hr))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(shorten_sublist f r).subset hl,on⟩
  · intro valid r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact shorten_sound hc ((CNF.eval_eq_true_iff ..).mpr valid)

theorem sublist_bits_strict {A : Type} (enc : A ↪ List Bool) {a b : List A}
    (sub : a.Sublist b) (different : a ≠ b) : (encList enc a).length < (encList enc b).length := by
  induction sub with
  | slnil => contradiction
  | cons c sub _ =>
    rw [encList_cons,List.length_append,length_frame]
    have le := length_encList_sublist enc sub
    omega
  | cons_cons c _ ih =>
    rw [encList_cons,encList_cons,List.length_append,List.length_append]
    exact Nat.add_lt_add_left (ih (fun h => different (congrArg (c :: ·) h))) _

theorem map_bits_strict {A : Type} (enc : A ↪ List Bool) {xs : List A} {F : A → A}
    (bound : ∀ x∈xs, (enc (F x)).length ≤ (enc x).length)
    (strict : ∃ x∈xs, (enc (F x)).length < (enc x).length) :
    (encList enc (xs.map F)).length < (encList enc xs).length := by
  induction xs with
  | nil => obtain ⟨x,hx,_⟩ := strict; cases hx
  | cons x xs ih =>
    have first := bound x List.mem_cons_self
    have tail (y : A) (hy : y∈xs) := bound y (List.mem_cons_of_mem _ hy)
    obtain ⟨y,used,strictly⟩ := strict
    simp only [List.map_cons,encList_cons,List.length_append,length_frame]
    rcases List.mem_cons.mp used with rfl | later
    · have next := length_encList_map_le enc enc tail
      omega
    · have next := ih tail ⟨y,later,strictly⟩
      omega

private theorem shorten_bits (f : CNF Nat) (r : Clause Nat) :
    (BatchBinary.encRow (shorten f r)).length ≤ (BatchBinary.encRow r).length :=
  length_encList_sublist BatchBinary.encLit (shorten_sublist f r)

private theorem shorten_bits_lt {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hit : r.find? (canDrop f r) = some l) :
    (BatchBinary.encRow (shorten f r)).length < (BatchBinary.encRow r).length := by
  apply sublist_bits_strict BatchBinary.encLit (shorten_sublist f r)
  intro same
  have used := List.mem_of_find?_eq_some hit
  have off : l ∉ shorten f r := by simp [shorten,hit,removeLiteral]
  exact off (same.symm ▸ used)

theorem sweep_bits (f : CNF Nat) : Minimum.bits (sweep f) ≤ Minimum.bits f :=
  length_encList_map_le BatchBinary.encRow BatchBinary.encRow (fun r _ => shorten_bits f r)

theorem sweep_strict {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (row : r∈f) (present : l∈r)
    (found : canDrop f r l = true) : Minimum.bits (sweep f) < Minimum.bits f := by
  cases h : r.find? (canDrop f r) with
  | none =>
    have denied := List.find?_eq_none.mp h l present
    rw [found] at denied
    contradiction
  | some v =>
    exact map_bits_strict BatchBinary.encRow (fun c _ => shorten_bits f c) ⟨r,row,shorten_bits_lt h⟩

def Ready (f : CNF Nat) : Prop := ∀ r∈f, ∀ l∈r, canDrop f r l = false

theorem sweep_fixed_iff (f : CNF Nat) : sweep f = f ↔ Ready f := by
  constructor
  · intro same r hr l hl
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have falls := sweep_strict hr hl yes
    rw [same] at falls
    exact (Nat.lt_irrefl _) falls
  · intro ready
    have same : f.map (shorten f) = f.map id := List.map_congr_left (fun r hr => by
      have none : r.find? (canDrop f r) = none := List.find?_eq_none.mpr (fun l hl => by simp [ready r hr l hl])
      simp [shorten,none])
    exact same.trans (List.map_id f)

def step (f : CNF Nat) : CNF Nat := GuardObstruction.clean (sweep f)

theorem step_eval (f : CNF Nat) (a : Nat → Bool) : (step f).eval a = f.eval a :=
  (GuardObstruction.clean_eval _ a).trans (sweep_eval f a)

theorem step_bits (f : CNF Nat) : Minimum.bits (step f) ≤ Minimum.bits f :=
  (GuardObstruction.clean_size _).trans (sweep_bits f)

theorem clean_sublist (f : CNF Nat) : (GuardObstruction.clean f).Sublist f :=
  (show (GuardObstruction.clean f).Sublist (Obstruction.strip f) from List.filter_sublist).trans
    (show (Obstruction.strip f).Sublist f from List.filter_sublist)

theorem step_descends {f : CNF Nat} (moves : step f ≠ f) : Minimum.bits (step f) < Minimum.bits f := by
  by_cases stable : Ready f
  · have same : sweep f = f := (sweep_fixed_iff f).mpr stable
    rw [step,same] at moves ⊢
    exact sublist_bits_strict BatchBinary.encRow (clean_sublist f) moves
  · unfold Ready at stable
    push Not at stable
    obtain ⟨r,hr,l,hl,found⟩ := stable
    exact (GuardObstruction.clean_size _).trans_lt (sweep_strict hr hl (Bool.eq_true_of_not_eq_false found))

theorem step_fixed_iff (f : CNF Nat) : step f = f ↔ Ready f ∧ GuardObstruction.clean f = f := by
  constructor
  · intro same
    have ready : Ready f := by
      intro r hr l hl
      apply Bool.eq_false_of_not_eq_true
      intro found
      have less := (GuardObstruction.clean_size (sweep f)).trans_lt (sweep_strict hr hl found)
      change Minimum.bits (step f) < Minimum.bits f at less
      rw [same] at less
      exact (Nat.lt_irrefl _) less
    exact ⟨ready,by simpa only [step,(sweep_fixed_iff f).mpr ready] using same⟩
  · rintro ⟨ready,done⟩
    simpa only [step,(sweep_fixed_iff f).mpr ready] using done

def run (f : CNF Nat) : CNF Nat := step^[Minimum.bits f] f

private theorem iterate_fixed (k : Nat) (f : CNF Nat) (enough : Minimum.bits f ≤ k) :
    step (step^[k] f) = step^[k] f := by
  induction k generalizing f with
  | zero =>
    by_contra moves
    have drops := step_descends (f := f) moves
    omega
  | succ k ih =>
    by_cases same : step f = f
    · simpa only [Function.iterate_fixed same] using same
    · have drops := step_descends same
      rw [Function.iterate_succ_apply]
      exact ih (step f) (by omega)

theorem run_fixed (f : CNF Nat) : Ready (run f) ∧ GuardObstruction.clean (run f) = run f :=
  (step_fixed_iff _).mp (iterate_fixed _ _ le_rfl)

theorem run_eval (f : CNF Nat) (a : Nat → Bool) : (run f).eval a = f.eval a := by
  have exactAt (k : Nat) : (step^[k] f).eval a = f.eval a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step_eval,ih]
  exact exactAt _

end CanonicalResidual.ProjectionWidth.RelativeBorder.Learn
