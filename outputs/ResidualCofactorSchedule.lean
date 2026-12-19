import ResidualPhaseChoice

/-! Exact general cofactor selection, with the source shared across recursive contexts. -/
namespace CanonicalResidual.PhaseJoin.Cofactor

abbrev Assignment := Nat → Bool
abbrev Predicate := Assignment → Bool

def restrict (f : Predicate) (v : Nat) (b : Bool) : Predicate :=
  fun a => f (Function.update a v b)

def select (f : Predicate) (v : Nat) : Predicate := restrict f v true

def eliminate (f : Predicate) (v : Nat) : Predicate :=
  fun a => f (Function.update a v (select f v a))

theorem select_congr (f : Predicate) (v : Nat) {a b : Assignment} (same : ∀ w, w ≠ v → a w = b w) :
    select f v a = select f v b := by
  unfold select restrict
  congr 1
  funext w
  by_cases atPivot : w = v
  · simp [atPivot]
  · simpa only [Function.update_of_ne atPivot] using same w atPivot

theorem eliminate_eq (f : Predicate) (v : Nat) (a : Assignment) :
    eliminate f v a = (restrict f v true a || restrict f v false a) := by
  unfold eliminate select
  cases h : restrict f v true a
  · rfl
  · change restrict f v true a = (true || restrict f v false a)
    exact h

theorem select_preserves (f : Predicate) (v : Nat) {a : Assignment} (model : f a = true) :
    f (Function.update a v (select f v a)) = true := by
  change eliminate f v a = true
  rw [eliminate_eq]
  have original : restrict f v (a v) a = true := by rwa [restrict,Function.update_eq_self]
  cases h : a v <;> simp_all

def project (f : Predicate) : List Nat → Predicate
  | [] => f
  | v::rest => eliminate (project f rest) v

def AgreesOutside (vs : List Nat) (a b : Assignment) : Prop := ∀ w, w ∉ vs → a w = b w

theorem split_witness (f : Predicate) (v : Nat) (rest : List Nat) (a : Assignment) :
    (∃ b, AgreesOutside (v::rest) b a ∧ f b = true) ↔
      ∃ bit : Bool, ∃ b, AgreesOutside rest b (Function.update a v bit) ∧ f b = true := by
  constructor
  · rintro ⟨b,same,model⟩
    refine ⟨b v,b,fun w keeps => ?_,model⟩
    by_cases atPivot : w = v
    · simp [atPivot]
    · rw [Function.update_of_ne atPivot]
      exact same w (fun seen => (List.mem_cons.mp seen).elim atPivot keeps)
  · rintro ⟨bit,b,same,model⟩
    refine ⟨b,fun w off => ?_,model⟩
    have apart : w ≠ v := fun eq => off (List.mem_cons.mpr (.inl eq))
    exact (same w (fun seen => off (List.mem_cons_of_mem _ seen))).trans (Function.update_of_ne apart bit a)

theorem project_exact (f : Predicate) (vs : List Nat) (a : Assignment) :
    project f vs a = true ↔ ∃ b, AgreesOutside vs b a ∧ f b = true := by
  induction vs generalizing a with
  | nil =>
    constructor
    · exact fun h => ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨b,same,model⟩
      have eq : b = a := funext (fun w => same w List.not_mem_nil)
      exact eq ▸ model
  | cons v rest ih =>
    simp only [project,eliminate_eq,Bool.or_eq_true,restrict,ih]
    rw [split_witness f v rest a,Bool.exists_bool]
    exact or_comm

/-! The recursive code and source are shared. Its count records actual source evaluations. -/

def run (f : Predicate) : List Nat → Assignment → Option Assignment × Nat
  | [], a => (if f a then some a else none,1)
  | v::rest, a =>
    let high := run f rest (Function.update a v true)
    if high.1.isSome then high else
      let low := run f rest (Function.update a v false)
      (low.1,high.2 + low.2)

theorem run_decides (f : Predicate) (vs : List Nat) (a : Assignment) :
    (run f vs a).1.isSome = project f vs a := by
  induction vs generalizing a with
  | nil => cases h : f a <;> simp [run,project,h]
  | cons v rest ih =>
    simp only [run,project,eliminate_eq,restrict]
    by_cases high : (run f rest (Function.update a v true)).1.isSome = true
    · rw [ite_eq_left high,← ih,high]
      rfl
    · have off := Bool.eq_false_iff.mpr high
      rw [ite_eq_right high,← ih,off]
      exact ih _

theorem run_model {f : Predicate} {vs : List Nat} {a b : Assignment} (found : (run f vs a).1 = some b) :
    AgreesOutside vs b a ∧ f b = true := by
  induction vs generalizing a with
  | nil =>
    have good : f a = true := by by_contra h; simp [run,h] at found
    have eq : a = b := by simpa [run,good] using found
    subst b
    exact ⟨fun _ _ => rfl,good⟩
  | cons v rest ih =>
    have lift (bit : Bool) (exactStep : AgreesOutside rest b (Function.update a v bit) ∧ f b = true) :
        AgreesOutside (v::rest) b a ∧ f b = true := by
      refine ⟨fun w kept => ?_,exactStep.2⟩
      have away : w ≠ v := fun eq => kept (List.mem_cons.mpr (.inl eq))
      exact (exactStep.1 w (fun seen => kept (List.mem_cons_of_mem _ seen))).trans (Function.update_of_ne away bit a)
    by_cases high : (run f rest (Function.update a v true)).1.isSome = true
    · exact lift true (ih (by simpa only [run,ite_eq_left high] using found))
    · exact lift false (ih (by simpa only [run,ite_eq_right high] using found))

theorem run_calls_le (f : Predicate) (vs : List Nat) (a : Assignment) :
    (run f vs a).2 ≤ 2^vs.length := by
  induction vs generalizing a with
  | nil => simp [run]
  | cons v rest ih =>
    have top := ih (Function.update a v true)
    have bottom := ih (Function.update a v false)
    simp only [run,List.length_cons,pow_succ]
    split <;> omega

theorem run_failed_calls {f : Predicate} {vs : List Nat} {a : Assignment}
    (failed : (run f vs a).1 = none) : (run f vs a).2 = 2^vs.length := by
  induction vs generalizing a with
  | nil => rfl
  | cons v rest ih =>
    cases top : (run f rest (Function.update a v true)).1 with
    | some b => simp [run,top] at failed
    | none =>
      have bottom : (run f rest (Function.update a v false)).1 = none := by simpa [run,top] using failed
      simp only [run,top,Option.isSome_none,Bool.false_eq_true,ite_false,
        List.length_cons,pow_succ,ih top,ih bottom]
      omega

theorem run_last_calls {f : Predicate} {vs : List Nat} {a : Assignment} (uniqueNames : vs.Nodup)
    (last : ∀ b, AgreesOutside vs b a → (f b = true ↔ ∀ v ∈ vs, b v = false)) :
    (run f vs a).2 = 2^vs.length := by
  induction vs generalizing a with
  | nil => rfl
  | cons v rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniqueNames
    have top : (run f rest (Function.update a v true)).1 = none := by
      cases h : (run f rest (Function.update a v true)).1 with
      | none => rfl
      | some b =>
        obtain ⟨same,model⟩ := run_model h
        have outside : AgreesOutside (v::rest) b a := by
          intro w kept
          have apart : w ≠ v := fun eq => kept (List.mem_cons.mpr (.inl eq))
          exact (same w (fun seen => kept (List.mem_cons_of_mem _ seen))).trans (Function.update_of_ne apart true a)
        have impossible := ((last b outside).mp model v List.mem_cons_self).symm.trans (same v fresh)
        simp at impossible
    have low : ∀ b, AgreesOutside rest b (Function.update a v false) →
        (f b = true ↔ ∀ w ∈ rest, b w = false) := by
      intro b same
      have outside : AgreesOutside (v::rest) b a := by
        intro w kept
        have apart : w ≠ v := fun eq => kept (List.mem_cons.mpr (.inl eq))
        exact (same w (fun seen => kept (List.mem_cons_of_mem _ seen))).trans (Function.update_of_ne apart false a)
      have stable : b v = false := by simpa using same v fresh
      rw [last b outside]
      exact ⟨fun all w hw => all w (List.mem_cons_of_mem _ hw),fun suffix w hw =>
        (List.mem_cons.mp hw).elim (fun eq => eq.symm ▸ stable) (suffix w)⟩
    have result := ih tail low
    simp only [run,top,Option.isSome_none,Bool.false_eq_true,ite_false,List.length_cons,pow_succ,
      run_failed_calls top,result]
    omega

end CanonicalResidual.PhaseJoin.Cofactor

#print axioms CanonicalResidual.PhaseJoin.Cofactor.eliminate_eq
#print axioms CanonicalResidual.PhaseJoin.Cofactor.project_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.run_decides
#print axioms CanonicalResidual.PhaseJoin.Cofactor.run_model
#print axioms CanonicalResidual.PhaseJoin.Cofactor.run_last_calls
