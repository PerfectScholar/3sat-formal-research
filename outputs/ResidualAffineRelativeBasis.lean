import ResidualBinaryFrameParityNative
import ResidualGuardedParityDelayedSyndromeCompactMinimal

/-! Select only the affine equations that add information to a fixed background. -/
namespace CanonicalResidual.AffineRelativeBasis

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open AffineRows (Eqn Equations)
open Cofactor (Assignment)

def step (h kept : Equations) (e : Eqn) : Equations :=
  if AffineWidthTwo.implies (kept ++ h,e) then kept else e :: kept

def select (h es : Equations) : Equations := es.foldl (step h) []

def Presents (h es chosen : Equations) : Prop :=
  ∀ a, h.Holds a → (chosen.Holds a ↔ es.Holds a)

private theorem holds_cons (e : Eqn) (g : Equations) (a : Assignment) :
    AffineSystem.Holds (e :: g) a ↔ e.Holds a ∧ g.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons]

theorem holds_append (f g : Equations) (a : Assignment) :
    (f ++ g).Holds a ↔ f.Holds a ∧ g.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

private theorem step_exact (h kept : Equations) (e : Eqn) (a : Assignment) (base : h.Holds a) :
    (step h kept e).Holds a ↔ e.Holds a ∧ kept.Holds a := by
  unfold step
  split
  · rename_i known
    exact ⟨fun hk => ⟨(AffineWidthTwo.implies_exact _ _).mp known a
      ((holds_append _ _ _).mpr ⟨hk,base⟩),hk⟩,And.right⟩
  · exact holds_cons e kept a

theorem select_exact (h es : Equations) : Presents h es (select h es) := by
  intro a ha
  have loop (todo kept : Equations) :
      (todo.foldl (step h) kept).Holds a ↔ kept.Holds a ∧ todo.Holds a := by
    induction todo generalizing kept with
    | nil => simp [AffineSystem.Holds]
    | cons e todo ih =>
      rw [List.foldl_cons,ih,step_exact h kept e a ha,holds_cons]
      tauto
  have empty : AffineSystem.Holds ([] : Equations) a := fun _ he => False.elim (List.not_mem_nil he)
  simpa only [select,empty,true_and] using loop es []

private theorem step_sublist (h kept : Equations) (e : Eqn) :
    (step h kept e).Sublist (e :: kept) := by
  unfold step
  split
  · exact (List.Sublist.refl _).cons _
  · exact List.Sublist.refl _

theorem select_sublist (h es : Equations) : (select h es).Sublist es.reverse := by
  have loop (todo kept : Equations) :
      (todo.foldl (step h) kept).Sublist (todo.reverse ++ kept) := by
    induction todo generalizing kept with
    | nil => simp
    | cons e rest ih =>
      rw [List.foldl_cons,List.reverse_cons,List.append_assoc]
      exact (ih (step h kept e)).trans ((step_sublist h kept e).append_left _)
  simpa only [select,List.append_nil] using loop es []

theorem select_length (h es : Equations) : (select h es).length ≤ es.length :=
  (select_sublist h es).length_le.trans_eq List.length_reverse

private theorem same_test {f g : Equations} (same : ∀ a, f.Holds a ↔ g.Holds a) (e : Eqn) :
    AffineWidthTwo.implies (f,e) = AffineWidthTwo.implies (g,e) := by
  apply Bool.eq_iff_iff.mpr
  rw [AffineWidthTwo.implies_exact,AffineWidthTwo.implies_exact]
  exact ⟨fun h a ha => h a ((same a).mpr ha),fun h a ha => h a ((same a).mp ha)⟩

theorem compact_append (h es : Equations) :
    GuardBasis.compact (h ++ es) = select h es ++ GuardBasis.compact h := by
  have loop (todo kept : Equations) :
      todo.foldl GuardBasis.insert (kept ++ GuardBasis.compact h) =
        todo.foldl (step h) kept ++ GuardBasis.compact h := by
    induction todo generalizing kept with
    | nil => rfl
    | cons e rest ih =>
      rw [List.foldl_cons,List.foldl_cons]
      have same : step h kept e ++ GuardBasis.compact h =
          GuardBasis.insert (kept ++ GuardBasis.compact h) e := by
        have test := same_test (f := kept ++ h) (g := kept ++ GuardBasis.compact h) (fun a =>
          (holds_append _ _ a).trans ((Iff.rfl.and (GuardBasis.compact_exact h a).symm).trans
            (holds_append _ _ a).symm)) e
        unfold step GuardBasis.insert
        rw [test]
        split <;> rfl
      rw [← same,ih]
  simpa only [GuardBasis.compact,List.foldl_append,List.nil_append,select] using loop es []

private def translatedRow (base : Assignment) (e : Eqn) : Eqn :=
  ⟨e.vars,e.rhs + Periods.linear e.vars base⟩

private def translated (base : Assignment) (es : Equations) : Equations :=
  es.map (translatedRow base)

private theorem translated_row_exact (base : Assignment) (e : Eqn) (a : Assignment) :
    (translatedRow base e).Holds a ↔ e.Holds (Quotient.shift a base) := by
  change Periods.linear e.vars a = e.rhs + Periods.linear e.vars base ↔
    Periods.linear e.vars (Quotient.shift a base) = e.rhs
  rw [Quotient.linear_shift]
  cases Periods.linear e.vars a <;> cases Periods.linear e.vars base <;> cases e.rhs <;> decide

private theorem translated_exact (base : Assignment) (g : Equations) (a : Assignment) :
    (translated base g).Holds a ↔ g.Holds (Quotient.shift a base) := by
  simp only [translated,AffineSystem.Holds,List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun _ => translated_row_exact base e a

private theorem translated_test (base : Assignment) (g : Equations) (e : Eqn) :
    AffineWidthTwo.implies (translated base g,translatedRow base e) = AffineWidthTwo.implies (g,e) := by
  apply Bool.eq_iff_iff.mpr
  rw [AffineWidthTwo.implies_exact,AffineWidthTwo.implies_exact]
  simp only [translated_exact,translated_row_exact]
  constructor
  · intro h a ha
    have used := h (Quotient.shift a base)
    rw [Quotient.shift_twice] at used
    exact used ha
  · intro h a
    exact h (Quotient.shift a base)

private theorem compact_translate (base : Assignment) (g : Equations) :
    GuardBasis.compact (translated base g) = translated base (GuardBasis.compact g) := by
  have loop (todo kept : Equations) :
      (translated base todo).foldl GuardBasis.insert (translated base kept) =
        translated base (todo.foldl GuardBasis.insert kept) := by
    induction todo generalizing kept with
    | nil => rfl
    | cons e rest ih =>
      change (translated base rest).foldl GuardBasis.insert
        (GuardBasis.insert (translated base kept) (translatedRow base e)) =
          translated base (rest.foldl GuardBasis.insert (GuardBasis.insert kept e))
      have one : GuardBasis.insert (translated base kept) (translatedRow base e) =
          translated base (GuardBasis.insert kept e) := by
        unfold GuardBasis.insert
        rw [translated_test]
        split <;> rfl
      rw [one,ih]
  exact loop g []

theorem compact_minimal (g alternative : Equations) (live : XORSAT.Satisfiable g)
    (same : ∀ a, alternative.Holds a ↔ g.Holds a) :
    (GuardBasis.compact g).length ≤ alternative.length := by
  obtain ⟨base,model⟩ := live
  have zero : (translated base g).Holds (fun _ => 0) := by
    apply (translated_exact _ _ _).mpr
    have origin : Quotient.shift (fun _ : Nat => 0) base = base := by
      funext v
      exact zero_add _
    rwa [origin]
  have equivalent (a : Assignment) :
      (translated base alternative).Holds a ↔ (GuardBasis.compact (translated base g)).Holds a :=
    (translated_exact _ _ _).trans ((same _).trans ((translated_exact _ _ _).symm.trans
      (GuardBasis.compact_exact _ _).symm))
  have result := GuardBasis.compact_rowMinimal (translated base g) zero (translated base alternative) equivalent
  rw [compact_translate] at result
  simpa only [translated,List.length_map] using result

theorem select_minimal (h es alternative : Equations) (live : XORSAT.Satisfiable (es ++ h))
    (same : Presents h es alternative) : (select h es).length ≤ alternative.length := by
  have consistent : XORSAT.Satisfiable (h ++ es) := by
    obtain ⟨a,ha⟩ := live
    exact ⟨a,(holds_append _ _ _).mpr ((holds_append _ _ _).mp ha).symm⟩
  have equivalent (a : Assignment) :
      (alternative ++ GuardBasis.compact h).Holds a ↔ (h ++ es).Holds a := by
    rw [holds_append,holds_append,GuardBasis.compact_exact]
    exact ⟨fun ⟨chosen,base⟩ => ⟨base,(same a base).mp chosen⟩,
      fun ⟨base,source⟩ => ⟨(same a base).mpr source,base⟩⟩
  have length := compact_minimal (h ++ es) (alternative ++ GuardBasis.compact h) consistent equivalent
  rw [compact_append,List.length_append,List.length_append] at length
  omega

theorem select_cap_iff (h es : Equations) (k : Nat) (live : XORSAT.Satisfiable (es ++ h)) :
    (select h es).length ≤ k ↔ ∃ chosen, chosen.length ≤ k ∧ Presents h es chosen :=
  ⟨fun fit => ⟨_,fit,select_exact h es⟩,
    fun ⟨chosen,fit,exactness⟩ => (select_minimal h es chosen live exactness).trans fit⟩

end CanonicalResidual.AffineRelativeBasis
