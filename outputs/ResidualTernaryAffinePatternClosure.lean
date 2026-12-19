import ResidualTernaryAffinePatternCover

/-! Keep newly proved short equations and reuse them in later scoped pattern tests. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport
open SemanticJointPivot (Binary)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact)

def seed (f : Form) : Equations :=
  (ParityCatalog.extract f ++ QuotientParity.recovered f []) ++ fromBinary f.distinctVars (SignedSaturation.smallRows f)

theorem seed_sound {f : Form} {a : Assignment} (model : f.eval a = true) : (seed f).Holds a := by
  have first := ((ParityCatalog.extract_exact f a).mp model).1
  have second := QuotientParity.recovered_sound model (show CNF.eval a ([] : Form) = true by rfl)
  have narrow : Binary (SignedSaturation.smallRows f) := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have core : (SignedSaturation.smallRows f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  exact (holds_append _ _ _).mpr ⟨(holds_append _ _ _).mpr ⟨first,second⟩,
    fun _ used => ((fromBinary_exact narrow).mp used).2 a core⟩

abbrev Plan := Context × Equations

def plan (f : Form) : Plan := ((seed f,f),catalog f.distinctVars)

def teach (p : Plan) (known : Equations) : Equations :=
  let frame := p.1.1 ++ known
  p.2.filter fun e => known.contains e || inspect (frame,p.1.2) e

def rounds (f : Form) (n : Nat) : Equations := (teach (plan f))^[n] []

def close (f : Form) : Equations := rounds f (plan f).2.length

def system (f : Form) : Equations := seed f ++ close f

theorem rounds_bound (f : Form) (n : Nat) : (rounds f n).Sublist (catalog f.distinctVars) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    change ((teach (plan f))^[n+1] []).Sublist _
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

private theorem teach_grows {p : Plan} {es : Equations} (sub : es.Sublist p.2) : es.Sublist (teach p es) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨es,sub,(List.filter_eq_self.mpr ?_).symm⟩
  exact fun _ he => Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr he))

theorem rounds_grow (f : Form) {m n : Nat} (le : m ≤ n) : (rounds f m).Sublist (rounds f n) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ ih =>
    apply ih.trans
    change (rounds f j).Sublist ((teach (plan f))^[j+1] [])
    rw [Function.iterate_succ_apply']
    exact teach_grows (p := plan f) (rounds_bound f j)

private theorem fixed_after (p : Plan) (n : Nat) (es : Equations) (sub : es.Sublist p.2)
    (fuel : p.2.length ≤ es.length+n) :
    teach p ((teach p)^[n] es) = (teach p)^[n] es := by
  induction n generalizing es with
  | zero =>
    change teach p es = es
    have goes := teach_grows (p := p) sub
    have hi : (teach p es).length ≤ p.2.length := List.length_filter_le .. 
    exact (goes.eq_of_length (by have := goes.length_le; omega)).symm
  | succ n ih =>
    by_cases done : teach p es = es
    · rwa [Function.iterate_fixed done]
    · have goes := teach_grows (p := p) sub
      have rises : es.length < (teach p es).length := by
        by_contra! neg
        exact done (goes.eq_of_length (Nat.le_antisymm goes.length_le neg)).symm
      rw [Function.iterate_succ_apply]
      exact ih _ List.filter_sublist (by omega)

theorem close_fixed (f : Form) : teach (plan f) (close f) = close f :=
  fixed_after (plan f) _ [] (List.nil_sublist _) (by simp)

theorem rounds_sound (f : Form) (n : Nat) (a : Assignment) (model : f.eval a = true) :
    (rounds f n).Holds a := by
  induction n with
  | zero => exact fun _ e => (List.not_mem_nil e).elim
  | succ n ih =>
    change (((teach (plan f))^[n+1] [])).Holds a
    rw [Function.iterate_succ_apply']
    intro e present
    obtain ⟨listed,why⟩ := List.mem_filter.mp present
    have test : (rounds f n).contains e = true ∨ inspect (seed f ++ rounds f n,f) e = true := Bool.or_eq_true_iff.mp why
    rcases test with old | learned
    · exact ih e (List.contains_iff_mem.mp old)
    · exact inspect_sound (catalog_width listed) learned ((holds_append _ _ _).mpr ⟨seed_sound model,ih⟩) model

theorem system_sound {f : Form} {a : Assignment} (model : f.eval a = true) : (system f).Holds a :=
  (holds_append _ _ _).mpr ⟨seed_sound model,rounds_sound f _ a model⟩

theorem first_learns {f : Form} {e : Eqn} (offered : e ∈ catalog f.distinctVars)
    (hit : inspect (seed f,f) e = true) : e ∈ rounds f 1 := by
  change e ∈ teach (plan f) []
  exact List.mem_filter.mpr ⟨offered,Bool.or_eq_true_iff.mpr (.inr (by simpa only [plan,List.append_nil] using hit))⟩

theorem first_in_system {f : Form} {e : Eqn} (offered : e ∈ catalog f.distinctVars)
    (hit : inspect (seed f,f) e = true) : e ∈ system f := by
  have room : 1 ≤ (plan f).2.length := by
    change 1 ≤ (catalog f.distinctVars).length
    rw [catalog_count]
    omega
  exact List.mem_append_right _ ((rounds_grow f room).subset (first_learns offered hit))

def finish (f : Form) (s : Equations) : Option Bool :=
  if !XORSAT.solve s then some false
  else if f.all (affineImplies s) then some true else none

theorem finish_exact {f : Form} {s : Equations} (sound : ∀ a, f.eval a = true → s.Holds a)
    {b : Bool} (ok : finish f s = some b) : b = true ↔ f.Satisfiable := by
  cases sat : XORSAT.solve s
  · have value : b = false := by simpa [finish,sat,eq_comm] using ok
    simp only [value,Bool.false_eq_true,false_iff]
    rintro ⟨a,model⟩
    have good := (XORSAT.solve_eq_true_iff _).mpr ⟨a,sound a model⟩
    simp [sat] at good
  · cases full : f.all (affineImplies s)
    · simp [finish,sat,full] at ok
    · have value : b = true := by simpa [finish,sat,full,eq_comm] using ok
      obtain ⟨a,yes⟩ := (XORSAT.solve_eq_true_iff _).mp sat
      simp only [value,true_iff]
      exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        (affineImplies_exact s r).mp (List.all_eq_true.mp full r hr) a yes)⟩

def checked (f : Form) : Option Bool := finish f (system f)

theorem checked_exact {f : Form} {b : Bool} (ok : checked f = some b) : b = true ↔ f.Satisfiable :=
  finish_exact (fun _ => system_sound) ok

theorem checked_rejects {f : Form} (dead : XORSAT.solve (system f) = false) : checked f = some false := by
  simp [checked,finish,dead]

def attempt (f : Form) : Option Bool := checked (legalize f)

theorem attempt_exact {f : Form} {b : Bool} (ok : attempt f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (checked_exact ok).trans (legalize_exact f)

def decideCNF (k cap : Nat) (f : Form) : Option Bool :=
  (attempt f).orElse fun _ => QuotientParity.decideCNF k cap f

theorem decideCNF_exact (k cap : Nat) {f : Form} {b : Bool} (ok : decideCNF k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none => exact QuotientParity.decideCNF_exact k cap f (by simpa [decideCNF,h] using ok)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using ok
    exact (eq ▸ attempt_exact h)

theorem decides_fallback (k cap : Nat) {f : Form} {b : Bool}
    (ok : QuotientParity.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases h : attempt f with
  | none => simpa [decideCNF,h] using ok
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (QuotientParity.decideCNF_exact k cap f ok).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover
