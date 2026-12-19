import ResidualSharedXORBinaryFeedbackNative

/-! Infer a short clause from a pair of factors using their two lists of three alternatives. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits)
open BinaryCover (Wide)
open PrivateXORProjection (Loads)
open ConsequenceClosure (mem_shortWords)
open Unate (flip)

abbrev Query := CNF Nat × Clause Nat
abbrev Request := Query × (Loads × Loads)

def blockedPair (p : Request) : Bool :=
  (terms p.2.1).all fun l => (terms p.2.2).all fun r =>
    BinaryAffine.blocked p.1.1 ((l ++ r) ++ p.1.2)

theorem blockedPair_exact {base : CNF Nat} {names target : Clause Nat} {left right : Loads}
    (wide : Wide base) (ls : ∀ t ∈ terms left, BinaryCover.signedScope names t)
    (rs : ∀ t ∈ terms right, BinaryCover.signedScope names t) (scope : target ⊆ names) :
    blockedPair ((BinaryAffine.summary base names,target.map flip),(left,right)) = true ↔
      ∀ a, base.eval a = true → PrivateXORProjection.factor left a = true →
        PrivateXORProjection.factor right a = true → target.eval a = true := by
  have clause (l r : Clause Nat) (hl : l ∈ terms left) (hr : r ∈ terms right) :=
    BinaryAffine.summary_blocks_iff wide (names := names) (pins := (l ++ r) ++ target.map flip) (by
      intro pin used
      rcases List.mem_append.mp used with inside | denial
      · rcases List.mem_append.mp inside with inL | inR
        · exact (ls l hl pin inL).2
        · exact (rs r hr pin inR).2
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp denial
        rw [BinaryAffine.flip_involutive]
        exact scope hk)
  simp only [blockedPair,List.all_eq_true]
  constructor
  · intro all a alive modelL modelR
    obtain ⟨l,hl,pickedL⟩ := (factor_true left a).mp modelL
    obtain ⟨r,hr,pickedR⟩ := (factor_true right a).mp modelR
    cases denial : target.eval a
    · have wrong := (BinaryAffine.pins_miss target a).mpr denial
      have fit : Fits a ((l ++ r) ++ target.map flip) := by
        intro pin used
        rcases List.mem_append.mp used with inside | outside
        · rcases List.mem_append.mp inside with inL | inR
          · exact (Literal.eval_eq_true_iff ..).mp (pickedL pin inL)
          · exact (Literal.eval_eq_true_iff ..).mp (pickedR pin inR)
        · exact wrong pin outside
      exact ((clause l r hl hr).mp (all l hl r hr) ⟨a,alive,fit⟩).elim
    · rfl
  · intro proof l hl r hr
    apply (clause l r hl hr).mpr
    rintro ⟨a,alive,fit⟩
    have modelL := (factor_true left a).mpr ⟨l,hl,fun pin used =>
      (Literal.eval_eq_true_iff ..).mpr
        (fit _ (List.mem_append_left _ (List.mem_append_left _ used)))⟩
    have modelR := (factor_true right a).mpr ⟨r,hr,fun pin used =>
      (Literal.eval_eq_true_iff ..).mpr
        (fit _ (List.mem_append_left _ (List.mem_append_right _ used)))⟩
    have denial := (BinaryAffine.pins_miss target a).mp (fun pin used =>
      fit _ (List.mem_append_right _ used))
    exact Bool.false_ne_true (denial.symm.trans (proof a alive modelL modelR))

def anyPair (p : Query × List Loads) : Bool :=
  p.2.any fun l => p.2.any fun r => blockedPair (p.1,(l,r))

def eligible (p : (State × CNF Nat) × Clause Nat) : Bool :=
  (!(p.1.2.contains p.2)) && anyPair ((p.1.2,p.2.map flip),p.1.1.2)

def pick (s : State) (t : CNF Nat) : Option (Clause Nat) :=
  (catalog s).find? (fun r => eligible ((s,t),r))

def step (p : State × CNF Nat) : CNF Nat :=
  match pick p.1 p.2 with
  | none => p.2
  | some r => update ((BinaryCover.alphabet p.1,p.2),r)

theorem eligible_exact {s : State} {t : CNF Nat} {r : Clause Nat}
    (wide : Wide s.1.2) (good : Valid s t) (listed : r ∈ catalog s) :
    eligible ((s,t),r) = true ↔ r ∉ t ∧
      ∃ f ∈ s.2, ∃ g ∈ s.2, ∀ a, (frame s t).eval a = true → PrivateXORProjection.factor f a = true →
        PrivateXORProjection.factor g a = true → r.eval a = true := by
  simp only [eligible,Bool.and_eq_true,anyPair,List.any_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff]
  refine and_congr (not_congr List.contains_iff_mem) ?_
  constructor <;> rintro ⟨f,hf,g,hg,tested⟩ <;> refine ⟨f,hf,g,hg,?_⟩
  · rw [good.exactTable] at tested
    exact (blockedPair_exact (frame_width wide good.cap)
      (fun p hp => BinaryCover.alphabet_scope hf hp) (fun p hp => BinaryCover.alphabet_scope hg hp)
      (mem_shortWords.mp listed).2).mp tested
  · rw [good.exactTable]
    exact (blockedPair_exact (frame_width wide good.cap)
      (fun p hp => BinaryCover.alphabet_scope hf hp) (fun p hp => BinaryCover.alphabet_scope hg hp)
      (mem_shortWords.mp listed).2).mpr tested

theorem picked_data {s : State} {t : CNF Nat} {r : Clause Nat} (hit : pick s t = some r) :
    r ∈ catalog s ∧ eligible ((s,t),r) = true :=
  ⟨List.mem_of_find?_eq_some hit,List.find?_some (p := fun c => eligible ((s,t),c)) hit⟩

theorem step_sublist {s : State} {t : CNF Nat} (cap : t.Sublist (catalog s)) :
    (step (s,t)).Sublist (catalog s) := by
  unfold step
  split
  · exact cap
  · exact List.filter_sublist

theorem step_valid {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t) :
    Valid s (step (s,t)) := by
  cases hit : pick s t with
  | none => simpa only [step,hit] using good
  | some r =>
    have data := picked_data hit
    obtain ⟨_,f,hf,g,hg,proved⟩ := (eligible_exact wide good data.1).mp data.2
    have sound (a : Nat → Bool) (h : Holds s a) : r.eval a = true :=
      proved a (frame_eval.mpr ⟨h.1.2,good.sound a h⟩) (h.2 f hf) (h.2 g hg)
    simpa only [step,hit] using update_valid wide good data.1 sound

theorem step_contains {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t) :
    t ⊆ step (s,t) := by
  cases hit : pick s t with
  | none => simpa only [step,hit] using List.Subset.refl t
  | some r =>
    intro c hc
    simpa only [step,hit] using updated_contains wide good (picked_data hit).1 (Or.inr hc)

theorem picked_inserted {s : State} {t : CNF Nat} {r : Clause Nat} (wide : Wide s.1.2)
    (good : Valid s t) (hit : pick s t = some r) : r ∈ step (s,t) := by
  simpa only [step,hit] using updated_contains wide good (picked_data hit).1 (Or.inl rfl)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs
