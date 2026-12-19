import ResidualSharedXORBinaryCoverNative

/-! Learn short clauses from whole factors and update the exact binary table by conditioning. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open BoundaryStates (Fits)
open BinaryCover (Wide)
open PrivateXORProjection (Loads)
open ConsequenceClosure (shortWords mem_shortWords)
open Unate (flip)

abbrev Probe := (CNF Nat × Loads) × Clause Nat
abbrev Update := (Clause Nat × CNF Nat) × Clause Nat

def test (p : Probe) : Bool :=
  (terms p.1.2).all fun t => BinaryAffine.blocked p.1.1 (t ++ p.2.map flip)

theorem test_exact {b : CNF Nat} {alphabet r : Clause Nat} {f : Loads} (wide : Wide b)
    (hs : ∀ t ∈ terms f, BinaryCover.signedScope alphabet t) (hr : r ⊆ alphabet) :
    test ((BinaryAffine.summary b alphabet,f),r) = true ↔
      ∀ a, b.eval a = true → PrivateXORProjection.factor f a = true → r.eval a = true := by
  have failure (t : Clause Nat) (ht : t ∈ terms f) :=
    BinaryAffine.summary_blocks_iff wide (names := alphabet) (pins := t ++ r.map flip) (by
      intro l hl
      rcases List.mem_append.mp hl with old | denial
      · exact (hs t ht l old).2
      · obtain ⟨l,seen,rfl⟩ := List.mem_map.mp denial
        rw [BinaryAffine.flip_involutive]
        exact hr seen)
  rw [test,List.all_eq_true]
  constructor
  · intro tests a frame factorModel
    obtain ⟨t,ht,hits⟩ := (factor_true f a).mp factorModel
    cases value : r.eval a
    · have fitsLeft : Fits a t := fun l hl => (Literal.eval_eq_true_iff ..).mp (hits l hl)
      have fitsRight := (BinaryAffine.pins_miss r a).mpr value
      have fit : Fits a (t ++ r.map flip) := fun l hl => (List.mem_append.mp hl).elim (fitsLeft l) (fitsRight l)
      exact ((failure t ht).mp (tests t ht) ⟨a,frame,fit⟩).elim
    · rfl
  · intro valid t ht
    apply (failure t ht).mpr
    rintro ⟨a,frame,fit⟩
    have factorModel := (factor_true f a).mpr ⟨t,ht,fun l hl =>
      (Literal.eval_eq_true_iff ..).mpr (fit _ (List.mem_append_left _ hl))⟩
    have denied := (BinaryAffine.pins_miss r a).mp (fun l hl => fit _ (List.mem_append_right _ hl))
    exact Bool.false_ne_true (denied.symm.trans (valid a frame factorModel))

def update (p : Update) : CNF Nat :=
  (shortWords p.1.1 2).filter (BinaryAffine.localTest p.1.2 p.2)

theorem summary_mem {b : CNF Nat} (wide : Wide b) {alphabet r : Clause Nat} :
    r ∈ BinaryAffine.summary b alphabet ↔
      r ∈ shortWords alphabet 2 ∧ ∀ a, b.eval a = true → r.eval a = true := by
  rw [BinaryAffine.summary,List.mem_filter,JointPivot.implies_spec b [r] wide]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]

theorem summary_congr {b c : CNF Nat} (wb : Wide b) (wc : Wide c)
    (same : ∀ a, b.eval a = true ↔ c.eval a = true) (alphabet : Clause Nat) :
    BinaryAffine.summary b alphabet = BinaryAffine.summary c alphabet := by
  unfold BinaryAffine.summary
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  rw [JointPivot.implies_spec b [r] wb,JointPivot.implies_spec c [r] wc]
  exact ⟨fun h a ha => h a ((same a).mpr ha),fun h a ha => h a ((same a).mp ha)⟩

theorem update_summary {b : CNF Nat} {alphabet r : Clause Nat} (wide : Wide b)
    (wr : r.length ≤ 2) (scope : ∀ l ∈ r, flip l ∈ alphabet) :
    update ((alphabet,BinaryAffine.summary b alphabet),r) = BinaryAffine.summary (r::b) alphabet := by
  have wider : Wide (r::b) := fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq.symm ▸ wr) (wide s)
  unfold update
  conv_rhs => unfold BinaryAffine.summary
  apply List.filter_congr
  intro c used
  apply Bool.eq_iff_iff.mpr
  rw [BinaryAffine.localTest_exact wide scope (mem_shortWords.mp used).2,JointPivot.implies_spec (r::b) [c] wider]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨fun h a ha => h a ha.2 ha.1,fun h a hb hr => h a ⟨hr,hb⟩⟩

def catalog (s : State) : CNF Nat := shortWords (BinaryCover.alphabet s) 2

def frame (s : State) (table : CNF Nat) : CNF Nat := s.1.2 ++ table

def seed (s : State) : CNF Nat := BinaryCover.relation s

def eligible (p : (State × CNF Nat) × Clause Nat) : Bool :=
  (!(p.1.2.contains p.2)) && p.1.1.2.any (fun f => test ((p.1.2,f),p.2))

def first (s : State) (table : CNF Nat) : Option (Clause Nat) :=
  (catalog s).find? (fun r => eligible ((s,table),r))

def step (p : State × CNF Nat) : CNF Nat :=
  match first p.1 p.2 with
  | none => p.2
  | some r => update ((BinaryCover.alphabet p.1,p.2),r)

theorem catalog_width {s : State} {r : Clause Nat} (used : r ∈ catalog s) : r.length ≤ 2 :=
  (mem_shortWords.mp used).1

theorem alphabet_flip {s : State} {l : Literal Nat} (used : l ∈ BinaryCover.alphabet s) :
    flip l ∈ BinaryCover.alphabet s := by
  have past := List.mem_append.mp (List.mem_dedup.mp used)
  apply List.mem_dedup.mpr
  rcases past with old | flipped
  · exact List.mem_append_right _ (List.mem_map_of_mem old)
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp flipped
    rw [BinaryAffine.flip_involutive]
    exact List.mem_append_left _ hk

theorem seed_sublist (s : State) : (seed s).Sublist (catalog s) := List.filter_sublist

theorem step_sublist {s : State} {table : CNF Nat} (cap : table.Sublist (catalog s)) :
    (step (s,table)).Sublist (catalog s) := by
  unfold step
  split
  · exact cap
  · exact List.filter_sublist

theorem frame_width {s : State} {t : CNF Nat} (wide : Wide s.1.2)
    (cap : t.Sublist (catalog s)) : Wide (frame s t) := by
  intro r hr
  rcases List.mem_append.mp hr with orig | added
  · exact wide r orig
  · exact catalog_width (cap.subset added)

theorem frame_eval {s : State} {t : CNF Nat} {a : Nat → Bool} :
    (frame s t).eval a = true ↔ s.1.2.eval a = true ∧ t.eval a = true := by
  simp only [frame,CNF.eval_append,Bool.and_eq_true]

structure Valid (s : State) (t : CNF Nat) : Prop where
  cap : t.Sublist (catalog s)
  exactTable : t = BinaryAffine.summary (frame s t) (BinaryCover.alphabet s)
  sound : ∀ a, Holds s a → t.eval a = true

theorem seed_valid {s : State} (wide : Wide s.1.2) : Valid s (seed s) := by
  have models (a : Nat → Bool) (original : s.1.2.eval a = true) : (seed s).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact ((summary_mem wide).mp hr).2 a original
  refine ⟨seed_sublist _,?_,fun a h => models a h.1.2⟩
  apply summary_congr wide (frame_width wide (seed_sublist s))
  intro a
  exact ⟨fun h => frame_eval.mpr ⟨h,models a h⟩,fun h => (frame_eval.mp h).1⟩

theorem eligible_sound {s : State} {t : CNF Nat} {r : Clause Nat}
    (wide : Wide s.1.2) (valid : Valid s t) (listed : r ∈ catalog s)
    (hit : eligible ((s,t),r) = true) (a : Nat → Bool) (model : Holds s a) :
    r.eval a = true := by
  obtain ⟨f,hf,entails⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).2
  have exact' := test_exact (frame_width wide valid.cap) (fun u hu => BinaryCover.alphabet_scope hf hu)
    (mem_shortWords.mp listed).2
  rw [valid.exactTable] at entails
  exact exact'.mp entails a (frame_eval.mpr ⟨model.1.2,valid.sound a model⟩) (model.2 f hf)

private theorem found_data {s : State} {t : CNF Nat} {r : Clause Nat} (hit : first s t = some r) :
    r ∈ catalog s ∧ eligible ((s,t),r) = true :=
  ⟨List.mem_of_find?_eq_some hit,List.find?_some (p := fun c => eligible ((s,t),c)) hit⟩

private theorem first_missing {s : State} {t : CNF Nat} {r : Clause Nat} (hit : first s t = some r) :
    r ∉ t := by
  have h := (Bool.and_eq_true_iff.mp (found_data hit).2).1
  intro seen
  rw [List.contains_iff_mem.mpr seen] at h
  exact Bool.false_ne_true h

theorem inserted_table {s : State} {t : CNF Nat} {r : Clause Nat}
    (wide : Wide s.1.2) (valid : Valid s t) (listed : r ∈ catalog s) :
    update ((BinaryCover.alphabet s,t),r) =
      BinaryAffine.summary (r :: frame s t) (BinaryCover.alphabet s) := by
  let names := BinaryCover.alphabet s
  calc
    update ((names,t),r) = update ((names,BinaryAffine.summary (frame s t) names),r) :=
      congrArg (fun u => update ((names,u),r)) valid.exactTable
    _ = BinaryAffine.summary (r :: frame s t) names :=
      update_summary (frame_width wide valid.cap) (catalog_width listed)
        (fun l hl => alphabet_flip ((mem_shortWords.mp listed).2 hl))

theorem updated_contains {s : State} {t : CNF Nat} {r c : Clause Nat}
    (wide : Wide s.1.2) (valid : Valid s t) (listed : r ∈ catalog s)
    (used : c = r ∨ c ∈ t) : c ∈ update ((BinaryCover.alphabet s,t),r) := by
  have w : Wide (r :: frame s t) := fun k hk => (List.mem_cons.mp hk).elim
    (fun eq => eq.symm ▸ catalog_width listed) (frame_width wide valid.cap k)
  rw [inserted_table wide valid listed,summary_mem w]
  exact ⟨used.elim (fun same => same.symm ▸ listed) (fun h => valid.cap.subset h),fun a h =>
    (CNF.eval_eq_true_iff ..).mp h c (List.mem_cons.mpr (used.imp id (List.mem_append_right _)))⟩

theorem update_valid {s : State} {t : CNF Nat} {r : Clause Nat} (wide : Wide s.1.2)
    (valid : Valid s t) (listed : r ∈ catalog s)
    (implied : ∀ a, Holds s a → r.eval a = true) :
    Valid s (update ((BinaryCover.alphabet s,t),r)) := by
  let next := update ((BinaryCover.alphabet s,t),r)
  let plus : CNF Nat := r :: frame s t
  have eq : next = BinaryAffine.summary plus (BinaryCover.alphabet s) := inserted_table wide valid listed
  have w : Wide plus := fun c hc => (List.mem_cons.mp hc).elim
    (fun same => same.symm ▸ catalog_width listed) (frame_width wide valid.cap c)
  have keep (a : Nat → Bool) (h : plus.eval a = true) : next.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    rw [eq] at hc
    exact ((summary_mem w).mp hc).2 a h
  have inside (c : Clause Nat) (hc : c = r ∨ c ∈ t) : c ∈ next := updated_contains wide valid listed hc
  have same (a : Nat → Bool) : plus.eval a = true ↔ (frame s next).eval a = true := by
    constructor
    · intro h
      have old : (frame s t).eval a = true := (Bool.and_eq_true_iff.mp h).2
      exact frame_eval.mpr ⟨(frame_eval.mp old).1,keep a h⟩
    · intro h
      obtain ⟨orig,new⟩ := frame_eval.mp h
      have each := (CNF.eval_eq_true_iff ..).mp new
      have old : t.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc => each c (inside c (.inr hc))
      exact Bool.and_eq_true_iff.mpr ⟨each r (inside r (.inl rfl)),frame_eval.mpr ⟨orig,old⟩⟩
  have bound : next.Sublist (catalog s) := List.filter_sublist
  refine ⟨bound,eq.trans (summary_congr w (frame_width wide bound) same _),?_⟩
  intro a model
  exact keep a (Bool.and_eq_true_iff.mpr ⟨implied a model,frame_eval.mpr ⟨model.1.2,valid.sound _ model⟩⟩)

theorem step_valid {s : State} {t : CNF Nat} (wide : Wide s.1.2) (valid : Valid s t) :
    Valid s (step (s,t)) := by
  cases hit : first s t with
  | none => simpa only [step,hit] using valid
  | some r =>
    obtain ⟨listed,passed⟩ := found_data hit
    simpa only [step,hit] using update_valid wide valid listed (eligible_sound wide valid listed passed)

theorem step_contains {s : State} {t : CNF Nat} (wide : Wide s.1.2) (valid : Valid s t) :
    t ⊆ step (s,t) := by
  cases hit : first s t with
  | none => simpa only [step,hit] using List.Subset.refl t
  | some r =>
    intro c hc
    simpa only [step,hit] using updated_contains wide valid (found_data hit).1 (Or.inr hc)

theorem first_inserted {s : State} {t : CNF Nat} {r : Clause Nat} (wide : Wide s.1.2)
    (valid : Valid s t) (hit : first s t = some r) : r ∈ step (s,t) := by
  simpa only [step,hit] using updated_contains wide valid (found_data hit).1 (Or.inl rfl)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback
