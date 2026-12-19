import ResidualConditionalPairParityTransferNative

/-! Ternary learning descends in the affine solution space on a fixed
alphabet. Use the shared affine compactor and stop making conditional
queries as soon as a pass is stationary. -/
namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (start)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope
  (compressFrame compressFrame_exact Scoped BodyLocal boardBudget compress_bounded)
open AffineClauseVolume (worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)

set_option maxRecDepth 9500
set_option maxHeartbeats 2350000

def alphabet (q : Query) : List Nat := (Envelope.alphabet q).dedup

def nextFrame (q : Query) : Equations := compressFrame (harvest q ++ q.1)

def step (q : Query) : Query :=
  if XORSAT.solve q.1 then
    let learnt := harvest q
    if SignedCoverStream.implies (q.1,learnt) then q else (compressFrame (learnt ++ q.1),q.2)
  else q

def close (q : Query) : Query := (step)^[((alphabet q).length + 1)] q

abbrev State := Query × Bool

def advance (s : State) : State :=
  if s.2 then s else
    let new := step s.1
    (new,new == s.1)

def fastClose (q : Query) : Query :=
  ((advance)^[((alphabet q).length + 1)] (q,false)).1

def decide (q : Query) : Option Bool :=
  let completed := fastClose q
  if XORSAT.solve completed.1 then Feedback.decide completed else some false

def run (f : CNF Nat) : Option Bool :=
  (Ternary.run f).orElse fun _ => decide ([],f)

theorem input_scoped (q : Query) : Scoped (alphabet q) q := by
  obtain ⟨base,body⟩ := Envelope.input_scoped q
  exact ⟨fun e he _ hv => List.mem_dedup.mpr (base e he hv),
    fun c hc l hl => List.mem_dedup.mpr (body c hc l hl)⟩

theorem harvest_local {q : Query} {ns : List Nat} (loc : BodyLocal ns q.2) :
    Support.Local ns (harvest q) := by
  intro e used v hv
  obtain ⟨u,named,he⟩ := List.mem_flatMap.mp used
  obtain ⟨t,found,rfl⟩ := List.mem_map.mp he
  obtain ⟨left,right,_,_⟩ := candidates_exact.mp (List.mem_filter.mp found).1
  have hit : v = u ∨ v = t.1.1 ∨ v = t.1.2 := by
    simpa [ternaryRow] using hv
  have names := BodyLocal.names loc
  rcases hit with rfl | rfl | rfl
  · exact names named
  · exact names left
  · exact names right

private theorem new_local {q : Query} {ns : List Nat} (scope : Scoped ns q) :
    Support.Local ns (harvest q ++ q.1) := by
  intro e he v hv
  rcases List.mem_append.mp he with new | old
  · exact harvest_local scope.2 e new hv
  · exact scope.1 e old hv

theorem compress_local {F : Equations} {ns : List Nat} (scope : Support.Local ns F) :
    Support.Local ns (compressFrame F) := by
  cases found : Support.hull (start F) with
  | none => simp [compressFrame,Envelope.join,found,Support.Local,Envelope.impossible]
  | some G =>
    have names : Support.names (start F) ⊆ ns := by
      apply names_subset_iff.mpr
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact scope
    have small := (hull_shape found).1
    intro e he v hv
    have inG : e ∈ G := by simpa [compressFrame,Envelope.join,found] using he
    exact names ((small e inG).subset hv)

theorem nextFrame_exact (q : Query) (a : Assignment) :
    (nextFrame q).Holds a ↔ (harvest q).Holds a ∧ q.1.Holds a :=
  (compressFrame_exact _ _).trans (holds_append ..)

theorem step_body (q : Query) : (step q).2 = q.2 := by
  simp only [step]
  split
  · split <;> rfl
  · rfl

theorem step_inherits (q : Query) : Nested q.1 (step q).1 := by
  intro a fit
  simp only [step] at fit
  split at fit
  · split at fit
    · exact fit
    · exact ((nextFrame_exact q a).mp fit).2
  · exact fit

theorem step_frame_exact (q : Query) (a : Assignment) :
    (step q).1.Holds a ↔ (Ternary.strengthen q).1.Holds a := by
  change (step q).1.Holds a ↔ (harvest q ++ q.1).Holds a
  rw [holds_append]
  by_cases live : XORSAT.solve q.1 = true
  · by_cases known : SignedCoverStream.implies (q.1,harvest q) = true
    · simp only [step,live,ite_true,known]
      exact ⟨fun h => ⟨(SignedCoverStream.implies_exact ..).mp known a h,h⟩,And.right⟩
    · simpa only [step,live,ite_true,ite_eq_right known,nextFrame] using nextFrame_exact q a
  · simp only [step,ite_eq_right live]
    exact ⟨fun h => (live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,h⟩)).elim,And.right⟩

theorem step_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (step q) a ↔ AffineUnitPropagation.Holds q a := by
  simp only [step]
  split
  · split
    · rfl
    · change ((nextFrame q).Holds a ∧ q.2.eval a = true) ↔ q.1.Holds a ∧ q.2.eval a = true
      rw [nextFrame_exact]
      refine ⟨fun h => ⟨h.1.2,h.2⟩,fun model => ⟨⟨?_,model.1⟩,model.2⟩⟩
      intro e used
      obtain ⟨u,_,present⟩ := List.mem_flatMap.mp used
      exact fromAnchor_sound model _ present
  · rfl

theorem step_fixed_iff (q : Query) : step q = q ↔ Nested (harvest q) q.1 := by
  have semantic : SignedCoverStream.implies (q.1,harvest q) = true ↔ Nested (harvest q) q.1 :=
    SignedCoverStream.implies_exact _ _
  by_cases live : XORSAT.solve q.1 = true
  · by_cases same : SignedCoverStream.implies (q.1,harvest q) = true
    · simp [step,live,same,semantic.mp same]
    · have neq : (nextFrame q,q.2) ≠ q := by
        intro h
        have eq : nextFrame q = q.1 := congrArg Prod.fst h
        apply same
        apply semantic.mpr
        intro a on
        exact ((nextFrame_exact q a).mp (eq.symm ▸ on)).1
      have no : ¬ Nested (harvest q) q.1 := fun h => same (semantic.mpr h)
      simpa only [step,live,ite_true,ite_eq_right same,nextFrame] using
        (Iff.intro (fun h => (neq h).elim) (fun h => (no h).elim) :
          (nextFrame q,q.2) = q ↔ Nested (harvest q) q.1)
  · have nested : Nested (harvest q) q.1 :=
      fun a on => (live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩)).elim
    simp [step,live,nested]

theorem step_scoped {q : Query} {ns : List Nat} (scope : Scoped ns q) :
    Scoped ns (step q) := by
  refine ⟨?_,by simpa only [step_body] using scope.2⟩
  unfold step
  split
  · dsimp only
    split
    · exact scope.1
    · exact compress_local (new_local scope)
  · exact scope.1

theorem iterate_scoped {q : Query} {ns : List Nat} (initial : Scoped ns q) (i : Nat) :
    Scoped ns (step^[i] q) := by
  induction i with
  | zero => exact initial
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact step_scoped ih

theorem iterate_body (q : Query) (i : Nat) : (step^[i] q).2 = q.2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_body,ih]

private theorem step_bounded {q : Query} {ns : List Nat} (scope : Scoped ns q) :
    (XORSAT.encoding (step q).1).length ≤ max (XORSAT.encoding q.1).length (boardBudget ns) := by
  simp only [step]
  split
  · split
    · exact Nat.le_max_left _ _
    · exact (compress_bounded (new_local scope)).trans (Nat.le_max_right _ _)
  · exact Nat.le_max_left _ _

theorem iterate_bounded (q : Query) (i : Nat) :
    (XORSAT.encoding (step^[i] q).1).length ≤
      max (XORSAT.encoding q.1).length (boardBudget (alphabet q)) := by
  induction i with
  | zero => exact Nat.le_max_left _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step_bounded (iterate_scoped (input_scoped q) i)).trans (max_le ih (Nat.le_max_right _ _))

theorem step_halves {q : Query} {ns : List Nat} (scope : Scoped ns q) (moved : step q ≠ q) :
    2 * (worlds ns.toFinset (step q).1).card ≤ (worlds ns.toFinset q.1).card := by
  have board : (step q).1 = nextFrame q := by
    by_cases live : XORSAT.solve q.1 = true
    · by_cases same : SignedCoverStream.implies (q.1,harvest q) = true
      · exact (moved (by simp [step,live,same])).elim
      · simp only [step,live,ite_true,ite_eq_right same,nextFrame]
    · exact (moved (by simp [step,live])).elim
  have strict : SignedCoverStream.same (step q).1 q.1 ≠ true := by
    intro same
    apply moved
    apply (step_fixed_iff q).mpr
    intro a valid
    have next := ((SignedCoverStream.same_exact ..).mp same a).mpr valid
    rw [board] at next
    exact ((nextFrame_exact q a).mp next).1
  by_cases live : XORSAT.Satisfiable (step q).1
  · exact proper_halves (local_covered scope.1) (local_covered (step_scoped scope).1)
      (step_inherits q) strict live
  · have empty : (worlds ns.toFinset (step q).1).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext a
      constructor
      · exact fun h => (live ⟨_,mem_worlds.mp h⟩).elim
      · simp
    simp [empty]

theorem volume_after_strict {q : Query} {ns : List Nat} (initial : Scoped ns q) (i : Nat)
    (changes : ∀ j < i,step (step^[j] q) ≠ step^[j] q) :
    2 ^ i * (worlds ns.toFinset (step^[i] q).1).card ≤ (worlds ns.toFinset q.1).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    have previous := ih (fun j hj => changes j (Nat.lt_succ_of_lt hj))
    have drop := step_halves (iterate_scoped initial i) (changes i (Nat.lt_succ_self i))
    rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (2 ^ i) drop).trans previous

theorem fixed_from_volume {q : Query} {ns : List Nat} {n : Nat}
    (scope : Scoped ns q) (bound : (worlds ns.toFinset q.1).card < 2 ^ n) :
    step (step^[n] q) = step^[n] q := by
  induction n generalizing q with
  | zero =>
    change step q = q
    apply (step_fixed_iff q).mpr
    intro a board
    have pos := Finset.card_pos.mpr ((nonempty_worlds (local_covered scope.1)).mpr ⟨a,board⟩)
    omega
  | succ n ih =>
    by_cases fixed : step q = q
    · simpa only [Function.iterate_fixed fixed] using fixed
    · rw [Function.iterate_succ_apply]
      apply ih (step_scoped scope)
      have half := step_halves scope fixed
      rw [pow_succ] at bound
      omega

theorem close_fixed (q : Query) : step (close q) = close q := by
  apply fixed_from_volume (input_scoped q)
  have initial := volume_le (alphabet q) q.1
  have positive : 0 < 2 ^ (alphabet q).length := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem close_after_one {q : Query} (fixed : step (step q) = step q) : close q = step q := by
  unfold close
  rw [Function.iterate_succ_apply,Function.iterate_fixed fixed]

theorem iterate_exact (q : Query) (i : Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (step^[i] q) a ↔ AffineUnitPropagation.Holds q a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem advance_exact (q : Query) (i : Nat) :
    let s := advance^[i] (q,false)
    s.1 = step^[i] q ∧ (s.2 = true → step s.1 = s.1) := by
  induction i with
  | zero => exact ⟨rfl,fun h => by cases h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let s := advance^[i] (q,false)
    change (advance s).1 = step (step^[i] q) ∧
      ((advance s).2 = true → step (advance s).1 = (advance s).1)
    have tag : s.1 = step^[i] q ∧ (s.2 = true → step s.1 = s.1) := ih
    by_cases done : s.2 = true
    · rw [advance,ite_eq_left done,← tag.1]
      exact ⟨(tag.2 done).symm,fun _ => tag.2 done⟩
    · rw [advance,ite_eq_right done,← tag.1]
      refine ⟨rfl,fun h => ?_⟩
      have eq : step s.1 = s.1 := beq_iff_eq.mp h
      change step (step s.1) = step s.1
      rw [eq,eq]

theorem fastClose_eq (q : Query) : fastClose q = close q :=
  (advance_exact q ((alphabet q).length + 1)).1

theorem fastClose_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (fastClose q) a ↔ AffineUnitPropagation.Holds q a := by
  rw [fastClose_eq]
  exact iterate_exact q _ a

theorem decide_of_board_unsat {q : Query} (dead : ¬ XORSAT.Satisfiable (fastClose q).1) :
    decide q = some false := by
  have no : XORSAT.solve (fastClose q).1 ≠ true := fun h => dead ((XORSAT.solve_eq_true_iff _).mp h)
  simp [decide,no]

theorem decide_exact {q : Query} {b : Bool} (hit : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve (fastClose q).1 = true
  · have call : Feedback.decide (fastClose q) = some b := by simpa [decide,live] using hit
    exact (Feedback.decide_exact call).trans (exists_congr (fastClose_exact q))
  · have wrong : false = b := Option.some.inj (by simpa [decide,live] using hit)
    rw [← wrong]
    exact iff_of_false (by decide) (by
      rintro ⟨a,model⟩
      exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,((fastClose_exact q a).mpr model).1⟩))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  apply orElse_sound (fun _ h => Ternary.run_exact h) ?_ hit
  intro _ verdict
  refine (decide_exact (q := ([],f)) verdict).trans ⟨?_,?_⟩
  · rintro ⟨a,_,model⟩
    exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,by simp [AffineSystem.Holds],model⟩

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.Closure
