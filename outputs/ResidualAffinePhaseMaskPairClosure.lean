import ResidualAffinePhaseMaskPairHalfSolver

/-! Saturate affine singletons and pairs, stopping the search after its first fixed point. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)

theorem insert_sublist (q : Query) (h : Hit) : (insert q h).2.Sublist q.2 := List.filter_sublist

theorem insert_short {q : Query} {h : Hit} (left : h.1.1 ∈ q.2) :
    (insert q h).2.length < q.2.length := by
  have sub := insert_sublist q h
  by_contra! bound
  have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le bound)
  have absent : h.1.1 ∉ (insert q h).2 := by simp [insert]
  exact absent (eq.symm ▸ left)

theorem insert_total {q : Query} {h : Hit} (left : h.1.1 ∈ q.2) :
    (insert q h).1.length + (insert q h).2.length ≤ q.1.length + q.2.length := by
  have short := insert_short (h := h) left
  change q.1.length + 1 + (insert q h).2.length ≤ _
  omega

theorem select_eq_none (q : Query) : select q = none ↔
    ∀ c ∈ q.2, ∀ d ∈ q.2, inspect (q.1,(c,d)) = none := by
  constructor
  · intro no c hc d hd
    cases found : inspect (q.1,(c,d)) with
    | none => rfl
    | some e =>
      have ⟨mc,md,_⟩ : RankOneClosure.inspect (q.1,c) = none ∧
          RankOneClosure.inspect (q.1,d) = none ∧
          ¬ XORSAT.Satisfiable (AffineClauseVolume.deny c ++ AffineClauseVolume.deny d ++ q.1) := by
        apply (ready_exact q.1 c d).mp
        cases status : ready (q.1,(c,d)) <;> simp [inspect,status] at found ⊢
      have paired : (c,d) ∈ pairs (pending q) := List.mem_flatMap.mpr
        ⟨c,pending_spec.mpr ⟨hc,mc⟩, List.mem_map_of_mem (pending_spec.mpr ⟨hd,md⟩)⟩
      have listed := List.mem_map_of_mem (f := offer q.1) paired
      have yes : offer q.1 (c,d) = some ((c,d),e) := by
        simp [offer,← inspect_eligible mc md,found]
      have missing := List.findSome?_eq_none_iff.mp no _ listed
      simp [yes] at missing
  · intro no
    cases h : select q with
    | none => rfl
    | some pair =>
      obtain ⟨hc,hd,result⟩ := select_spec h
      have := no _ hc _ hd
      simp [this] at result

def Fixed (q : Query) : Prop :=
  (∀ c ∈ q.2, RankOneClosure.inspect (q.1,c) = none) ∧
  (∀ c ∈ q.2, ∀ d ∈ q.2, inspect (q.1,(c,d)) = none)

def advance (q : Query) : Option Query :=
  let singles := RankOneClosure.step q
  if singles.2.length < q.2.length then some singles else (select q).map (insert q)

theorem advance_none (q : Query) : advance q = none ↔ Fixed q := by
  have unchanged : ¬ (RankOneClosure.step q).2.length < q.2.length ↔ RankOneClosure.step q = q :=
    ⟨fun h => by_contra (fun moved => h (RankOneClosure.step_decreases moved)), fun h => by simp [h]⟩
  unfold advance Fixed
  dsimp only
  by_cases less : (RankOneClosure.step q).2.length < q.2.length
  · simp [less,← RankOneClosure.no_change_iff,← unchanged]
  · simp [less,← RankOneClosure.no_change_iff,← unchanged,select_eq_none]

theorem advance_cases {q r : Query} (hit : advance q = some r) :
    r = RankOneClosure.step q ∧ r.2.length < q.2.length ∨
    ∃ h, select q = some h ∧ r = insert q h := by
  by_cases less : (RankOneClosure.step q).2.length < q.2.length
  · have eq : RankOneClosure.step q = r := by simpa [advance,less] using hit
    exact Or.inl ⟨eq.symm,eq ▸ less⟩
  · cases found : select q with
    | none => simp [advance,less,found] at hit
    | some h => exact Or.inr ⟨h,rfl,by simpa [advance,less,found,eq_comm] using hit⟩

def step (q : Query) : Query := (advance q).getD q

theorem step_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (step q) a ↔ AffineUnitPropagation.Holds q a := by
  cases hit : advance q with
  | none => simp [step,hit]
  | some r =>
    rcases advance_cases hit with ⟨rfl,_⟩ | ⟨h,found,rfl⟩
    · simpa [step,hit] using RankOneClosure.step_exact q a
    · simpa [step,hit,fuse,found] using fuse_exact q a

theorem step_sublist (q : Query) : (step q).2.Sublist q.2 := by
  cases hit : advance q with
  | none => simp [step,hit]
  | some r =>
    rcases advance_cases hit with ⟨rfl,_⟩ | ⟨h,_,rfl⟩
    · simpa [step,hit] using RankOneClosure.step_sublist q
    · simpa [step,hit] using insert_sublist q h

theorem step_total (q : Query) : (step q).1.length + (step q).2.length ≤ q.1.length + q.2.length := by
  cases hit : advance q with
  | none => simp [step,hit]
  | some r =>
    rcases advance_cases hit with ⟨rfl,_⟩ | ⟨h,found,rfl⟩
    · simpa only [step,hit,Option.getD_some] using (RankOneClosure.total_length q).le
    · simpa only [step,hit,Option.getD_some] using insert_total (select_spec found).1

theorem advance_short {q r : Query} (hit : advance q = some r) : r.2.length < q.2.length := by
  rcases advance_cases hit with ⟨_,less⟩ | ⟨h,found,rfl⟩
  · exact less
  · exact insert_short (select_spec found).1

theorem step_fixed (q : Query) : step q = q ↔ Fixed q := by
  rw [← advance_none]
  cases hit : advance q with
  | none => simp [step,hit]
  | some r =>
    have less := advance_short hit
    simp only [step,hit,Option.getD_some,reduceCtorEq,iff_false]
    rintro rfl
    exact (Nat.lt_irrefl _) less

theorem step_short {q : Query} (moved : step q ≠ q) : (step q).2.length < q.2.length := by
  cases hit : advance q with
  | none => exact (moved (by simp [step,hit])).elim
  | some r => simpa [step,hit] using advance_short hit

theorem rounds_exact (q : Query) (a : Assignment) (i : Nat) :
    AffineUnitPropagation.Holds (step^[i] q) a ↔ AffineUnitPropagation.Holds q a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem rounds_fixed (q : Query) (i : Nat) (cap : q.2.length ≤ i) : Fixed (step^[i] q) := by
  induction i generalizing q with
  | zero =>
    apply (step_fixed q).mp
    by_contra moved
    have short := step_short moved
    omega
  | succ i ih =>
    by_cases stable : step q = q
    · simpa [Function.iterate_fixed stable] using (step_fixed q).mp stable
    · rw [Function.iterate_succ_apply]
      have short := step_short stable
      exact ih _ (by omega)

abbrev State := Query × Bool

def tick (s : State) : State :=
  if s.2 then s else (advance s.1).elim (s.1,true) (fun q => (q,false))

theorem tick_sound (s : State) (stopped : s.2 = true → Fixed s.1) :
    (tick s).1 = step s.1 ∧ ((tick s).2 = true → Fixed (tick s).1) := by
  obtain ⟨q,flag⟩ := s
  cases flag with
  | true => exact ⟨((step_fixed q).mpr (stopped rfl)).symm,stopped⟩
  | false =>
    cases hit : advance q with
    | none => simpa [tick,step,hit] using (advance_none q).mp hit
    | some r => simp [tick,step,hit]

theorem tick_rounds (q : Query) (i : Nat) :
    (tick^[i] (q,false)).1 = step^[i] q ∧
    ((tick^[i] (q,false)).2 = true → Fixed (tick^[i] (q,false)).1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨next,valid⟩ := tick_sound _ ih.2
    exact ⟨next.trans (congrArg step ih.1),valid⟩

def close (q : Query) : Query := (tick^[q.2.length] (q,false)).1

theorem close_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (close q) a ↔ AffineUnitPropagation.Holds q a := by
  rw [close,(tick_rounds q _).1]
  exact rounds_exact q a _

theorem close_fixed (q : Query) : Fixed (close q) := by
  rw [close,(tick_rounds q _).1]
  exact rounds_fixed q _ le_rfl

def solve (q : Query) : Option Bool := PlaneWords.solve (close q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q :=
  (PlaneWords.solve_exact hit).trans (exists_congr (close_exact q))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i verified
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp verified)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation
