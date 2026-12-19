import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominance

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.CapacityThreshold

open Merge (Edges)

set_option maxHeartbeats 1800000
attribute [local irreducible] layer project separated Dominance.minimal Merge.connected

abbrev FullState := (List Nat × Clauses) × List Edges

def first (d : Data) : FullState :=
  let past := (withPins d.1 (graphNames d.2.1)).dedup
  let g := project (boundary d.1 past (names d.2.2)) d.2.1
  ((past,d.2.2),[g].filter (separated d.1))

def tickFull (pins : Ports.Ends) (s : FullState) : FullState :=
  match s.1.2 with
  | [] => (s.1,Dominance.minimal s.2)
  | c :: cs =>
    let past := seenNext s.1.1 c
    let live := boundary pins past (names cs)
    ((past,cs),Dominance.minimal (layer pins live c s.2))

def atStep (d : Data) (n : Nat) : FullState := (tickFull d.1)^[n] (first d)

def peak (d : Data) : Nat → Nat
  | 0 => (first d).2.length
  | n+1 => max (peak d n) (atStep d (n+1)).2.length

theorem size_le_peak (d : Data) (n : Nat) : (atStep d n).2.length ≤ peak d n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.le_max_right .. 

theorem peak_le_iff {d : Data} {n cap : Nat} :
    peak d n ≤ cap ↔ ∀ i ≤ n, (atStep d i).2.length ≤ cap := by
  induction n with
  | zero => simp [peak,atStep]
  | succ n ih =>
    change max (peak d n) (atStep d (n+1)).2.length ≤ cap ↔
      ∀ i ≤ n+1, (atStep d i).2.length ≤ cap
    rw [max_le_iff,ih]
    constructor
    · rintro ⟨early,endSize⟩ i h
      rcases Nat.eq_or_lt_of_le h with rfl | earlier
      · exact endSize
      · exact early i (Nat.le_of_lt_succ earlier)
    · intro all
      exact ⟨fun i h => all i (Nat.le_succ_of_le h),all _ le_rfl⟩

private theorem first_eq (cap : Nat) (d : Data) :
    initial cap d = ((first d).1,limit cap (first d).2) := rfl

private theorem tick_missing (cap : Nat) (pins : Ports.Ends) (s : FullState) :
    reducedTick Dominance.minimal cap pins (s.1,none) = ((tickFull pins s).1,none) := by
  obtain ⟨⟨past,cs⟩,gs⟩ := s
  cases cs <;> rfl

private theorem tick_present {cap : Nat} (pins : Ports.Ends) (s : FullState) (room : s.2.length ≤ cap) :
    reducedTick Dominance.minimal cap pins (s.1,some s.2) =
      ((tickFull pins s).1,limit cap (tickFull pins s).2) := by
  obtain ⟨⟨past,cs⟩,gs⟩ := s
  cases cs with
  | nil => rfl
  | cons c cs =>
    apply Prod.ext
    · rfl
    · unfold reducedTick reduceStore
      change ((tick (2*cap) pins ((past,c::cs),some gs)).2.bind
        (fun hs => limit cap (Dominance.minimal hs))) =
        limit cap (Dominance.minimal (layer pins (boundary pins (seenNext past c) (names cs)) c gs))
      rw [Dominance.next_full_layer room]
      rfl

theorem exact_cutoff (cap : Nat) (d : Data) (n : Nat) :
    ((reducedTick Dominance.minimal cap d.1)^[n] (initial cap d)) =
      ((atStep d n).1,if peak d n ≤ cap then some (atStep d n).2 else none) := by
  induction n with
  | zero => exact first_eq cap d
  | succ n ih =>
    have next : atStep d (n+1) = tickFull d.1 (atStep d n) := by
      unfold atStep
      rw [Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply',ih,next]
    change reducedTick Dominance.minimal cap d.1
      ((atStep d n).1,if peak d n ≤ cap then some (atStep d n).2 else none) =
        ((tickFull d.1 (atStep d n)).1,
          if max (peak d n) (atStep d (n+1)).2.length ≤ cap then some (tickFull d.1 (atStep d n)).2 else none)
    by_cases size : peak d n ≤ cap
    · rw [ite_eq_left size,tick_present _ _ ((size_le_peak d n).trans size)]
      simp only [limit,max_le_iff,size,true_and,next]
    · have nextTooSmall : ¬max (peak d n) (atStep d (n+1)).2.length ≤ cap :=
        fun h => size ((le_max_left ..).trans h)
      rw [ite_eq_right size,tick_missing,ite_eq_right nextTooSmall]

def required (q : Query) : Nat :=
  let d := snapshot q
  peak d d.2.2.length

theorem exact_answer (cap : Nat) (q : Query) :
    Dominance.solve cap q =
      if required q ≤ cap then
        some (!(atStep (snapshot q) (snapshot q).2.2.length).2.isEmpty)
      else none := by
  unfold Dominance.solve reducedSolve reducedRun required
  rw [exact_cutoff]
  by_cases enough : peak (snapshot q) (snapshot q).2.2.length ≤ cap
  · simp only [enough,ite_true,Option.map_some]
  · simp only [enough,ite_false,Option.map_none]

theorem succeeds_iff {cap : Nat} {q : Query} :
    (∃ answer,Dominance.solve cap q = some answer) ↔ required q ≤ cap := by
  rw [exact_answer]
  by_cases h : required q ≤ cap
  · rw [ite_eq_left h]
    exact ⟨fun _ => h,fun _ => ⟨_,rfl⟩⟩
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨_,bad⟩
      cases bad
    · intro impossible
      exact (h impossible).elim

theorem answer_extends {cap cap' : Nat} {q : Query} {answer : Bool}
    (increase : cap ≤ cap') (out : Dominance.solve cap q = some answer) :
    Dominance.solve cap' q = some answer := by
  have old := succeeds_iff.mp ⟨answer,out⟩
  rw [exact_answer,ite_eq_left old] at out
  rw [exact_answer,ite_eq_left (old.trans increase)]
  exact out

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.CapacityThreshold
