import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutCounting

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

set_option maxHeartbeats 1450000

abbrev State := List Nat × List Nat × List Nat

def wave (q : Query) (root : Nat) (n : Nat) : List Nat :=
  (grow (frame q))^[n] [root]

private theorem wave_next (q : Query) (root n : Nat) :
    wave q root (n+1) = grow (frame q) (wave q root n) := by
  rw [wave,Function.iterate_succ_apply']
  rfl

theorem wave_scoped {q : Query} {root : Nat} (named : root ∈ (frame q).2.1) (n : Nat) :
    wave q root n ⊆ (frame q).2.1 := by
  cases n with
  | zero =>
    intro v used
    change v ∈ [root] at used
    rw [List.mem_singleton.mp used]
    exact named
  | succ n =>
    rw [wave_next]
    exact (grow_sublist ..).subset

theorem wave_nested {q : Query} {root : Nat} (named : root ∈ (frame q).2.1)
    {i j : Nat} (ordered : i ≤ j) :
    wave q root i ⊆ wave q root j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero ordered]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ordered with same | before
    · rw [same]
    · rw [wave_next]
      exact fun _ hit => grow_keeps (wave_scoped named j) (ih (Nat.le_of_lt_succ before) hit)

def winners (keys high oldLow oldWinners : List Nat) : List Nat :=
  keys.filter fun v => oldWinners.contains v || (high.contains v && !oldLow.contains v)

theorem winners_sublist (keys high oldLow oldWinners : List Nat) :
    (winners keys high oldLow oldWinners).Sublist keys := List.filter_sublist

private theorem winners_mem {keys high oldLow oldWinners : List Nat} {v : Nat} :
    v ∈ winners keys high oldLow oldWinners ↔
      v ∈ keys ∧ (v ∈ oldWinners ∨ (v ∈ high ∧ v ∉ oldLow)) := by
  simp [winners]

def start (f : Frame) : State := ([f.1.2.1],[f.1.2.2],[f.1.2.1])

def step (f : Frame) (s : State) : State :=
  let high := grow f s.1
  (high,grow f s.2.1,winners f.2.1 high s.2.1 s.2.2)

def run (q : Query) (n : Nat) : State :=
  (step (frame q))^[n] (start (frame q))

theorem run_waves (q : Query) (n : Nat) :
    (run q n).1 = wave q q.2.1 n ∧ (run q n).2.1 = wave q q.2.2 n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [run,Function.iterate_succ_apply',wave_next,wave_next]
    exact ⟨congrArg (grow (frame q)) ih.1,congrArg (grow (frame q)) ih.2⟩

/-- A vertex is on the high side if that wave arrived by the deadline
before the low wave or on the same round. -/
theorem wins_exact (q : Query) (n v : Nat) :
    v ∈ (run q n).2.2 ↔ ∃ i ≤ n, v ∈ wave q q.2.1 i ∧
      ∀ j < i, v ∉ wave q q.2.2 j := by
  have high : q.2.1 ∈ (frame q).2.1 := by simp [frame,Ports.Closure.keys]
  have low : q.2.2 ∈ (frame q).2.1 := by simp [frame,Ports.Closure.keys]
  induction n with
  | zero => simp [run,start,frame,wave]
  | succ n ih =>
    have progress : (run q (n+1)).2.2 =
        winners (frame q).2.1 (wave q q.2.1 (n+1)) (wave q q.2.2 n) (run q n).2.2 := by
      rw [run,Function.iterate_succ_apply']
      change winners _ (grow (frame q) (run q n).1) (run q n).2.1 (run q n).2.2 = _
      rw [(run_waves q n).1,(run_waves q n).2,wave_next]
    rw [progress,winners_mem]
    constructor
    · rintro ⟨_,prior | ⟨arrived,noLow⟩⟩
      · obtain ⟨i,hi,seen,notEarlier⟩ := ih.mp prior
        exact ⟨i,Nat.le_succ_of_le hi,seen,notEarlier⟩
      · exact ⟨n+1,le_rfl,arrived,
          fun j hj seen => noLow (wave_nested low (Nat.le_of_lt_succ hj) seen)⟩
    · rintro ⟨i,hi,seen,notEarlier⟩
      refine ⟨wave_scoped high _ seen,?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | earlier
      · exact .inr ⟨seen,notEarlier n (Nat.lt_succ_self n)⟩
      · exact .inl (ih.mpr ⟨i,Nat.le_of_lt_succ earlier,seen,notEarlier⟩)

def SameProfile (q : Query) (u v : Nat) : Prop :=
  ∀ i, (u ∈ wave q q.2.1 i ↔ v ∈ wave q q.2.1 i) ∧
    (u ∈ wave q q.2.2 i ↔ v ∈ wave q q.2.2 i)

theorem same_profile_wins {q : Query} {u v : Nat} (same : SameProfile q u v) (n : Nat) :
    u ∈ (run q n).2.2 ↔ v ∈ (run q n).2.2 := by
  rw [wins_exact,wins_exact]
  constructor
  · rintro ⟨i,hi,seen,prior⟩
    exact ⟨i,hi,(same i).1.mp seen,fun j hj => (same j).2.not.mp (prior j hj)⟩
  · rintro ⟨i,hi,seen,prior⟩
    exact ⟨i,hi,(same i).1.mpr seen,fun j hj => (same j).2.not.mpr (prior j hj)⟩

def finds (q : Query) : Bool := passes q (run q (frame q).2.1.length).2.2

theorem finds_sound {q : Query} (success : finds q = true) : Pinned q :=
  passes_sound success

def solve (cap : Nat) (q : Query) : Option Bool :=
  if finds q then some true else LayerCut.solve cap q

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool}
    (hit : solve cap q = some answer) : answer = true ↔ Pinned q := by
  by_cases found : finds q = true
  · have eq : true = answer := by simpa [solve,found] using hit
    rw [← eq]
    exact ⟨fun _ => finds_sound found,fun _ => rfl⟩
  · exact LayerCut.solve_sound (by simpa [solve,found] using hit)

theorem retains {cap : Nat} {q : Query} {answer : Bool}
    (old : LayerCut.solve cap q = some answer) : solve cap q = some answer := by
  by_cases found : finds q = true
  · simp [solve,found,(LayerCut.solve_sound old).mpr (finds_sound found)]
  · simpa [solve,found] using old

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
