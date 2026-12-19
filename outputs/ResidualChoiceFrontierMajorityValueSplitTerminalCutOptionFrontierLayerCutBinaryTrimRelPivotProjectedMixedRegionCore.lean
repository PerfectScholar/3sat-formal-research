import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegion

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion

open SignedSharing (Form Source)
open Cslib.Logic.PL Cslib.Complexity
open Ports (Ends Names)

set_option maxHeartbeats 1800000

theorem pick_ports {limit : Nat} {s : State} {p : Ends} {inside : Names}
    (h : pick limit s = some (p,inside)) : p ∈ RegionPeel.portPairs (Projected.keys s) := by
  obtain ⟨actual,used,out⟩ := List.exists_of_findSome?_eq_some h
  cases test : (Ports.parts (geometry s) actual).find? (qualifies limit s actual) with
  | none => simp [pairPick,test] at out
  | some found =>
    have same : (actual,found) = (p,inside) := by simpa [pairPick,test] using out
    have first : actual = p := congrArg Prod.fst same
    rw [←first]
    exact used

private theorem mem_keys {s : State} {x : Nat} :
    x ∈ Projected.keys s ↔ x ∈ s.1.vars ∨ x ∈ Pivot.names s.2 := by
  simp only [Projected.keys,List.mem_dedup,List.mem_append,CNF.mem_distinctVars]

theorem step_rows (limit : Nat) (s : State) : (step limit s).2.Sublist s.2 := by
  cases choice : pick limit s with
  | none => simp [step,choice]
  | some move =>
    rw [step,choice,Option.elim_some,replace]
    exact List.filter_sublist

theorem step_labels (limit : Nat) (s : State) :
    Projected.keys (step limit s) ⊆ Projected.keys s := by
  intro x appears
  have seen := mem_keys.mp appears
  rcases seen with board | raw
  · cases choice : pick limit s with
    | none => simpa only [step,choice,Option.elim_none] using mem_keys.mpr (.inl board)
    | some move =>
      obtain ⟨p,inside⟩ := move
      have keysUsed := RegionPeel.portPairs_exact.mp (pick_ports choice)
      rw [step,choice,Option.elim_some,replace] at board
      obtain ⟨r,listed,bit,literal⟩ := CNF.mem_vars.mp board
      rcases List.mem_append.mp listed with fromOld | fromNew
      · exact mem_keys.mpr (.inl (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp fromOld).1,bit,literal⟩))
      · have row : r ∈ table limit (prepare (packet s p inside)) := fromNew
        have edge : x ∈ ports p := (table_rows row).2 (x,bit) literal
        rcases (ports_exact ..).mp edge with left | right
        · exact left.symm ▸ keysUsed.1
        · exact right.symm ▸ keysUsed.2
  · obtain ⟨r,listed,atName⟩ := List.mem_flatMap.mp raw
    exact mem_keys.mpr (.inr (List.mem_flatMap.mpr ⟨r,(step_rows limit s).subset listed,atName⟩))

theorem step_clauses (limit : Nat) (s : State) :
    (step limit s).1.length ≤ s.1.length + 4 := by
  cases h : pick limit s with
  | none => simp [step,h]
  | some move =>
    obtain ⟨p,inside⟩ := move
    rw [step,h,Option.elim_some,replace,List.length_append]
    apply Nat.add_le_add (List.length_filter_le ..)
    have count := table_count (p := prepare (packet s p inside)) (ports_small p) limit
    apply count.trans
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (ports_small p)

theorem step_rank {k : Nat} (limit : Nat) {s : State} (min : 2 ≤ k)
    (rank : ∀ c ∈ s.1,c.length ≤ k) : ∀ c ∈ (step limit s).1,c.length ≤ k := by
  intro c used
  cases h : pick limit s with
  | none =>
    rw [step,h,Option.elim_none] at used
    exact rank c used
  | some move =>
    obtain ⟨p,inside⟩ := move
    rw [step,h,Option.elim_some,replace] at used
    rcases List.mem_append.mp used with original | generated
    · exact rank c (List.mem_filter.mp original).1
    · have row : c ∈ table limit (prepare (packet s p inside)) := generated
      exact (table_rows row).1.trans ((ports_small p).trans min)

def core (limit : Nat) (s : State) : State := ((step limit)^[s.2.length]) s

theorem iteration {limit : Nat} (s : State) (round : Nat) :
    let u := ((step limit)^[round]) s
    u.2.Sublist s.2 ∧ Projected.keys u ⊆ Projected.keys s ∧
      u.1.length ≤ s.1.length+4*round ∧
      ∀ k, 2 ≤ k → (∀ c ∈ s.1,c.length ≤ k) → ∀ c ∈ u.1,c.length ≤ k := by
  induction round with
  | zero => exact ⟨List.Sublist.refl _,fun _ a => a,by simp,fun _ _ h => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(step_rows ..).trans ih.1,fun _ used => ih.2.1 (step_labels limit _ used),?_,?_⟩
    · have inc := step_clauses limit (((step limit)^[n]) s)
      have prev := ih.2.2.1
      omega
    · exact fun k min rank => step_rank limit min (ih.2.2.2 k min rank)

theorem stop_after {limit : Nat} {s : State} {n : Nat} (room : s.2.length ≤ n) :
    pick limit (((step limit)^[n]) s) = none := by
  induction n generalizing s with
  | zero =>
    change pick limit s = none
    cases h : pick limit s with
    | none => rfl
    | some step => have shorter := step_strict h; omega
  | succ n ih =>
    cases h : pick limit s with
    | none =>
      have fixed : step limit s = s := by simp [step,h]
      rwa [Function.iterate_fixed fixed]
    | some move =>
      rw [Function.iterate_succ_apply]
      exact ih (by have shorter := step_strict h; omega)

theorem core_fixed (limit : Nat) (s : State) : pick limit (core limit s) = none :=
  stop_after (by rfl)

theorem core_width (limit : Nat) {s : State} (width : Width s) : Width (core limit s) :=
  (iteration (limit := limit) s s.2.length).2.2.2 2 le_rfl width

theorem core_sat (limit : Nat) {s : State} (width : Width s) : Sat (core limit s) ↔ Sat s := by
  have sound (n : Nat) : Sat (((step limit)^[n]) s) ↔ Sat s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_sat limit ((iteration (limit := limit) s n).2.2.2 2 le_rfl width)).trans ih
  exact sound _

def normalize (limit : Nat) (q : Query) : State := core limit (RegionPeel.normalize limit q)

def answer (s : State) : Option Bool :=
  if TwoSAT.solve s.1 then
    if s.2.isEmpty then some true else none
  else some false

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (answer (normalize limit q)).orElse (fun _ => RegionPeel.solve limit cap q)

attribute [local irreducible] core

private theorem start_width (limit : Nat) (q : Query) : Width (RegionPeel.normalize limit q) := by
  unfold Width RegionPeel.normalize
  rw [RegionPeel.core_frame,Projected.normalize]
  exact Projected.core_width (initial_width q)

theorem normalize_width (limit : Nat) (q : Query) : Width (normalize limit q) :=
  core_width limit (start_width limit q)

theorem normalize_exact (limit : Nat) (q : Query) : Sat (normalize limit q) ↔ Pinned q :=
  (core_sat limit (start_width limit q)).trans (RegionPeel.normalize_exact limit q)

theorem answer_sound {s : State} (width : Width s) {b : Bool} (h : answer s = some b) :
    b = true ↔ Sat s := by
  have narrow : ∀ c ∈ s.1,c.length ≤ 2 := width
  have exactSolve : TwoSAT.solve s.1 = true ↔ s.1.Satisfiable := by
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right narrow]
  cases status : TwoSAT.solve s.1 with
  | false =>
    have low : b = false := by simpa [answer,status] using h.symm
    have no : ¬ Sat s := fun ⟨a,board,_⟩ => Bool.noConfusion
      (status.symm.trans (exactSolve.mpr ⟨a,board⟩))
    simp [low,no]
  | true =>
    cases raw : s.2 with
    | nil =>
      have yes : b = true := by simpa [answer,status,raw] using h.symm
      obtain ⟨a,board⟩ := exactSolve.mp status
      have sat : Sat s := ⟨a,board,by simp [Source,raw]⟩
      simp [yes,sat]
    | cons c rest => simp [answer,status,raw] at h

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (h : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases known : answer (normalize limit q) with
  | none => exact RegionPeel.solve_sound (by simpa [solve,known] using h)
  | some resolved =>
    have same : resolved = b := by simpa [solve,known] using h
    subst b
    exact (answer_sound (normalize_width limit q) known).trans (normalize_exact limit q)

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (old : RegionPeel.solve limit cap q = some b) :
    solve limit cap q = some b := by
  cases known : answer (normalize limit q) with
  | none => simpa [solve,known] using old
  | some val =>
    have trusted := (answer_sound (normalize_width limit q) known).trans (normalize_exact limit q)
    have same := Bool.eq_iff_iff.mpr (trusted.trans (RegionPeel.solve_sound old).symm)
    simp [solve,known,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion
