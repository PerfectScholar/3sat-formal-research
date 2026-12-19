import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedOrder
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotCoreNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1800000

abbrev Stage := State × List Nat

def keys (s : State) : List Nat := (s.1.distinctVars ++ Pivot.names s.2).dedup

def start (s : State) : Stage := (s,keys s)

def pick (x : Stage) : Option Nat := x.2.find? (check x.1)

def applyKey (x : Stage) (p : Nat) : Stage := (advance x.1 p,x.2.filter (· != p))

def tick (x : Stage) : Stage := (pick x).elim x (applyKey x)

def core (s : State) : Stage := (tick^[ (keys s).length ]) (start s)

theorem history_width {root s : State} {ks removed : Finset Nat} (width : Width root)
    (trace : History root ks removed s) : Width s := by
  induction trace with
  | start => exact width
  | @choose _ _ p _ _ _ _ ih => exact advance_width ih p

theorem history_labels {root s : State} {ks removed : Finset Nat}
    (trace : History root ks removed s) : s.1.flatten ⊆ root.1.flatten := by
  induction trace with
  | start => exact fun _ h => h
  | choose _ _ _ _ ih => exact fun _ h => ih (project_labels h)

theorem history_rows {root s : State} {ks removed : Finset Nat}
    (trace : History root ks removed s) : s.2.Sublist root.2 := by
  rw [(history_represents trace).1]
  exact List.filter_sublist

def Progress (root : State) (x : Stage) : Prop :=
  ∃ removed, History root (keys root).toFinset removed x.1 ∧
    ∀ p, p ∈ x.2 ↔ p ∈ keys root ∧ p ∉ removed

theorem progress_start (s : State) : Progress s (start s) :=
  ⟨∅,.start,by intro p; simp [start]⟩

theorem progress_tick {root : State} {x : Stage} (width : Width root) (past : Progress root x) :
    Progress root (tick x) := by
  cases move : pick x with
  | none => simpa [tick,move] using past
  | some p =>
    have listed : p ∈ x.2 := List.mem_of_find?_eq_some move
    obtain ⟨removed,trace,remain⟩ := past
    obtain ⟨named,fresh⟩ := (remain p).mp listed
    have safe := (check_exact (history_width width trace) p).mp (List.find?_some move)
    rw [tick,move,Option.elim_some]
    refine ⟨insert p removed,.choose trace (List.mem_toFinset.mpr named) fresh safe,?_⟩
    intro v
    change v ∈ x.2.filter (· != p) ↔ _
    rw [List.mem_filter,remain v,bne_iff_ne]
    simp only [Finset.mem_insert,not_or]
    tauto

theorem progress_iterate {s : State} (width : Width s) (n : Nat) :
    Progress s ((tick^[n]) (start s)) := by
  induction n with
  | zero => exact progress_start s
  | succ n ih => rw [Function.iterate_succ_apply']; exact progress_tick width ih

private theorem tick_strict {x : Stage} {p : Nat} (moved : pick x = some p) :
    (tick x).2.length < x.2.length := by
  rw [tick,moved,Option.elim_some,applyKey]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨p,List.mem_of_find?_eq_some moved,by simp⟩

theorem stops_after {n : Nat} {x : Stage} (fuel : x.2.length ≤ n) :
    pick ((tick^[n]) x) = none := by
  induction n generalizing x with
  | zero =>
    have empty : x.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [pick,empty]
  | succ n ih =>
    cases move : pick x with
    | none =>
      have stable : tick x = x := by simp [tick,move]
      simpa only [Function.iterate_fixed stable] using move
    | some p =>
      rw [Function.iterate_succ_apply]
      exact ih (by have lower := tick_strict move; omega)

theorem core_history {s : State} (narrow : Width s) :
    ∃ gone, History s (keys s).toFinset gone (core s).1 ∧ Terminal s (keys s).toFinset gone := by
  obtain ⟨gone,trace,remains⟩ := progress_iterate narrow (keys s).length
  have no : pick (core s) = none := stops_after (by rfl)
  refine ⟨gone,trace,fun p inKeys fresh ready => ?_⟩
  have appears := (remains p).mpr ⟨List.mem_toFinset.mp inKeys,fresh⟩
  have accepted := (check_exact (history_width narrow trace) p).mpr
    ((represented_ready (history_represents trace) p).mpr ready)
  change check (core s).1 p = true at accepted
  have fails := (List.find?_eq_none.mp no) p appears
  simp [accepted] at fails

theorem core_width {s : State} (narrow : Width s) : Width (core s).1 := by
  obtain ⟨_,record,_⟩ := core_history narrow
  exact history_width narrow record

theorem core_sat {s : State} (narrow : Width s) : Sat (core s).1 ↔ Sat s := by
  obtain ⟨_,record,_⟩ := core_history narrow
  exact history_pinned_sat record

theorem core_identifies_terminal {s t : State} {gone : Finset Nat} (narrow : Width s)
    (other : History s (keys s).toFinset gone t) (stopped : Terminal s (keys s).toFinset gone) :
    (core s).1.2 = t.2 ∧ ∀ a : Nat → Bool,(core s).1.1.eval a = t.1.eval a := by
  obtain ⟨_,run,done⟩ := core_history narrow
  exact (terminal_same run other done stopped).2

def normalize (q : Query) : Stage := core (initial q)

def solve (cap : Nat) (q : Query) : Option Bool :=
  let result := (normalize q).1
  if result.2.isEmpty then some (TwoSAT.solve result.1) else RelPivot.solve cap q

theorem solve_sound {cap : Nat} {q : Query} {b : Bool} (out : solve cap q = some b) :
    b = true ↔ Pinned q := by
  cases empty : (normalize q).1.2 with
  | nil =>
    have fixed : TwoSAT.solve (normalize q).1.1 = b := by simpa [solve,empty] using out
    have width : ∀ c ∈ (normalize q).1.1,c.length ≤ 2 := core_width (initial_width q)
    rw [← fixed,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
    have collapse : (normalize q).1.1.Satisfiable ↔ Sat (normalize q).1 := by
      simp [CNF.Satisfiable,Sat,Model,SignedSharing.Source,empty]
    exact collapse.trans ((core_sat (initial_width q)).trans (initial_sat q))
  | cons r tail => exact RelPivot.solve_sound (by simpa [solve,empty] using out)

theorem retains {cap : Nat} {q : Query} {b : Bool} (out : RelPivot.solve cap q = some b) :
    solve cap q = some b := by
  cases empty : (normalize q).1.2 with
  | nil =>
    have yes : solve cap q = some (TwoSAT.solve (normalize q).1.1) := by simp [solve,empty]
    have same := Bool.eq_iff_iff.mpr ((solve_sound yes).trans (RelPivot.solve_sound out).symm)
    simpa [same] using yes
  | cons r tail => simpa [solve,empty] using out

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
