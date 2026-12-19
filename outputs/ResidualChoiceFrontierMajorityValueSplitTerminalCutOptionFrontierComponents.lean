import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceTrace
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Components

open Merge (Edges)
open Ports (parts body groundCheck report)
open Dominance (layer_length_le next_full_layer)

set_option maxHeartbeats 1200000

def reports (ask : Query → Option Bool) (q : Query) : List (Option Bool) :=
  (parts q.1 q.2).map fun region => ask (body q.1 region,q.2)

def factor (ask : Query → Option Bool) (q : Query) : Option Bool :=
  if q.2.1 == q.2.2 || !groundCheck q.1 q.2 then some false else report (reports ask q)

theorem factor_sound {ask : Query → Option Bool}
    (valid : ∀ {q value}, ask q = some value → (value = true ↔ Pinned q))
    {q : Query} {value : Bool} (hit : factor ask q = some value) : value = true ↔ Pinned q := by
  by_cases apart : q.2.1 = q.2.2
  · have no : ¬ Pinned q := fun yes => ((Ports.components_exact q).mp yes).1 apart
    have out : value = false := by simpa [factor,apart] using hit.symm
    simp [out,no]
  by_cases ground : groundCheck q.1 q.2 = true
  · have localAnswer : report (reports ask q) = some value := by simpa [factor,apart,ground] using hit
    cases value
    · obtain ⟨region,present,bad⟩ := List.mem_map.mp ((Ports.report_false _).mp localAnswer)
      have no : ¬ Pinned q := fun yes =>
        Bool.noConfusion ((valid bad).mpr (((Ports.components_exact q).mp yes).2.2 region present))
      simp [no]
    · have each := (Ports.report_true _).mp localAnswer
      have all : ∀ region ∈ parts q.1 q.2, Pinned (body q.1 region,q.2) := by
        intro region live
        exact (valid (each _ (List.mem_map_of_mem live))).mp rfl
      exact ⟨fun _ => (Ports.components_exact q).mpr ⟨apart,ground,all⟩,fun _ => rfl⟩
  · have no : ¬ Pinned q := fun yes => ground ((Ports.components_exact q).mp yes).2.1
    have out : value = false := by simpa [factor,apart,Bool.eq_false_iff.mpr ground] using hit.symm
    simp [out,no]

theorem factor_total {ask : Query → Option Bool} {q : Query}
    (all : ∀ region ∈ parts q.1 q.2, ∃ value, ask (body q.1 region,q.2) = some value) :
    ∃ value, factor ask q = some value := by
  by_cases stop : (q.2.1 == q.2.2 || !groundCheck q.1 q.2) = true
  · exact ⟨false,by simp [factor,stop]⟩
  rw [factor,ite_eq_right stop]
  by_cases no : some false ∈ reports ask q
  · exact ⟨false,(Ports.report_false _).mpr no⟩
  · refine ⟨true,(Ports.report_true _).mpr ?_⟩
    intro value kept
    obtain ⟨region,present,rfl⟩ := List.mem_map.mp kept
    obtain ⟨out,answered⟩ := all region present
    cases out
    · exact (no (List.mem_map.mpr ⟨region,present,answered⟩)).elim
    · exact answered

theorem prepared_length (q : Query) : (prepare q).2.length ≤ q.1.length := by
  unfold prepare residual obligations
  refine (List.length_filter_le ..).trans ?_
  rw [List.length_map]
  exact List.length_filter_le ..

attribute [local irreducible] separated project names graphNames boundary layer Dominance.minimal

private theorem set_initial {cap : Nat} (d : Data) (room : 1 ≤ cap) :
    ∃ gs, (initial cap d).2 = some gs ∧ gs.length ≤ 1 := by
  let old := (withPins d.1 (graphNames d.2.1)).dedup
  let g := project (boundary d.1 old (names d.2.2)) d.2.1
  let gs := [g].filter (separated d.1)
  have size : gs.length ≤ 1 := List.length_filter_le ..
  refine ⟨gs,?_,size⟩
  change limit cap gs = some gs
  simp [limit,size.trans room]

private theorem next_within_budget {cap i : Nat} {pins : Ports.Ends} {s : State} {gs : List Edges}
    (stored : s.2 = some gs) (small : gs.length ≤ 2^i) (room : 2^(i+1) ≤ cap) :
    ∃ ys, (reducedTick Dominance.minimal cap pins s).2 = some ys ∧ ys.length ≤ 2^(i+1) := by
  have prev : 2^i ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)
  rcases s with ⟨⟨past,cs⟩,store⟩
  change store = some gs at stored
  subst store
  have capNow := small.trans (prev.trans room)
  cases cs with
  | nil =>
    have size : (Dominance.minimal gs).length ≤ 2^(i+1) :=
      (Dominance.minimal_sublist gs).length_le.trans (small.trans prev)
    refine ⟨Dominance.minimal gs,?_,size⟩
    simp [reducedTick,reduceStore,tick,limit,size.trans room]
  | cons c cs =>
    let fresh := layer pins (boundary pins (seenNext past c) (names cs)) c gs
    have size : (Dominance.minimal fresh).length ≤ 2^(i+1) := by
      refine (Dominance.minimal_sublist fresh).length_le.trans ((layer_length_le ..).trans ?_)
      have growth := Nat.mul_le_mul_left 2 small
      rw [pow_succ,Nat.mul_comm (2^i) 2]
      exact growth
    refine ⟨Dominance.minimal fresh,?_,size⟩
    change (((tick (2*cap) pins ((past,c::cs),some gs)).2).bind
      (fun hs => limit cap (Dominance.minimal hs))) = some (Dominance.minimal fresh)
    rw [next_full_layer capNow]
    change limit cap (Dominance.minimal fresh) = some (Dominance.minimal fresh)
    simp [limit,size.trans room]

theorem run_total_at_rows {cap : Nat} (d : Data) (budget : 2^d.2.2.length ≤ cap) :
    ∃ gs, (reducedRun Dominance.minimal cap d).2 = some gs := by
  have trace (i : Nat) (enough : i ≤ d.2.2.length) :
      ∃ gs, ((reducedTick Dominance.minimal cap d.1)^[i] (initial cap d)).2 = some gs ∧ gs.length ≤ 2^i := by
    induction i with
    | zero =>
      have yes : 1 ≤ cap := by
        have atEmpty := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le d.2.2.length)
        exact (atEmpty.trans budget : 2^0 ≤ cap)
      exact set_initial d yes
    | succ i ih =>
      obtain ⟨gs,stored,small⟩ := ih (Nat.le_of_succ_le enough)
      rw [Function.iterate_succ_apply']
      exact next_within_budget stored small ((Nat.pow_le_pow_right (by decide : 0 < 2) enough).trans budget)
  obtain ⟨gs,store,_⟩ := trace d.2.2.length le_rfl
  exact ⟨gs,store⟩

theorem local_total {cap : Nat} {q : Query} (big : 2^(prepare q).2.length ≤ cap) :
    ∃ value, Dominance.solve cap q = some value := by
  obtain ⟨gs,ok⟩ := run_total_at_rows (snapshot q) big
  exact ⟨!gs.isEmpty,by simp only [Dominance.solve,reducedSolve,ok,Option.map_some]⟩

def solve (cap : Nat) (q : Query) : Option Bool := factor (Dominance.solve cap) q

theorem solve_sound {cap : Nat} {q : Query} {value : Bool} (hit : solve cap q = some value) :
    value = true ↔ Pinned q :=
  factor_sound (fun ok => Dominance.solve_sound ok) hit

theorem solve_total_at_local_rows {cap : Nat} {q : Query}
    (room : ∀ region ∈ parts q.1 q.2, 2^(prepare (body q.1 region,q.2)).2.length ≤ cap) :
    ∃ value, solve cap q = some value :=
  factor_total (fun region used => local_total (room region used))

theorem solve_total_at_part_size {cap k : Nat} {q : Query} (big : 2^k ≤ cap)
    (small : ∀ region ∈ parts q.1 q.2, (body q.1 region).length ≤ k) :
    ∃ value, solve cap q = some value :=
  solve_total_at_local_rows (fun r used =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) ((prepared_length (body q.1 r,q.2)).trans (small r used))).trans big)

section
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev F := SignedSharing.encForm
private abbrev Q := encPair F E
private abbrev O := encOption encBool

attribute [local irreducible] parts body groundCheck report Dominance.solve factor

theorem factor_poly {ask : Query → Option Bool} (efficient : ComputableInPolyTime ask Q O) :
    ComputableInPolyTime (factor ask) Q O := by
  let q := fst Q K
  let inside := snd Q K
  have menu := Ports.body_poly.comp (q.fst'.prod inside)
  have item := efficient.comp (menu.prod q.snd')
  have all := mapWithInput (f := fun (q : Query) region => ask (body q.1 region,q.2)) Ports.parts_poly item
  let pins := snd F E
  have bad := bool_or' (beq pins.fst' pins.snd') (bool_not.comp Ports.groundCheck_poly)
  exact (bad.ite (const (some false)) (Ports.report_poly.comp all)).of_enc_eq (fun _ => by unfold factor reports; rfl)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O :=
  factor_poly (Dominance.solve_poly.comp ((const (encOut := U) cap).prod id'))

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Components
