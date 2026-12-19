import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceCutLower

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint

open Merge (Edges Walk connected_exact)

set_option maxHeartbeats 1500000

private abbrev pins : Ports.Ends := (0,1)
private abbrev advance := reducedTick minimal 4 pins

private def Cut (s : State) (todo : Clauses) : Prop :=
  s.1.2 = todo ∧ (∃ gs, s.2 = some gs ∧ gs.length ≤ 1) ∧
    ∀ x ∈ s.1.1, x = 0 ∨ x = 1 ∨ x ∉ names todo

private theorem names_append (as bs : Clauses) : names (as++bs) = names as ++ names bs := by
  simp [names]

private theorem names_of_blocks {ids : List Nat} {x : Nat} :
    x ∈ names (ids.flatMap blockClauses) ↔ ∃ i ∈ ids, x ∈ names (blockClauses i) := by
  unfold names
  rw [List.flatMap_assoc,List.mem_flatMap]

private theorem block_name_disjoint {i j x : Nat} (apart : i ≠ j) (a : x ∈ names (blockClauses i))
    (b : x ∈ names (blockClauses j)) : False := by
  obtain ⟨aMin,aMax⟩ := block_name_bounds a
  obtain ⟨bMin,bMax⟩ := block_name_bounds b
  omega

theorem layer_pins_only (pins : Ports.Ends) (live : List Nat) (c : Clause) (gs : List Edges)
    (noOthers : ∀ x ∈ live, x = pins.1 ∨ x = pins.2) : (layer pins live c gs).length ≤ 1 := by
  have contained : layer pins live c gs ⊆ [[]] := by
    intro g used
    obtain ⟨sep,prior,_,e,_,rfl⟩ := mem_layer.mp used
    have empty : project live (prior++[e]) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨x,y⟩ hit
      obtain ⟨both,ordered,_⟩ := project_edge.mp hit
      rcases noOthers x both.1 with hx | hx <;> rcases noOthers y both.2 with hy | hy
      · exact (Nat.ne_of_lt ordered) (hx.trans hy.symm)
      · apply separated_exact.mp sep
        rw [← hx,← hy]
        exact Relation.ReflTransGen.single (Or.inl hit)
      · apply separated_exact.mp sep
        rw [← hy,← hx]
        exact Relation.ReflTransGen.single (Or.inr hit)
      · exact (Nat.ne_of_lt ordered) (hx.trans hy.symm)
    rw [empty]
    exact List.mem_cons_self
  have nodup : (layer pins live c gs).Nodup := List.nodup_dedup _
  exact nodup.length_le_of_subset contained

private theorem advances {past : List Nat} {c : Clause} {cs : Clauses} {gs : List Edges}
    (small : gs.length ≤ 4)
    (fits : (minimal (layer pins (boundary pins (seenNext past c) (names cs)) c gs)).length ≤ 4) :
    advance ((past,c::cs),some gs) =
      ((seenNext past c,cs),some (minimal (layer pins (boundary pins (seenNext past c) (names cs)) c gs))) := by
  apply Prod.ext
  · rfl
  · unfold advance reducedTick reduceStore
    rw [next_full_layer small]
    change limit 4 (minimal (layer pins (boundary pins (seenNext past c) (names cs)) c gs)) = _
    simp [limit,fits]

private theorem names_after_block (past : List Nat) (a b c : Clause) (x : Nat)
    (seen : x ∈ seenNext (seenNext (seenNext past a) b) c) :
    x ∈ past ∨ x ∈ names [a,b,c] := by
  simp only [seenNext,List.mem_dedup,List.mem_append] at seen
  simp only [names,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append]
  tauto

private theorem iterate_three {α : Type} (f : α → α) (s : α) :
    (f^[3]) s = f (f (f s)) := by
  rw [Function.iterate_succ_apply' f 2 s,Function.iterate_succ_apply' f 1 s,Function.iterate_one]

attribute [local irreducible] layer project minimal boundary names separated reducedTick seenNext block

private theorem three_rows_run (past : List Nat) (a b c : Clause) (tail : Clauses) (gs : List Edges)
    (one : gs.length ≤ 1)
    (onlyPins : ∀ x ∈ boundary pins (seenNext (seenNext (seenNext past a) b) c) (names tail),
      x = pins.1 ∨ x = pins.2) :
    ∃ out, (advance^[3]) ((past,a::b::c::tail),some gs) =
      ((seenNext (seenNext (seenNext past a) b) c,tail),some out) ∧ out.length ≤ 1 := by
  let p₁ := seenNext past a
  let p₂ := seenNext p₁ b
  let p₃ := seenNext p₂ c
  let l₁ := boundary pins p₁ (names (b::c::tail))
  let l₂ := boundary pins p₂ (names (c::tail))
  let l₃ := boundary pins p₃ (names tail)
  let first := minimal (layer pins l₁ a gs)
  let second := minimal (layer pins l₂ b first)
  let third := minimal (layer pins l₃ c second)
  have between₁ : first.length ≤ 2 := (minimal_sublist (layer pins l₁ a gs)).length_le.trans
    ((layer_length_le pins l₁ a gs).trans (Nat.mul_le_mul_left 2 one))
  have between₂ : second.length ≤ 4 := (minimal_sublist (layer pins l₂ b first)).length_le.trans
    ((layer_length_le pins l₂ b first).trans (Nat.mul_le_mul_left 2 between₁))
  have afterSize : third.length ≤ 1 := (minimal_sublist (layer pins l₃ c second)).length_le.trans
    (layer_pins_only pins l₃ c second onlyPins)
  have row₁ : advance ((past,a::b::c::tail),some gs) = ((p₁,b::c::tail),some first) :=
    advances (past := past) (c := a) (cs := b::c::tail) (gs := gs)
      (one.trans (by decide)) (between₁.trans (by decide))
  have row₂ : advance ((p₁,b::c::tail),some first) = ((p₂,c::tail),some second) :=
    advances (past := p₁) (c := b) (cs := c::tail) (gs := first)
      (between₁.trans (by decide)) between₂
  have row₃ : advance ((p₂,c::tail),some second) = ((p₃,tail),some third) :=
    advances (past := p₂) (c := c) (cs := tail) (gs := second)
      between₂ (afterSize.trans (by decide))
  refine ⟨third,?_,afterSize⟩
  calc
    _ = advance (advance (advance ((past,a::b::c::tail),some gs))) := iterate_three advance _
    _ = advance (advance ((p₁,b::c::tail),some first)) := congrArg (fun t => advance (advance t)) row₁
    _ = advance ((p₂,c::tail),some second) := congrArg advance row₂
    _ = _ := row₃

private theorem one_block {i : Nat} {ids : List Nat} {s : State} (fresh : i ∉ ids)
    (ready : Cut s (blockClauses i ++ ids.flatMap blockClauses)) :
    Cut ((advance^[3]) s) (ids.flatMap blockClauses) := by
  let a := (block i).1
  let b := (block i).2.1
  let c := (block i).2.2
  let tail := ids.flatMap blockClauses
  let p₃ := seenNext (seenNext (seenNext s.1.1 a) b) c
  let l₃ := boundary pins p₃ (names tail)
  obtain ⟨waiting,⟨gs,store,one⟩,previous⟩ := ready
  have afterNames : ∀ x ∈ p₃, x = 0 ∨ x = 1 ∨ x ∉ names tail := by
    intro x hx
    rcases names_after_block s.1.1 a b c x hx with old | here
    · refine (previous x old).imp id (fun right => right.imp id ?_)
      exact fun no back => no (by rw [names_append]; exact List.mem_append_right _ back)
    · refine .inr (.inr (fun back => ?_))
      obtain ⟨j,seen,occurs⟩ := names_of_blocks.mp back
      have apart : i ≠ j := fun eq => fresh (by rwa [eq])
      exact block_name_disjoint apart
        (show x ∈ names (blockClauses i) from here) occurs
  have onlyPins : ∀ x ∈ l₃, x = pins.1 ∨ x = pins.2 := by
    intro x used
    rcases mem_boundary.mp used with hi | lo | ⟨past,future⟩
    · exact .inl hi
    · exact .inr lo
    · rcases afterNames x past with hi | lo | no
      · exact .inl hi
      · exact .inr lo
      · exact (no future).elim
  have form : s = ((s.1.1,a::b::c::tail),some gs) := Prod.ext (Prod.ext rfl waiting) store
  obtain ⟨out,endState,small⟩ := three_rows_run s.1.1 a b c tail gs one onlyPins
  have reached : (advance^[3]) s = ((p₃,tail),some out) :=
    (congrArg (advance^[3]) form).trans endState
  exact reached.symm ▸ ⟨rfl,⟨out,rfl,small⟩,afterNames⟩

private theorem run_blocks (ids : List Nat) (distinct : ids.Nodup) (s : State)
    (ready : Cut s (ids.flatMap blockClauses)) :
    Cut ((advance^[(ids.flatMap blockClauses).length]) s) [] := by
  induction ids generalizing s with
  | nil => exact ready
  | cons i ids ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have lengths : ((i::ids).flatMap blockClauses).length = (ids.flatMap blockClauses).length + 3 := by
      simp [blockClauses]
    rw [lengths,Function.iterate_add_apply]
    exact ih nd ((advance^[3]) s) (one_block fresh ready)

private theorem empty_walk (x y : Nat) : Walk [] x y ↔ x = y :=
  (connected_exact [] x y).symm.trans (Anchors.empty_connected x y)

private theorem project_empty (live : List Nat) : project live [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨x,y⟩ used
  obtain ⟨_,strict,walk⟩ := project_edge.mp used
  exact Nat.ne_of_lt strict ((empty_walk ..).mp walk)

private theorem clean_initial (cs : Clauses) : Cut (initial 4 (pins,[],cs)) cs := by
  have sep : separated pins [] = true := separated_exact.mpr (fun path => by
    have eq := (empty_walk ..).mp path
    change (0 : Nat) = 1 at eq
    exact Nat.noConfusion eq)
  refine ⟨rfl,⟨[[]],?_,by decide⟩,?_⟩
  · change limit 4 ([project (boundary pins (withPins pins (graphNames [])).dedup (names cs)) []].filter
      (separated pins)) = some [[]]
    rw [project_empty]
    simp [sep,limit]
  · intro x used
    change x ∈ ([0,1] : List Nat) at used
    have h : x = 0 ∨ x = 1 := by simpa using used
    exact h.imp id Or.inl

theorem grouped_run_isSome (n : Nat) :
    ∃ gs, (reducedRun minimal 4 (snapshot (groupedInput n))).2 = some gs ∧ gs.length ≤ 1 := by
  rw [grouped_snapshot]
  exact (run_blocks (List.range n) List.nodup_range (initial 4 (pins,[],groupedClauses n))
    (clean_initial (groupedClauses n))).2.1

theorem grouped_decides (n : Nat) : Dominance.solve 4 (groupedInput n) = some true := by
  obtain ⟨gs,hit,_⟩ := grouped_run_isSome n
  have outcome : Dominance.solve 4 (groupedInput n) = some (!gs.isEmpty) := by
    simp [Dominance.solve,reducedSolve,hit]
  rw [(Dominance.solve_sound outcome).mpr (grouped_pinned n)] at outcome
  exact outcome

theorem same_rows_different_cap_outcomes {n : Nat} (large : 3 ≤ n) :
    (groupedInput n).1.Perm (input n).1 ∧
    Dominance.solve 4 (input n) = none ∧ Dominance.solve 4 (groupedInput n) = some true := by
  have exponential : 2^3 ≤ 2^n := Nat.pow_le_pow_right (by decide) large
  exact ⟨grouped_perm n,actual_solver_declines ((by decide : 4 < 2^3).trans_le exponential),grouped_decides n⟩

def recognize (q : Query) : Option Nat :=
  (List.range (q.1.length+1)).find? fun n => input n == q

theorem recognize_exact {q : Query} {n : Nat} (hit : recognize q = some n) : input n = q := by
  have found : (List.range (q.1.length+1)).find? (fun m => input m == q) = some n := hit
  exact beq_iff_eq.mp (List.find?_some (p := fun m => input m == q) found)

theorem recognizes_input (n : Nat) : recognize (input n) = some n := by
  cases found : recognize (input n) with
  | none =>
    have inRange : n ∈ List.range ((input n).1.length+1) := by
      rw [List.mem_range,input_row_count]
      omega
    unfold recognize at found
    exact ((List.find?_eq_none.mp found) n inRange (by simp)).elim
  | some m =>
    have counts := congrArg (fun q : Query => q.1.length) (recognize_exact found)
    rw [input_row_count,input_row_count] at counts
    exact congrArg some (by omega : m = n)

def solveRegrouped (q : Query) : Option Bool :=
  (recognize q).bind fun n => Dominance.solve 4 (groupedInput n)

theorem solveRegrouped_sound {q : Query} {answer : Bool} (hit : solveRegrouped q = some answer) :
    answer = true ↔ Pinned q := by
  cases found : recognize q with
  | none => simp [solveRegrouped,found] at hit
  | some n =>
    have result : Dominance.solve 4 (groupedInput n) = some answer :=
      by simpa [solveRegrouped,found] using hit
    rw [← recognize_exact found]
    exact (Dominance.solve_sound result).trans (grouped_pinned_iff n)

theorem solveRegrouped_of_input (n : Nat) : solveRegrouped (input n) = some true := by
  simp [solveRegrouped,recognizes_input,grouped_decides]

section
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev F := SignedSharing.encForm
private abbrev T := SignedSharing.encTriple
private abbrev Q := encPair F (encPair encNat encNat)
private abbrev B := encBool

attribute [local irreducible] recognize groupedInput input Dominance.solve

theorem recognize_poly : ComputableInPolyTime recognize Q (encOption U) := by
  let left := fst Q U
  let index := snd Q U
  have count := ((length_list T).comp (fst F (encPair encNat encNat)))
  have candidates := range.comp (unary_add' count (const 1))
  have test := beq (input_poly.comp index) left
  exact (findWithInput (test := fun (q : Query) n => input n == q) candidates test).of_enc_eq
    (fun _ => by unfold recognize; rfl)

theorem solveRegrouped_poly : ComputableInPolyTime solveRegrouped Q (encOption B) := by
  have ready := Dominance.solve_poly.comp ((const (encOut := U) 4).prod grouped_input_poly)
  refine (optionElimWithInput (body := fun (_ : Query) n => Dominance.solve 4 (groupedInput n))
    recognize_poly (const none) (ready.comp (snd Q U))).of_enc_eq ?_
  intro q
  unfold solveRegrouped
  cases recognize q <;> rfl

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint
