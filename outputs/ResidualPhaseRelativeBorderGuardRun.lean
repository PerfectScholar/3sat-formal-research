import ResidualPhaseRelativeBorderGuardSlice

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows outsideRows)
open PhaseJoin.Cofactor
open Obstruction (two_unused variable_untouched)

set_option maxHeartbeats 900000
attribute [local irreducible] HullSplit.solve

private theorem local_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) (inside : List Nat) :
    (localRows f inside).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
  (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_local.mp hr).1

private theorem compatible_model {n : Nat} {f : CNF Nat} (layout : Layout n f) {a : Nat → Bool} (model : f.eval a = true) (xs : List Nat) :
    Compatible n (xs.map fun v => (v,a v)) := by
  intro l hl on
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
  exact layout.forces on (show v∈[v] from List.mem_cons_self) (local_model model [v])

private theorem two_local_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) {q : TwoTerminal.Region}
    (allowed : TwoTerminal.Allowed f q.2.length q.1 q.2) (a : Nat → Bool)
    (model : f.eval a = true) :
    HullSplit.solve (TwoTerminal.specification f q.1 q.2 (a q.1.1) (a q.1.2)) = none := by
  obtain ⟨_,_,_,nonempty,used,_,closed⟩ := allowed
  let names : List Nat := [q.1.1,q.1.2]
  let pins : Clause Nat := names.map fun v => (v,a v)
  apply layout_slice_pending layout pins (by change 2 ≤ 3; decide) enough (compatible_model layout model names) q.2
  · apply layout_covers_by_links layout (border := names) (by change 2 ≤ 3; decide) nonempty used
    intro r hr l hl
    simpa [names] using closed r hr l hl
  · exact ⟨a,by
      change (TwoTerminal.specification f q.1 q.2 (a q.1.1) (a q.1.2)).eval a = true
      rw [TwoTerminal.specification,CNF.eval_restrict,CNF.eval_restrict,Function.update_eq_self,Function.update_eq_self]
      exact local_model model q.2⟩

theorem layout_two_scanner_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) : HullRegion.detect f = none := by
  cases detected : HullRegion.detect f with
  | none => rfl
  | some out =>
    obtain ⟨q,_,hit⟩ := HullRegion.detect_spec detected
    obtain ⟨⟨allowed,_,_⟩,g,summary,_⟩ := HullRegion.attempt_read hit
    obtain ⟨a,model⟩ := layout.sat
    have answered := (HullRegion.summarize_ready f q).mp (show (HullRegion.summarize f q).isSome = true by
      rw [summary]; rfl) (a q.1.1,a q.1.2)
    rw [two_local_pending layout enough allowed a model] at answered
    contradiction

private def phasePins (b : Border) (s : Phase) : Clause Nat := [(b.1,s.1),(b.2.1,s.2.1),(b.2.2,s.2.2)]

private theorem compatible_phaseOf {n : Nat} {f : CNF Nat} (layout : Layout n f) {a : Nat → Bool} (model : f.eval a = true) (b : Border) :
    Compatible n (phasePins b (phaseOf b a)) := compatible_model layout model (names b)

private theorem three_local_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) {q : Region}
    (listed : q ∈ Search.regions f) (s : Phase) (compatible : Compatible n (phasePins q.1 s))
    (sat : (pin (localRows f q.2) q.1 s).Satisfiable) :
    HullSplit.solve (pin (localRows f q.2) q.1 s) = none := by
  obtain ⟨closed,_,used,nonempty⟩ := Search.region_spec listed
  exact layout_slice_pending layout (phasePins q.1 s) (by change 3 ≤ 3; decide) enough compatible q.2
    (layout_covers_by_links layout (border := names q.1) (by change 3 ≤ 3; decide) nonempty used closed.2.2) sat

theorem layout_three_scanner_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) : Search.detectThree f = none := by
  cases detect : Search.detectThree f with
  | none => rfl
  | some out =>
    obtain ⟨q,listed,hit⟩ := Search.detectThree_spec detect
    have ready := (Minimum.reduce_iff.mp (show (Minimum.reduce f q).isSome = true by rw [hit]; rfl)).1
    obtain ⟨a,model⟩ := layout.sat
    let s := phaseOf q.1 a
    have binary : (core f q).eval a = true := core_model
      ((CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_outside.mp hr).1)
    have feasible := (live_iff (Search.region_spec listed).1.1).mpr ⟨a,binary,rfl⟩
    have sat : (pin (localRows f q.2) q.1 s).Satisfiable := ⟨a,by
      rw [pin_eval,patch_self]; exact local_model model q.2⟩
    have pending := three_local_pending layout enough listed s (compatible_phaseOf layout model q.1) sat
    have present : (s,none) ∈ phaseAnswers f q := mem_phaseAnswers.mpr ⟨feasible,pending⟩
    have impossible := ready _ present
    contradiction

private theorem entry_positive {b : Border} {s : Phase} {parts : List (CNF Nat)}
    (hit : Pool.entry b s parts = some true) (g : CNF Nat) (used : g ∈ parts) :
    HullSplit.solve (pin g b s) = some true := by
  unfold Pool.entry HullSplit.meet at hit
  split at hit
  · contradiction
  · split at hit
    · rename_i all
      exact beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem used))
    · contradiction

private theorem phase_model {f : CNF Nat} {b : Border} (hb : b ∈ Search.borders f) {s : Phase}
    (feasible : Pool.feasible f b s = true) (accepts : Pool.entry b s (Pool.formulas f b) = some true) :
    ∃ a, f.eval a = true ∧ phaseOf b a = s := by
  obtain ⟨_,xy,yz⟩ := Search.mem_borders.mp hb
  have distinct : Distinct b := ⟨Nat.ne_of_lt xy,Nat.ne_of_lt (xy.trans yz),Nat.ne_of_lt yz⟩
  let t := patch b (fun _ => false) s
  have phase : phaseOf b t = s := phase_patch distinct s _
  have model : (Pool.exterior f b).eval t = true := by rwa [← Pool.feasible_eval,phase]
  have localSat := (Pool.entry_exact accepts).mp rfl
  obtain ⟨a,keeps,valid⟩ := (Pool.extends_iff hb t).mpr ⟨model,by simpa only [phase] using localSat⟩
  have off (v : Nat) (hv : v ∈ names b) : v ∉ (Pool.region f b).2 := by
    intro present
    have bad := (List.mem_filter.mp present).2
    simp [hv] at bad
  have same : phaseOf b a = phaseOf b t := Prod.ext (keeps _ (off _ (by simp [names])))
    (Prod.ext (keeps _ (off _ (by simp [names]))) (keeps _ (off _ (by simp [names]))))
  exact ⟨a,valid,same.trans phase⟩

private theorem layout_phase_cannot_accept {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) {b : Border}
    (hb : b ∈ Search.borders f) {s : Phase} (feasible : Pool.feasible f b s = true) :
    Pool.entry b s (Pool.formulas f b) ≠ some true := by
  intro yes
  obtain ⟨a,model,hs⟩ := phase_model hb feasible yes
  have compatible : Compatible n (phasePins b s) := hs ▸ compatible_phaseOf layout model b
  obtain ⟨i,hi,_,_,_,away,_⟩ := two_unused (phasePins b s) enough
  let seed := 3*i
  have live : seed ∈ f.distinctVars := layout.active (by dsimp [seed,labelCount]; omega)
  have off : seed ∉ names b := variable_untouched away (show seed / 3 = i by dsimp [seed]; omega)
  let g := f
  let pending := Blocks.offer (Search.fuel (Search.query g b)) (Search.query g b) seed
  have listed : (b,pending) ∈ Search.regions g := Search.region_of_seed hb live off
  have occurs : localRows g pending ∈ Pool.formulas g b := List.mem_map_of_mem (Search.mem_regions.mp listed).2
  have decided := entry_positive yes _ occurs
  have sat := (HullSplit.solve_exact decided).mp rfl
  rw [three_local_pending layout enough listed s compatible sat] at decided
  contradiction

theorem layout_boundary_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) {b : Border}
    (hb : b ∈ Search.borders f) : Pool.decideAt f b = none := by
  cases hit : Pool.decideAt f b with
  | none => rfl
  | some x =>
    have yes := (Pool.decideAt_exact hb hit).mpr (layout.sat)
    subst x
    unfold Pool.decideAt Pool.verdict at hit
    split at hit
    · rename_i accepted
      obtain ⟨⟨s,bit⟩,used,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp accepted)
      change bit = some true at eq
      subst bit
      obtain ⟨feasible,done⟩ := Pool.mem_answers.mp used
      exact (layout_phase_cannot_accept layout enough hb feasible done).elim
    · split at hit <;> contradiction

theorem layout_pool_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) : Pool.solve f = none := by
  unfold Pool.solve
  cases h : (Pool.decisions f).find? Option.isSome with
  | none => rfl
  | some out =>
    have sits := List.mem_of_find?_eq_some h
    have present : out.isSome = true := List.find?_some h
    obtain ⟨b,hb,bit⟩ := List.mem_map.mp sits
    rw [layout_boundary_pending layout enough hb] at bit
    rw [← bit] at present
    contradiction

theorem layout_run_fixed {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) : Search.run f = f := by
  have idle : Search.detect f = none := by
    simp [Search.detect,layout_two_scanner_pending layout enough,layout_three_scanner_pending layout enough]
  have stepIdle : Search.step f = f := by simp [Search.step,idle]
  have all (k : Nat) : Search.step^[k] f = f := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,stepIdle]
  exact all _

theorem layout_detect_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) :
    Search.detect f = none := by
  simp [Search.detect,layout_two_scanner_pending layout enough,layout_three_scanner_pending layout enough]

theorem layout_workflow_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) :
    Pool.solveAfterSearch f = none := by
  simp [Pool.solveAfterSearch,layout_run_fixed layout enough,layout_pending layout enough,layout_pool_pending layout enough]

theorem padded_two_scanner_pending {n : Nat} (enough : 5 ≤ n) : HullRegion.detect (padded n) = none :=
  layout_two_scanner_pending (padded_layout n) enough

theorem padded_three_scanner_pending {n : Nat} (enough : 5 ≤ n) : Search.detectThree (padded n) = none :=
  layout_three_scanner_pending (padded_layout n) enough

theorem padded_boundary_pending {n : Nat} (enough : 5 ≤ n) {b : Border}
    (hb : b ∈ Search.borders (padded n)) : Pool.decideAt (padded n) b = none :=
  layout_boundary_pending (padded_layout n) enough hb

theorem padded_pool_pending {n : Nat} (enough : 5 ≤ n) : Pool.solve (padded n) = none :=
  layout_pool_pending (padded_layout n) enough

theorem padded_run_fixed {n : Nat} (enough : 5 ≤ n) : Search.run (padded n) = padded n :=
  layout_run_fixed (padded_layout n) enough

theorem padded_workflow_pending {n : Nat} (enough : 5 ≤ n) : Obstruction.solveClean (padded n) = none := by
  rw [Obstruction.solveClean,strip_fixed]
  simp [padded_pending enough,layout_workflow_pending (padded_layout n) enough]

end CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction
