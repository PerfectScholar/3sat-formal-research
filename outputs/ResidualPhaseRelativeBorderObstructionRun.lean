import ResidualPhaseRelativeBorderObstructionFamily

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows outsideRows)
open PhaseJoin.Cofactor

set_option maxHeartbeats 850000

private theorem local_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) (inside : List Nat) :
    (localRows f inside).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
  (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_local.mp hr).1

private theorem covers_by_links {n : Nat} {border inside : List Nat} (nonempty : inside ≠ [])
    (used : inside ⊆ (padded n).distinctVars)
    (closed : ∀ r ∈ localRows (padded n) inside, ∀ l ∈ r, l.1 ∈ inside ∨ l.1 ∈ border) :
    ∀ v < 3*n, v ∉ border → v ∈ inside := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil inside nonempty
  intro v hv outside
  have r : link u v ∈ localRows (padded n) inside := TwoTerminal.mem_local.mpr
    ⟨padded_link (padded_names.mp (used hu)) hv,(u,true),List.mem_cons_self,hu⟩
  exact (closed _ r (v,true) (by simp [link])).resolve_right outside

private theorem two_local_pending {n : Nat} (enough : 5 ≤ n) {q : TwoTerminal.Region}
    (allowed : TwoTerminal.Allowed (padded n) q.2.length q.1 q.2) (a : Nat → Bool)
    (model : (padded n).eval a = true) :
    HullSplit.solve (TwoTerminal.specification (padded n) q.1 q.2 (a q.1.1) (a q.1.2)) = none := by
  obtain ⟨_,_,_,nonempty,used,_,closed⟩ := allowed
  let pins : Clause Nat := [(q.1.1,a q.1.1),(q.1.2,a q.1.2)]
  apply padded_slice_pending pins (show 2 + 2 ≤ n by omega) q.2
  · apply covers_by_links nonempty used
    intro r hr l hl
    simpa [pins] using closed r hr l hl
  · exact ⟨a,by
      change (TwoTerminal.specification (padded n) q.1 q.2 (a q.1.1) (a q.1.2)).eval a = true
      rw [TwoTerminal.specification,CNF.eval_restrict,CNF.eval_restrict,Function.update_eq_self,Function.update_eq_self]
      exact local_model model q.2⟩

theorem padded_two_scanner_pending {n : Nat} (enough : 5 ≤ n) : HullRegion.detect (padded n) = none := by
  cases detected : HullRegion.detect (padded n) with
  | none => rfl
  | some out =>
    obtain ⟨q,_,hit⟩ := HullRegion.detect_spec detected
    obtain ⟨⟨allowed,_,_⟩,g,summary,_⟩ := HullRegion.attempt_read hit
    obtain ⟨a,model⟩ := padded_sat n
    have answered := (HullRegion.summarize_ready (padded n) q).mp (show (HullRegion.summarize (padded n) q).isSome = true by
      rw [summary]; rfl) (a q.1.1,a q.1.2)
    rw [two_local_pending enough allowed a model] at answered
    contradiction

private def phasePins (b : Border) (s : Phase) : Clause Nat := [(b.1,s.1),(b.2.1,s.2.1),(b.2.2,s.2.2)]

private theorem three_local_pending {n : Nat} (enough : 5 ≤ n) {q : Region}
    (listed : q ∈ Search.regions (padded n)) (s : Phase)
    (sat : (pin (localRows (padded n) q.2) q.1 s).Satisfiable) :
    HullSplit.solve (pin (localRows (padded n) q.2) q.1 s) = none := by
  obtain ⟨closed,_,used,nonempty⟩ := Search.region_spec listed
  apply padded_slice_pending (phasePins q.1 s) enough q.2 _ sat
  exact covers_by_links nonempty used closed.2.2

theorem padded_three_scanner_pending {n : Nat} (enough : 5 ≤ n) : Search.detectThree (padded n) = none := by
  cases detected : Search.detectThree (padded n) with
  | none => rfl
  | some out =>
    obtain ⟨q,listed,hit⟩ := Search.detectThree_spec detected
    have ready := (Minimum.reduce_iff.mp (show (Minimum.reduce (padded n) q).isSome = true by rw [hit]; rfl)).1
    obtain ⟨a,model⟩ := padded_sat n
    let s := phaseOf q.1 a
    have binary : (core (padded n) q).eval a = true := core_model
      ((CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_outside.mp hr).1)
    have feasible := (live_iff (Search.region_spec listed).1.1).mpr ⟨a,binary,rfl⟩
    have sat : (pin (localRows (padded n) q.2) q.1 s).Satisfiable := ⟨a,by
      rw [pin_eval,patch_self]; exact local_model model q.2⟩
    have pending := three_local_pending enough listed s sat
    have present : (s,none) ∈ phaseAnswers (padded n) q := mem_phaseAnswers.mpr ⟨feasible,pending⟩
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

private theorem padded_phase_cannot_accept {n : Nat} (enough : 5 ≤ n) {b : Border}
    (hb : b ∈ Search.borders (padded n)) {s : Phase} : Pool.entry b s (Pool.formulas (padded n) b) ≠ some true := by
  intro yes
  obtain ⟨i,hi,_,_,_,away,_⟩ := two_unused (phasePins b s) enough
  let seed := 3*i
  have live : seed ∈ (padded n).distinctVars := padded_names.mpr (by dsimp [seed]; omega)
  have off : seed ∉ names b := variable_untouched away (show seed / 3 = i by dsimp [seed]; omega)
  let g := (padded n)
  let pending := Blocks.offer (Search.fuel (Search.query g b)) (Search.query g b) seed
  have listed : (b,pending) ∈ Search.regions g := Search.region_of_seed hb live off
  have occurs : localRows g pending ∈ Pool.formulas g b := List.mem_map_of_mem (Search.mem_regions.mp listed).2
  have decided := entry_positive yes _ occurs
  have sat := (HullSplit.solve_exact decided).mp rfl
  rw [three_local_pending enough listed s sat] at decided
  contradiction

theorem padded_boundary_pending {n : Nat} (enough : 5 ≤ n) {b : Border}
    (hb : b ∈ Search.borders (padded n)) : Pool.decideAt (padded n) b = none := by
  cases hit : Pool.decideAt (padded n) b with
  | none => rfl
  | some x =>
    have yes := (Pool.decideAt_exact hb hit).mpr (padded_sat n)
    subst x
    unfold Pool.decideAt Pool.verdict at hit
    split at hit
    · rename_i accepted
      obtain ⟨⟨s,bit⟩,used,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp accepted)
      change bit = some true at eq
      subst bit
      exact (padded_phase_cannot_accept enough hb (Pool.mem_answers.mp used).2).elim
    · split at hit <;> contradiction

theorem padded_pool_pending {n : Nat} (enough : 5 ≤ n) : Pool.solve (padded n) = none := by
  unfold Pool.solve
  cases h : (Pool.decisions (padded n)).find? Option.isSome with
  | none => rfl
  | some out =>
    have sits := List.mem_of_find?_eq_some h
    have present : out.isSome = true := List.find?_some h
    obtain ⟨b,hb,bit⟩ := List.mem_map.mp sits
    rw [padded_boundary_pending enough hb] at bit
    rw [← bit] at present
    contradiction

theorem padded_run_fixed {n : Nat} (enough : 5 ≤ n) : Search.run (padded n) = padded n := by
  have idle : Search.detect (padded n) = none := by
    simp [Search.detect,padded_two_scanner_pending enough,padded_three_scanner_pending enough]
  have stepIdle : Search.step (padded n) = padded n := by simp [Search.step,idle]
  have all (k : Nat) : Search.step^[k] (padded n) = padded n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,stepIdle]
  exact all _

theorem padded_workflow_pending {n : Nat} (enough : 5 ≤ n) : Pool.solveAfterSearch (padded n) = none := by
  simp [Pool.solveAfterSearch,padded_run_fixed enough,padded_pending (show 2 ≤ n by omega),padded_pool_pending enough]

def solveClean (f : CNF Nat) : Option Bool :=
  let g := strip f
  (HullSplit.solve g).orElse (fun _ => Pool.solveAfterSearch g)

theorem solveClean_exact {f : CNF Nat} {b : Bool} (hit : solveClean f = some b) : b = true ↔ f.Satisfiable := by
  have eq : (strip f).Satisfiable ↔ f.Satisfiable := exists_congr fun a => by rw [strip_eval]
  change (HullSplit.solve (strip f)).orElse (fun _ => Pool.solveAfterSearch (strip f)) = some b at hit
  cases h : HullSplit.solve (strip f) with
  | none => exact (Pool.solveAfterSearch_exact (by simpa [h] using hit)).trans eq
  | some v => exact (HullSplit.solve_exact (h.trans (by simpa [h] using hit))).trans eq

theorem solveClean_accepts (n : Nat) : solveClean (padded n) = some true := by
  simp [solveClean,strip_solves_padded]

theorem strip_size (f : CNF Nat) : Minimum.bits (strip f) ≤ Minimum.bits f :=
  BinaryBasis.sublist_encoding List.filter_sublist

open Turing.MultiTapeTM ComputableInPolyTime in
theorem solveClean_poly : ComputableInPolyTime solveClean encCNF (encOption encBool) := by
  have solver := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) HullSplit.solve_poly
    Pool.solveAfterSearch_poly ((optionSome encBool).comp (snd encCNF encBool))
  apply (solver.comp strip_poly).of_enc_eq
  intro f
  change (encOption encBool) ((HullSplit.solve (strip f)).orElse fun _ => Pool.solveAfterSearch (strip f)) =
    (encOption encBool) ((HullSplit.solve (strip f)).elim (Pool.solveAfterSearch (strip f)) some)
  cases HullSplit.solve (strip f) <;> rfl

theorem satisfiable_ternary_failure : ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧ f.Satisfiable ∧
    Pool.solveAfterSearch f = none ∧ solveClean f = some true :=
  ⟨padded 5,padded_width 5,padded_sat 5,padded_workflow_pending (by decide),solveClean_accepts 5⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction
