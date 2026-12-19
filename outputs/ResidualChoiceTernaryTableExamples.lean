import ResidualChoiceTernaryTableRun
import ResidualPhaseChoiceHellyLocalExamples

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.TernaryExamples

open Cslib.Logic.PL ProjectionWidth
open DepthExamples (guards triple)

def k4Edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def k4Table : CNF Nat := k4Edges.flatMap (fun p => Cycle.edges p.1 p.2 true)

def k4Rows : CNF Nat := guards 4

def k4Seed : ChoicePair.State := ChoicePair.start k4Table k4Rows

def k4Pivot : ChoicePair.Domain := (triple 0,0)

def k4Boundary : ChoicePair.Ternary.Boundary := ((triple 1,1),(triple 2,2),(triple 3,3))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem k4_prior_stages_stall :
    ChoicePair.pick k4Seed = none ∧ ChoiceHelly.Local.pick k4Seed = none ∧
      ChoicePair.emptyDomain k4Seed = false ∧ ChoicePair.decideResidual k4Seed = none := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem k4_has_ternary_pivot :
    ChoicePair.Ternary.pick k4Seed = some k4Pivot ∧
      ChoicePair.Ternary.near k4Seed k4Pivot = [k4Boundary.1,k4Boundary.2.1,k4Boundary.2.2] := by
  decide +kernel

private theorem fixed {f : ChoicePair.State → ChoicePair.State} {s : ChoicePair.State}
    (same : f s = s) (n : Nat) : f^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,same]

private theorem k4_pair_fixed : ChoicePair.sweep k4Seed = k4Seed := by
  apply fixed
  simp [ChoicePair.advance,k4_prior_stages_stall.1,k4_prior_stages_stall.2.2.1]

private theorem k4_helly_fixed : ChoiceHelly.Local.sweep k4Seed = k4Seed := by
  apply fixed
  simp [ChoiceHelly.Local.advance,k4_prior_stages_stall.2.1,k4_prior_stages_stall.2.2.1]

private theorem k4_binary_live : BinaryAffine.blocked k4Table [] = false := by decide +kernel

theorem k4_old_run_unknown : ChoiceHelly.Local.run k4Table k4Rows = none := by
  simp [ChoiceHelly.Local.run,k4_binary_live,show ChoicePair.start k4Table k4Rows = k4Seed from rfl,
    k4_pair_fixed,ChoiceHelly.Local.finish,k4_prior_stages_stall.2.2.2,k4_helly_fixed]

theorem k4_ternary_completes : ∃ b,ChoicePair.Ternary.run k4Table k4Rows = some b := by
  have present := List.mem_of_find?_eq_some k4_has_ternary_pivot.1
  have four : k4Seed.1.length ≤ 4 := by decide +kernel
  obtain ⟨b,out⟩ := ChoicePair.Ternary.decideTable_total_four (s := k4Seed) (p := k4Boundary)
    (ChoicePair.start_unique k4Table k4Rows) present four
  refine ⟨b,?_⟩
  simp [ChoicePair.Ternary.run,k4_binary_live,show ChoicePair.start k4Table k4Rows = k4Seed from rfl,
    k4_pair_fixed,ChoicePair.Ternary.follow,k4_prior_stages_stall.2.2.2,k4_helly_fixed,
    ChoicePair.Ternary.finish,ChoicePair.Ternary.resume,k4_has_ternary_pivot.1,
    ChoicePair.Ternary.tryTable,k4_has_ternary_pivot.2,out]

def allDifferent : ChoicePair.Ternary.Entry := ((1,(3,true)),(2,(7,true)),(3,(11,true)))

private def sameFirst : ChoicePair.Ternary.Entry := (allDifferent.1,allDifferent.2.1,(3,(9,true)))
private def sameSecond : ChoicePair.Ternary.Entry := (allDifferent.1,(2,(6,true)),allDifferent.2.2)
private def sameThird : ChoicePair.Ternary.Entry := ((1,(4,true)),allDifferent.2.1,allDifferent.2.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem k4_table_size : (ChoicePair.Ternary.table k4Seed k4Pivot k4Boundary).length = 21 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem k4_table_samples :
    let t := ChoicePair.Ternary.table k4Seed k4Pivot k4Boundary
    allDifferent ∈ ChoicePair.Ternary.entries k4Boundary ∧ allDifferent ∉ t ∧
      sameFirst ∈ t ∧ sameSecond ∈ t ∧ sameThird ∈ t := by
  let t := ChoicePair.Ternary.table k4Seed k4Pivot k4Boundary
  have possible : (ChoicePair.Ternary.entries k4Boundary).contains allDifferent = true := by decide +kernel
  have excluded : t.contains allDifferent = false := by decide +kernel
  have first : t.contains sameFirst = true := by decide +kernel
  have second : t.contains sameSecond = true := by decide +kernel
  have third : t.contains sameThird = true := by decide +kernel
  exact ⟨List.contains_iff_mem.mp possible,
    fun hit => Bool.false_ne_true (excluded.symm.trans (List.contains_iff_mem.mpr hit)),
    List.contains_iff_mem.mp first,List.contains_iff_mem.mp second,List.contains_iff_mem.mp third⟩

theorem k4_factor_needs_three (α β γ : ChoicePair.Choice → ChoicePair.Choice → Prop) :
    ¬ ∀ x ∈ ChoicePair.Ternary.entries k4Boundary,
      x ∈ ChoicePair.Ternary.table k4Seed k4Pivot k4Boundary ↔
        α x.1 x.2.1 ∧ β x.1 x.2.2 ∧ γ x.2.1 x.2.2 := by
  intro eq
  obtain ⟨possible,excluded,first,second,third⟩ := k4_table_samples
  have ab := ((eq _ (List.mem_filter.mp first).1).mp first).1
  have ac := ((eq _ (List.mem_filter.mp second).1).mp second).2.1
  have bc := ((eq _ (List.mem_filter.mp third).1).mp third).2.2
  exact excluded ((eq _ possible).mpr ⟨ab,ac,bc⟩)

private theorem k4_negative {r : Clause Nat} (seen : r ∈ k4Table) :
    ∃ u v : Nat,r = [(u,false),(v,false)] := by
  obtain ⟨_,_,edge⟩ := List.mem_flatMap.mp seen
  obtain ⟨_,_,chosen⟩ := List.mem_flatMap.mp edge
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp chosen
  exact ⟨_,_,rfl⟩

private theorem raw_agrees {left : CNF Nat}
    (negative : ∀ r ∈ left,∃ u v : Nat,r = [(u,false),(v,false)]) :
    rawTernary (left ++ k4Rows) = ChoicePair.Ternary.run left k4Rows := by
  have thin : Context.Binary left := by
    intro r hr
    obtain ⟨_,_,rfl⟩ := negative _ hr
    exact le_rfl
  have wide : ∀ r ∈ k4Rows, 2 < r.length := by
    intro r hr
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    simp [triple]
  let q : Guarded.Query := (left,k4Rows,([],[],[],[]))
  have packed : rawQuery (left ++ k4Rows) = q := rawQuery_of_parts thin wide
  unfold rawTernary
  rw [packed]
  apply ChoicePair.Ternary.run_congr (alphabet := k4Rows.flatten)
    (fun r hr _ hl => List.mem_flatten.mpr ⟨r,hr,hl⟩)
  intro pins _ inside
  apply ChoiceLeaf.negative_pairs_blocked negative
  · intro l hl
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (inside hl)
    obtain ⟨v,sign⟩ := l
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),sign,used⟩))
  · intro l hl
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (inside hl)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    simp [triple] at used
    rcases used with rfl | rfl | rfl <;> rfl

private theorem color_witness {a : Nat → Bool} {i : Nat} (hit : (triple i).eval a = true) :
    ∃ c < 3,a (Cycle.code i c) = true := by
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp hit
  simp [triple] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨0,by decide,yes⟩
  · exact ⟨1,by decide,yes⟩
  · exact ⟨2,by decide,yes⟩

theorem k4_unsatisfiable : ¬ (k4Table ++ k4Rows : CNF Nat).Satisfiable := by
  rintro ⟨a,model⟩
  have all (i : Nat) (lt : i < 4) : ∃ c < 3,a (Cycle.code i c) = true :=
    color_witness ((CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_range.mpr lt))))
  have apart {i j x y : Nat} (adjacent : (i,j) ∈ k4Edges) (small : x < 3)
      (left : a (Cycle.code i x) = true) (right : a (Cycle.code j y) = true) : x ≠ y := by
    intro eq
    subst y
    have c : x ∈ Cycle.colors := by simp [Cycle.colors]; omega
    have inside : Cycle.deny (Cycle.code i x) (Cycle.code j x) ∈ Cycle.edges i j true :=
      List.mem_flatMap.mpr ⟨x,c,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨c,by simp⟩,rfl⟩⟩
    have used : Cycle.deny (Cycle.code i x) (Cycle.code j x) ∈ k4Table := List.mem_flatMap.mpr ⟨(i,j),adjacent,inside⟩
    exact (Cycle.deny_exact ..).mp ((CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_left _ used)) ⟨left,right⟩
  obtain ⟨a0,h0,z0⟩ := all 0 (by decide)
  obtain ⟨a1,h1,z1⟩ := all 1 (by decide)
  obtain ⟨a2,h2,z2⟩ := all 2 (by decide)
  obtain ⟨a3,h3,z3⟩ := all 3 (by decide)
  have h01 := apart (by decide : (0,1) ∈ k4Edges) h0 z0 z1
  have h02 := apart (by decide : (0,2) ∈ k4Edges) h0 z0 z2
  have h03 := apart (by decide : (0,3) ∈ k4Edges) h0 z0 z3
  have h12 := apart (by decide : (1,2) ∈ k4Edges) h1 z1 z2
  have h13 := apart (by decide : (1,3) ∈ k4Edges) h1 z1 z3
  have h23 := apart (by decide : (2,3) ∈ k4Edges) h2 z2 z3
  omega

theorem raw_k4_refuted : rawTernary (k4Table ++ k4Rows) = some true := by
  obtain ⟨b,did⟩ := k4_ternary_completes
  have out : rawTernary (k4Table ++ k4Rows) = some b := (raw_agrees (fun _ hr => k4_negative hr)).trans did
  have yes := (rawTernary_exact out).mpr k4_unsatisfiable
  simpa only [yes] using out

private def gateTuple : ChoicePair.Ternary.Entry := ((1,(4,true)),(2,(7,true)),(3,(10,true)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem gate_pivot_resolved_with_table :
    ChoiceHelly.Local.eligible LocalHellyExamples.gateState LocalHellyExamples.gatePivot = false ∧
    ChoicePair.Ternary.tryTable LocalHellyExamples.gateState LocalHellyExamples.gatePivot = some false := by
  refine ⟨LocalHellyExamples.gate_pivot_refused,?_⟩
  have border : ChoicePair.Ternary.near LocalHellyExamples.gateState LocalHellyExamples.gatePivot =
      [k4Boundary.1,k4Boundary.2.1,k4Boundary.2.2] := by decide +kernel
  have kept : gateTuple ∈ ChoicePair.Ternary.table LocalHellyExamples.gateState LocalHellyExamples.gatePivot
      k4Boundary := by decide +kernel
  have solved : ChoicePair.Ternary.finishEntry LocalHellyExamples.gateState LocalHellyExamples.gatePivot
      gateTuple = some false := by decide +kernel
  have recognized : (ChoicePair.Ternary.outcomes LocalHellyExamples.gateState LocalHellyExamples.gatePivot
      k4Boundary).contains (some false) = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨gateTuple,kept,solved⟩)
  simp only [ChoicePair.Ternary.tryTable,border,ChoicePair.Ternary.decideTable,recognized,ite_true]

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.TernaryExamples
