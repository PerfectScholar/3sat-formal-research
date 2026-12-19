import ResidualAffineCoverProjectedLinearFixture
import ResidualAffineCoverTwoCutsIterationInference

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.LinearWitness

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverTwoCuts (ask cell repeats repeats_exact directions fallback_correct)
open AffineCoverGuard.Restriction (rank relative_entailment)
open AffineRelativeBasis (select_length)

set_option maxRecDepth 17400
set_option maxHeartbeats 1700000

private theorem original_rank {d : Equations} (used : d ∈ root.2) : 3 ≤ rank [] d := by
  have check : (root.2.all fun d => decide (3 ≤ rank [] d)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check d used)

private theorem raw_key {d : Equations} {e : Eqn} (listed : d ∈ root.2) (used : e ∈ d) :
    e ∈ keys root ∧ AffineWidthTwo.negate e ∈ keys root := by
  have direction : e ∈ directions root := List.mem_dedup.mpr
    (List.mem_append_left _ (List.mem_flatten.mpr ⟨d,listed,used⟩))
  exact ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,direction,by simp [signs]⟩),
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,direction,by simp [signs]⟩)⟩

private theorem low_member (phase : Bool) (i : Fin 3) : deny (low phase i) ∈ root.2 :=
  member_in_root (core_in_projected phase i List.mem_cons_self)

private theorem gate_listed (phase : Bool) : gate phase ∈ keys root := by
  exact (raw_key (low_member phase 0) (by simp [deny,low,gate,AffineClauseLearning.pin])).1

private theorem side_listed (phase : Bool) (i : Fin 3) (value : Bool) : side phase i value ∈ keys root := by
  have names := raw_key (e := side phase i false) (low_member phase i)
    (by simp [deny,low,side,switch,AffineClauseLearning.pin])
  cases value
  · exact names.1
  · exact names.2

private theorem cell_live (phase : Bool) (i : Fin 3) (value : Bool) :
    XORSAT.Satisfiable (cell root (side phase i value) (gate phase)).1 := by
  let w : Assignment := fun v => if v = 0 then phase else value
  have off : switch phase i ≠ 0 := by unfold switch base; omega
  refine ⟨w,?_⟩
  change AffineSystem.Holds [gate phase,side phase i value] w
  simp [gate,side,w,off,AffineSystem.Holds,AffineEquation.Holds]

private theorem cell_fresh (phase : Bool) (i : Fin 3) (value : Bool) :
    repeats root (side phase i value) (gate phase) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro test
  obtain ⟨d,used,includes⟩ := (repeats_exact root (side phase i value) (gate phase)).mp test
  have lives : XORSAT.Satisfiable ([gate phase,side phase i value] ++ []) :=
    cell_live phase i value
  have bound := (relative_entailment (base := []) lives (fun a _ on => includes a on)).1
  have wide := original_rank used
  have limit : rank [] [gate phase,side phase i value] ≤ 2 := select_length _ _
  omega

private theorem local_bad (phase : Bool) (i : Fin 3) :
    ask (cell ([],(coreFor phase i).map deny) (side phase i false) (gate phase)) = some false := by
  cases phase <;> fin_cases i <;> decide +kernel

theorem overlap_rank_step (phase : Bool) (i : Fin 3) (sign : Bool) :
    let baseRows := [gate phase,side phase i false]
    let afterLow := (⟨[base phase i+1],true⟩ : Eqn) :: baseRows
    rank baseRows (deny (low phase i)) = 1 ∧
      rank baseRows (deny (joinRow phase i sign)) = 2 ∧
      rank afterLow (deny (joinRow phase i sign)) = 1 := by
  cases phase <;> fin_cases i <;> cases sign <;> decide +kernel

theorem overlap_learns_on_linear_input (phase : Bool) (i : Fin 3) : guide phase i ∈ learn root := by
  have bad : ask (cell root (side phase i false) (gate phase)) = some false :=
    ask_refutation_monotone
      (large := cell ([],(coreFor phase i).map deny) (side phase i false) (gate phase))
      (small := cell root (side phase i false) (gate phase)) (fun _ h => h)
      (fun d used => by
        obtain ⟨r,inside,rfl⟩ := List.mem_map.mp used
        exact member_in_root (core_in_projected phase i inside)) (local_bad phase i)
  exact learned_exact.mpr ⟨side phase i false,side_listed phase i false,gate phase,gate_listed phase,
    ⟨cell_live phase i false,cell_fresh phase i false,bad⟩,rfl⟩

private theorem guide_bank_available (phase : Bool) : guideBank phase ⊆ learn root := by
  intro d used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  exact overlap_learns_on_linear_input phase i

private theorem initially_open (phase : Bool) :
    ask (cell root (side phase 0 true) (gate phase)) ≠ some false := by
  cases phase <;> decide +kernel

private theorem aggregate_refuted (phase : Bool) :
    ask (cell ([],deny (clauseForBank phase) :: guideBank phase) (side phase 0 true) (gate phase)) =
      some false := by
  cases phase <;> decide +kernel

theorem second_round_from_subfamily {q : Query} {e f : Eqn} {guides : Denials}
    (firstKey : e ∈ keys q) (secondKey : f ∈ keys q)
    (source : guides ⊆ learn q) (live : XORSAT.Satisfiable (cell q e f).1)
    (fresh : repeats q e f = false) (unrefuted : ask (cell q e f) ≠ some false)
    (refuted : ask (cell (q.1,q.2 ++ guides) e f) = some false) :
    [f,e] ∉ (tick (seed q)).2 ∧ [f,e] ∈ (tick (tick (seed q))).2 := by
  let prev : Stage := tick (seed q)
  have newly : [f,e] ∉ prev.2 := by
    intro used
    obtain ⟨g,_,h,_,good,eq⟩ := learned_exact.mp (first_bank_exact.mp used)
    simp only [List.cons.injEq,and_true] at eq
    obtain ⟨hf,he⟩ := eq
    subst h g
    exact unrefuted good.2.2
  have subset : q.2 ++ guides ⊆ (premise prev).2 := by
    intro d seen
    change d ∈ q.2 ++ prev.2
    rcases List.mem_append.mp seen with old | learned
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (first_round_contains_learned q (source learned))
  have bad : ask (cell (premise prev) e f) = some false :=
    ask_refutation_monotone
      (large := cell (q.1,q.2 ++ guides) e f)
      (small := cell (premise prev) e f) (fun _ h => h) subset refuted
  have certificate : Certified (premise prev) e f :=
    ⟨live,first_round_does_not_cover fresh unrefuted,bad⟩
  exact ⟨newly,tick_membership.mpr ⟨pool_exact.mpr ⟨e,firstKey,f,secondKey,rfl⟩,
    Or.inr (sweep_exact.mpr ⟨e,firstKey,f,secondKey,certificate,rfl⟩)⟩⟩

theorem complementary_appears_second (phase : Bool) :
    [gate phase,side phase 0 true] ∉ (tick (seed root)).2 ∧
      [gate phase,side phase 0 true] ∈ (tick (tick (seed root))).2 := by
  let e := side phase 0 true
  let f := gate phase
  let small : Query := ([],deny (clauseForBank phase) :: guideBank phase)
  let extended : Query := (root.1,root.2 ++ guideBank phase)
  have subset : small.2 ⊆ extended.2 := by
    intro d seen
    rcases List.mem_cons.mp seen with eq | learned
    · subst d
      exact List.mem_append_left _ (aggregate_member phase)
    · exact List.mem_append_right _ learned
  have bad : ask (cell extended e f) = some false :=
    ask_refutation_monotone (large := cell small e f) (small := cell extended e f)
      (fun _ h => h) subset (aggregate_refuted phase)
  exact second_round_from_subfamily (side_listed phase 0 true) (gate_listed phase)
    (guide_bank_available phase) (cell_live phase 0 true) (cell_fresh phase 0 true) (initially_open phase) bad

def chosen : Denials :=
  [guide false 0,[gate false,side false 0 true],guide true 0,[gate true,side true 0 true]]

private theorem first_kept_second (q : Query) : (tick (seed q)).2 ⊆ (tick (tick (seed q))).2 := by
  have initial : (tick (seed q)).2.Sublist (tick (seed q)).1.2 := List.filter_sublist
  exact (tick_retains initial).subset

private theorem chosen_second : chosen ⊆ (tick (tick (seed root))).2 := by
  intro d used
  have first (p : Bool) : guide p 0 ∈ (tick (tick (seed root))).2 :=
    first_kept_second root (first_round_contains_learned root (overlap_learns_on_linear_input p 0))
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with eq | eq | eq | eq <;> subst d
  · exact first false
  · exact (complementary_appears_second false).2
  · exact first true
  · exact (complementary_appears_second true).2

private theorem chosen_refutes :
    AffineCoverGrouped.Saturation.run ([],root.2 ++ chosen) = some false := by
  decide +kernel

private theorem refuted_if_chosen (n : Nat) (records : chosen ⊆ (tick^[n] (seed root)).2) :
    AffineCoverGrouped.Saturation.run (premise (tick^[n] (seed root))) = some false := by
  let s := tick^[n] (seed root)
  have frame : s.1.1.1 = root :=
    congrArg (fun p : Frame => p.1.1) (rounds_shape (seed root) n (List.nil_sublist _)).1
  have target : premise s = ([],root.2 ++ s.2) := by
    change (s.1.1.1.1,s.1.1.1.2 ++ s.2) = _
    rw [frame]
    rfl
  have subset : root.2 ++ chosen ⊆ (premise s).2 := by
    intro d logged
    rw [target]
    rcases List.mem_append.mp logged with old | added
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (records added)
  have harmless : SoundExtension ([],root.2 ++ chosen) (premise s).2 := by
    intro a model d used
    have orig : AffineCoverClosure.Holds root a := ⟨model.1,fun b hb => model.2 b (List.mem_append_left _ hb)⟩
    have origStage : AffineCoverClosure.Holds (premise (seed root)) a := orig
    exact ((rounds_exact (seed root) n a (List.nil_sublist _)).mpr origStage).2 d used
  have answer := saturation_keeps_sound_extension subset harmless chosen_refutes
  have same : (([] : Equations),(premise s).2) = premise s := Prod.ext (congrArg Prod.fst target).symm rfl
  rwa [same] at answer

theorem second_bank_refutes : AffineCoverGrouped.Saturation.run (premise (tick (tick (seed root)))) = some false :=
  refuted_if_chosen 2 chosen_second

theorem fixed_bank_refutes : AffineCoverGrouped.Saturation.run (premise (finish root)) = some false :=
  refuted_if_chosen (seed root).1.2.length (fun _ used => saturated_contains_round root 2 (chosen_second used))

theorem projected_linear_refuted : ProjectedSource.runCNF input = some false := by
  have unsat : ¬ AffineCoverLeaf.SAT root := by
    intro yes
    have follows := (AffineCoverGrouped.Saturation.run_exact fixed_bank_refutes).mpr
      ((exists_congr (closed_exact root)).mpr yes)
    exact (by decide : false ≠ true) follows
  rw [ProjectedSource.runCNF,compilation_recovers,Iteration.run,root_fixed,runFrom]
  cases result : AffineCoverTwoCuts.fallback root with
  | none => exact fixed_bank_refutes
  | some bit =>
    cases bit with
    | false => rfl
    | true => exact (unsat ((fallback_correct root true result).mp rfl)).elim

theorem linear_fixture_unsatisfiable : ¬ input.Satisfiable :=
  fun h => (by decide : false ≠ true) ((ProjectedSource.runCNF_exact projected_linear_refuted).mpr h)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.LinearWitness

