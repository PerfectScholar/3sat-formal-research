import ResidualSignedAffineFeedbackNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.Fixture

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

def pins : CNF Nat := [[(0,true)],[(1,true)]]

def source (b : Bool) : CNF Nat :=
  pins ++ AffineCertificate.rows (0,2,3,false) ++ AffineCertificate.rows (1,2,3,b)

theorem same_support : (source false).map (List.map Prod.fst) =
    (source true).map (List.map Prod.fst) := rfl

theorem direct_only (b : Bool) : LocalRelations.board (source b) = pins := by
  cases b <;> decide +kernel

theorem combined_board (b : Bool) :
    board (source b) = (true,pins ++ CommonQuotient.rows 1 0 b) := by
  cases b <;> decide +kernel

private theorem positive_model : (source false).Satisfiable := by
  refine ⟨fun v => v != 3,?_⟩
  decide +kernel

theorem direct_board_live (b : Bool) : TwoSAT.solve (LocalRelations.board (source b)) = true := by
  rw [direct_only]
  exact (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨by decide,fun _ => true,by decide⟩

theorem negative_board_conflicts : TwoSAT.solve (board (source true)).2 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp yes
  rw [combined_board,CNF.eval_append,Bool.and_eq_true,CommonQuotient.rows_eval] at model
  have left : a 0 = true := by
    have h := (CNF.eval_eq_true_iff ..).mp model.1 [(0,true)] (by simp [pins])
    simpa [Clause.eval_cons,Literal.eval] using h
  have right : a 1 = true := by
    have h := (CNF.eval_eq_true_iff ..).mp model.1 [(1,true)] (by simp [pins])
    simpa [Clause.eval_cons,Literal.eval] using h
  simp [right,left,signedValue] at model

private theorem width (b : Bool) : ∀ c ∈ source b,c.length ≤ 3 := by
  cases b <;> decide +kernel

private theorem through_pin : ∀ c ∈ source false,2 < c.length → 0 ∈ c.map Prod.fst ∨ 1 ∈ c.map Prod.fst := by
  decide +kernel

private theorem on_rep {known : CNF Nat} (small : ∀ r ∈ known,r.length ≤ 2)
    (related : SignedQuotient.Related known 0 1) (h0 : 0 ∈ known.vars) (h1 : 1 ∈ known.vars) :
    let s : State := (known,[])
    (SignedQuotient.substitution s 0).1 = (SignedQuotient.substitution s 1).1 := by
  let s : State := (known,[])
  have key (v : Nat) (h : v ∈ known.vars) : v ∈ Projected.keys s :=
    List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr h))
  exact (SignedQuotient.class_exact (s := s) small (key _ h0) (key _ h1)).mpr related

private theorem positive_complete :
    (AutarkyEntry.attemptCNF (LocalRelations.normalFor (source false) (board (source false)).2)).isSome = true := by
  let known := (board (source false)).2
  let st : State := (known,[])
  let sub := SignedQuotient.substitution st
  let g := LocalRelations.normalFor (source false) known
  let reduced := UniformAutarky.step g true
  have apart : (sub 0).1 = (sub 1).1 := by
    apply on_rep (board_width _)
    · refine ⟨false,fun a h => ?_⟩
      have frame : (CommonQuotient.rows 1 0 false).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr (by
          intro r hr
          apply (CNF.eval_eq_true_iff ..).mp h
          rw [combined_board]
          exact List.mem_append_right _ hr)
      exact ((CommonQuotient.rows_eval ..).mp frame).symm
    · apply CNF.mem_vars.mpr
      refine ⟨[(0,true)],?_,true,by simp⟩
      change [(0,true)] ∈ (board (source false)).2
      rw [combined_board]
      exact List.mem_append_left _ (by simp [pins])
    · apply CNF.mem_vars.mpr
      refine ⟨[(1,true)],?_,true,by simp⟩
      change [(1,true)] ∈ (board (source false)).2
      rw [combined_board]
      exact List.mem_append_left _ (by simp [pins])
  have bound : ∀ c ∈ g,c.length ≤ 3 := HornPair.clean_width _ 3
    (SignedPropagationSubstitution.rewrite_width sub _ 3 (width false))
  have cover : Hits g (sub 0).1 := by
    intro c hc wide
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp (show c ∈ HornPair.clean
      (SignedPropagationSubstitution.rewrite sub (source false)) from hc)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hraw).1
    have long : 2 < r.length := wide.trans_le ((List.dedup_sublist _).length_le.trans (by simp))
    have front := through_pin r hr long
    rcases front with has | has
    · obtain ⟨l,hl,atName⟩ := List.mem_map.mp has
      apply List.mem_map.mpr
      refine ⟨SignedPropagationSubstitution.rename sub l,List.mem_dedup.mpr (List.mem_map_of_mem hl),?_⟩
      change (sub l.1).1 = (sub 0).1
      rw [atName]
    · obtain ⟨l,hl,atName⟩ := List.mem_map.mp has
      apply List.mem_map.mpr
      refine ⟨SignedPropagationSubstitution.rename sub l,List.mem_dedup.mpr (List.mem_map_of_mem hl),?_⟩
      change (sub l.1).1 = (sub 0).1
      rw [atName,apart]
  have before : reduced ⊆ g := (UniformAutarky.step_sublist g true).subset
  obtain ⟨answer,solves⟩ := Option.isSome_iff_exists.mp
    (complete_if_local_hits (fun r seen => bound r (before seen))
      (fun part inside => ⟨(sub 0).1,fun r listed wide => cover r (before (scope_rows inside listed)) wide⟩))
  change (AutarkyEntry.staged g reduced).isSome = true
  rw [AutarkyEntry.staged,solves]
  rfl

theorem actual_answers : attemptCNF (source false) = some true ∧ attemptCNF (source true) = some false := by
  constructor
  · have live := board_sound (Classical.choose_spec positive_model)
    have binary : TwoSAT.solve (board (source false)).2 = true :=
      (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨board_width _,Classical.choose positive_model,live.2⟩
    obtain ⟨b,got⟩ := Option.isSome_iff_exists.mp positive_complete
    have answer : attemptCNF (source false) = some b := by
      simpa only [attemptCNF,use,live.1,ite_true,LocalRelations.useBoard,binary] using got
    have yes := (attemptCNF_sound answer).mpr positive_model
    simpa only [yes] using answer
  · have live : (board (source true)).1 = true := by rw [combined_board]
    simp only [attemptCNF,use,live,ite_true,LocalRelations.useBoard,negative_board_conflicts,Bool.false_eq_true,ite_false]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.Fixture

