import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathUnorderedNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (outside_data forbid)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

theorem reordered_refl (f : CNF Nat) : Reordered f f := by
  refine ⟨f,List.Perm.refl _,?_⟩
  induction f with
  | nil => exact List.Forall₂.nil
  | cons c rest ih => exact List.Forall₂.cons (List.Perm.refl c) ih

def mirror (f : CNF Nat) : CNF Nat := f.reverse.map List.reverse

theorem mirror_reordered (f : CNF Nat) : Reordered (mirror f) f := by
  refine ⟨f.map List.reverse,(List.reverse_perm f).map List.reverse,?_⟩
  induction f with
  | nil => exact List.Forall₂.nil
  | cons c rest ih => exact List.Forall₂.cons (List.reverse_perm c) ih

theorem mirrored_verdicts :
    attempt (mirror (rawBank (cascade true).2)) = some true ∧
    attempt (mirror (rawBank (cascade false).2)) = some false :=
  ⟨reordered_retains (mirror_reordered _) cascade_verdicts.1,
    reordered_retains (mirror_reordered _) cascade_verdicts.2⟩

theorem tautological_extension_unrecognized (f : CNF Nat) :
    candidates (addTautology f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro bs listed
  have held := (Bool.and_eq_true_iff.mp (candidate_certified listed)).1
  have row : [(0,true),(0,false)] ∈ addTautology f := by simp [addTautology]
  obtain ⟨c,inside,sameRow⟩ := List.any_eq_true.mp (List.all_eq_true.mp held _ row)
  have containsAll := ((matchesRow_exact _ _).mp sameRow).1
  have positive : ((0,true) : Literal Nat) ∈ c := containsAll (by simp)
  have negative : ((0,false) : Literal Nat) ∈ c := containsAll (by simp)
  rcases List.mem_append.mp inside with first | second
  · obtain ⟨e,_,hue,rfl⟩ := outside_data first
    simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow] at positive
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp second
    obtain ⟨c,_,eq⟩ := List.mem_map.mp negative
    exact Bool.noConfusion (congrArg Prod.snd eq)

def Language : Set (CNF Nat) := {f | (candidates f).isEmpty = false ∧ f.Satisfiable}

def representative (f : CNF Nat) : CNF Nat := ((candidates f).map rawBank).getD 0 [[]]

theorem representative_poly : ComputableInPolyTime representative encCNF encCNF :=
  listGetDWithInput ((map rawBank_poly).comp candidates_poly) (const 0) [[]]

theorem representative_exact (f : CNF Nat) : representative f ∈ ThreeSAT ↔ f ∈ Language := by
  change ((∀ c ∈ representative f,c.length ≤ 3) ∧ (representative f).Satisfiable) ↔
    (candidates f).isEmpty = false ∧ f.Satisfiable
  cases eq : candidates f with
  | nil =>
    constructor
    · rintro ⟨_,a,sat⟩
      simp [representative,eq,CNF.eval_cons,Clause.eval_nil] at sat
    · simp
  | cons b tail =>
    have accepted : b ∈ candidates f := by simp [eq]
    have preserve := matches_sat (candidate_certified accepted)
    change ((∀ c ∈ representative f,c.length ≤ 3) ∧ (representative f).Satisfiable) ↔
      (b :: tail).isEmpty = false ∧ f.Satisfiable
    have target : representative f = rawBank b := by simp [representative,eq]
    rw [target]
    exact ⟨fun yes => ⟨rfl,preserve.mpr yes.2⟩,fun yes => ⟨raw_ternary b,preserve.mp yes.2⟩⟩

theorem encode_candidate (f : CNF Nat) : (candidates (Recovery.encode f)).isEmpty = false := by
  obtain ⟨b,eq⟩ := (recognizes_exact _).mp (encode_recognized f)
  have present : b ∈ candidates (Recovery.encode f) := by
    rw [← eq]
    exact reordered_candidate (reordered_refl _)
  cases h : candidates (Recovery.encode f)
  · simp [h] at present
  · rfl

theorem language_hard : NPHard encCNF Language := by
  have red : PolyTimeReducible encCNF encCNF ThreeSAT Language :=
    ⟨Recovery.encode,encode_poly,fun f => ⟨fun sat => ⟨encode_candidate f,(encode_exact f).mpr sat⟩,
      fun sat => (encode_exact f).mp sat.2⟩⟩
  exact ThreeSAT_npComplete.2.trans red

theorem language_complete : NPComplete encCNF Language := by
  have red : PolyTimeReducible encCNF encCNF Language ThreeSAT :=
    ⟨representative,representative_poly,fun f => (representative_exact f).symm⟩
  exact ⟨red.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem P_eq_NP_of_candidate_solver (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve encCNF encBool) (correct : ∀ f,(candidates f).isEmpty = false →
      (solve f = true ↔ f.Satisfiable)) {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ Recovery.encode,time.comp encode_poly,fun f =>
    ((correct (Recovery.encode f) (encode_candidate f)).trans (encode_exact f)).symm⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered
