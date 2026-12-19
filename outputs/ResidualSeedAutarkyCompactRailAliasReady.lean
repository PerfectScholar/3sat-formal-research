import ResidualSeedAutarkyCompactRailAliasScan

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (partition partition_eval)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open TwoTerminal (localRows mem_local)
open AutarkyWidth (rail model_autarky)
open Paired.CoverSearch (plan)
open Paired.RegionalProjection (package package_complete Off)
open Paired.RegionalProjection.Release (Permitted)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
/-- The contracted regions can each be summarized against an empty exterior boundary. -/
def ready (p : Prepared) : Bool :=
  let pr := partition (reduced p.1 p.2)
  (sourceRegions pr.2).all fun b =>
    (boundary pr.1.distinctVars b).isEmpty && (plan 1 (localRows pr.2 b)).isSome

attribute [local irreducible] partition frame reduced moves

theorem all_permitted (p : Prepared) (zero : p.1.eval (fun _ => false) = true)
    (good : admits p = true) (ok : ready p = true) (a : Nat → Bool) :
    Permitted (partition (reduced p.1 p.2)) a := by
  let g := reduced p.1 p.2
  let pr := partition g
  have width : ∀ r ∈ p.1,r.length ≤ 3 := by
    simpa only [Paired.CoverSearch.widthThree,List.all_eq_true,decide_eq_true_eq] using
      (Bool.and_eq_true_iff.mp good).2
  have bodyZero := ((partition_eval (reduced_width width p.2) (fun _ => false)).mp
    ((reduced_eval p.1 p.2 (fun _ => false)).trans zero)).2
  apply Or.inl
  intro b seen
  have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok b seen)
  have ports : boundary pr.1.distinctVars b = [] := List.isEmpty_iff.mp checked.1
  have localZero : (localRows pr.2 b).eval (fun _ => false) = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp bodyZero r (mem_local.mp hr).1
  cases cut : plan 1 (localRows pr.2 b) with
  | none =>
    have someCut : (plan 1 (localRows pr.2 b)).isSome = true := checked.2
    rw [cut] at someCut
    contradiction
  | some bs =>
    have hasPackage : (package (localRows pr.2 b) (boundary pr.1.distinctVars b)).isSome = true := by
      rw [ports]
      apply (package_complete cut).mpr
      refine ⟨[],by simp,fun t => ⟨fun _ => ⟨fun _ => false,localZero,?_⟩,fun _ => rfl⟩⟩
      intro v hv
      exact False.elim (List.not_mem_nil hv)
    cases got : package (localRows pr.2 b) (boundary pr.1.distinctVars b) with
    | none => rw [got] at hasPackage; contradiction
    | some r =>
      rw [(Paired.RegionalProjection.Partial.locked_exact_if_summarized got).1]
      simp [Off]

/-- With empty summarizable boundaries every unrestricted single activation query is decided exactly. -/
theorem found_iff_unrestricted_of_ready {f : CNF Nat} {v : Nat}
    (good : admits (prepare f) = true) (ok : ready (prepare f) = true) :
    v ∈ found f ↔ v ∈ f.vars ∧
      ∃ (s : Bool) (a : Nat → Bool),(frame f).eval a = true ∧ a (rail (v,s)) = true := by
  rw [found_iff]
  constructor
  · rintro ⟨_,seen,s,a,model,on⟩
    exact ⟨seen,s,(reduced_live_iff (frame f) f.distinctVars (rail (v,s))).mp ⟨a,model.1,on⟩⟩
  · rintro ⟨seen,s,a,model,on⟩
    obtain ⟨d,contracted,active⟩ := (reduced_live_iff (frame f) f.distinctVars (rail (v,s))).mpr
      ⟨a,model,on⟩
    exact ⟨good,seen,s,d,⟨contracted,all_permitted (prepare f) (Components.frame_zero f) good ok d⟩,active⟩

theorem found_complete_of_ready {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    (good : admits (prepare f) = true) (ok : ready (prepare f) = true) : f.vars ⊆ found f := by
  obtain ⟨c,solved,marks⟩ := encode_autarky (model_autarky f a model)
  intro v hv
  have active := (marks (v,a v)).mpr ⟨List.mem_toFinset.mpr hv,rfl⟩
  exact (found_iff_unrestricted_of_ready good ok).mpr ⟨hv,a v,c,(frame_model f c).trans solved,active⟩

theorem clears_before_fallback {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    (good : admits (prepare f) = true) (ok : ready (prepare f) = true) :
    quotientStep f = [] ∧ step f = [] := by
  have all := found_complete_of_ready model good ok
  have cleared : quotientStep f = [] := by
    unfold quotientStep UniformAutarky.erase
    apply List.filter_eq_nil_iff.mpr
    intro r hr keep
    have original := (SeedAutarky.step_sublist f).subset hr
    obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp model r original)
    have selected : l.1 ∈ (found f).toFinset :=
      List.mem_toFinset.mpr (all (CNF.mem_vars.mpr ⟨r,original,l.2,hl⟩))
    exact (UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨hr,keep⟩)).2 l hl selected
  exact ⟨cleared,by rw [step,cleared]; rfl⟩

#print axioms found_iff_unrestricted_of_ready
#print axioms found_complete_of_ready
#print axioms clears_before_fallback

end CanonicalResidual.SeedAutarky.Compact.RailAlias
