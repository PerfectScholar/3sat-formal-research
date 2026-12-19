import ResidualSeedAutarkyCompactRegionalReleaseScan
import ResidualSeedAutarkyCompactRegionalLocksControls

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release.Controls

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows)
open AutarkyWidth (rail)
open Partial.Controls (naeAt uneven central partsOfFixture central_check tested_inside insideTest
  representable_checked mixed_profile central_live_unrestricted)

set_option maxRecDepth 42000
set_option maxHeartbeats 22500000

private theorem eligible_from_check {p : Parts} {b : Names}
    (insideTested : insideTest p b = true) {bs : List (CNF Nat)}
    (cut : CoverSearch.plan 1 (localRows p.2 b) = some bs)
    (failed : BinaryCoreSummary.exactCheck (localRows p.2 b) (boundary p.1.distinctVars b) = false) :
    fromSlices bs (boundary p.1.distinctVars b) = none := by
  have inside : boundary p.1.distinctVars b ⊆ (localRows p.2 b).vars :=
    fun v hv => CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp insideTested v hv))
  have notSummarized := (representable_checked inside cut).trans failed
  cases summary : fromSlices bs (boundary p.1.distinctVars b) with
  | none => rfl
  | some r => simp [summary] at notSummarized

private theorem mixed_eligible : Eligible partsOfFixture central := by
  obtain ⟨located,cutLen,failed⟩ := central_check
  obtain ⟨bs,cut,_⟩ := Option.map_eq_some_iff.mp cutLen
  exact ⟨located,bs,cut,eligible_from_check (List.all_eq_true.mp tested_inside central located) cut failed⟩

private theorem mixed_other_locks (a : Nat → Bool) : KeepsOthers partsOfFixture central a := by
  intro b seen distinct
  have report : (b,Partial.locksFor partsOfFixture b) ∈
      (sourceRegions partsOfFixture.2).map (fun b => (b,Partial.locksFor partsOfFixture b)) :=
    List.mem_map_of_mem seen
  rw [mixed_profile] at report
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at report
  rcases report with left | right | center
  · simp [Off,left.2]
  · simp [Off,right.2]
  · exact (distinct center.1).elim

private def sample (v : Nat) : Bool := ([0,3,6] : List Nat).contains v

private theorem sample_model : uneven.eval sample = true := by decide +kernel

private theorem mixed_found_all : uneven.vars ⊆ found uneven := by
  have rawWidth : uneven.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have width : CoverSearch.widthThree (frame uneven) = true := List.all_eq_true.mpr fun r hr =>
    decide_eq_true (Paired.frame_width (fun s hs => of_decide_eq_true (List.all_eq_true.mp rawWidth s hs)) r hr)
  obtain ⟨c,model,marks⟩ := encode_autarky (AutarkyWidth.model_autarky uneven sample sample_model)
  intro v hv
  have occurs := List.mem_toFinset.mpr hv
  exact found_iff.mpr ⟨width,hv,sample v,c,
    ⟨(frame_model uneven c).trans model,Or.inr ⟨central,mixed_eligible,mixed_other_locks c⟩⟩,
    (marks (v,sample v)).mpr ⟨occurs,rfl⟩⟩

theorem mixed_center_recovered : 0 ∉ Partial.found uneven ∧ 0 ∈ found uneven := by
  exact ⟨central_live_unrestricted.2,mixed_found_all (by decide +kernel)⟩

theorem mixed_cleared : step uneven = [] := by
  unfold step UniformAutarky.erase
  apply List.filter_eq_nil_iff.mpr
  intro r hr keep
  have source := (SeedAutarky.step_sublist uneven).subset hr
  obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp
    ((CNF.eval_eq_true_iff ..).mp sample_model r source)
  have active := mixed_found_all (CNF.mem_vars.mpr ⟨r,source,l.2,hl⟩)
  have selected : l.1 ∈ (combined uneven).toFinset := List.mem_toFinset.mpr (List.mem_append_right _ active)
  exact (UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨hr,keep⟩)).2 l hl selected

def tied : CNF Nat := naeAt 0 ++ naeAt 3 ++
    [[(0,false),(3,true)],[(0,true),(3,false)],
     [(1,false),(4,true)],[(1,true),(4,false)],
     [(2,false),(5,true)],[(2,true),(5,false)]]

private def tiedParts : Parts := partition (frame tied)
private def tiedLeft : Names := [3,4,6,5,2,7]
private def tiedRight : Names := [9,10,12,11,8,13]

/-- The finite check verifies a local failure before calculating the rail locks. -/
private def failureCheck (p : Parts) (b : Names) : Bool :=
  let body := localRows p.2 b
  let ports := boundary p.1.distinctVars b
  (CoverSearch.plan 1 body).isSome && insideTest p b &&
    !BinaryCoreSummary.exactCheck body ports && (ports == b)

private theorem full_lock_of_check {p : Parts} {b : Names} (seen : b ∈ sourceRegions p.2)
    (cert : failureCheck p b = true) : Eligible p b ∧ Partial.locksFor p b = b := by
  simp only [failureCheck,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at cert
  obtain ⟨⟨⟨has,inside⟩,failed⟩,allPorts⟩ := cert
  cases cut : CoverSearch.plan 1 (localRows p.2 b) with
  | none => simp [cut] at has
  | some bs =>
    have bad := eligible_from_check inside cut failed
    refine ⟨⟨seen,bs,cut,bad⟩,?_⟩
    simpa only [Partial.locksFor,cut,Partial.locksOf,bad,Option.isSome_none,Bool.false_eq_true,ite_false] using allPorts

private theorem tied_left : Eligible tiedParts tiedLeft ∧ Partial.locksFor tiedParts tiedLeft = tiedLeft :=
  full_lock_of_check (by decide +kernel) (by decide +kernel)

private theorem tied_right : Eligible tiedParts tiedRight ∧ Partial.locksFor tiedParts tiedRight = tiedRight :=
  full_lock_of_check (by decide +kernel) (by decide +kernel)

private theorem relay {f : CNF Nat} {c : Nat → Bool} {i j : Nat} {s : Bool}
    (model : (compile f).eval c = true) (row : [(i,!s),(j,s)] ∈ f)
    (on : c (rail (i,s)) = true) : c (rail (j,s)) = true := by
  have mark : Std.Sat.Literal.negate ((i,!s) : Literal Nat) = (i,s) := by cases s <;> rfl
  obtain ⟨w,hw,distinct,active⟩ :=
    ((compile_eval f c).mp model).2 _ row (i,!s) List.mem_cons_self (by rwa [mark])
  rcases List.mem_cons.mp hw with eq | tail
  · exact (distinct eq).elim
  · obtain rfl := List.mem_singleton.mp tail
    exact active

theorem tied_no_single_release : 0 ∉ found tied := by
  intro hit
  obtain ⟨_,_,sign,c,⟨frameSat,perm⟩,on⟩ := found_iff.mp hit
  have compiled : (compile tied).eval c = true := (frame_model tied c).symm.trans frameSat
  have onRight : c (rail (3,sign)) = true := relay compiled (by cases sign <;> decide +kernel) on
  have atLeft : rail (0,sign) ∈ Partial.locksFor tiedParts tiedLeft := by rw [tied_left.2]; cases sign <;> decide
  have atRight : rail (3,sign) ∈ Partial.locksFor tiedParts tiedRight := by rw [tied_right.2]; cases sign <;> decide
  rcases perm with all | ⟨b,_,other⟩
  · exact Bool.false_ne_true ((all tiedLeft tied_left.1.1 _ atLeft).symm.trans on)
  · by_cases eq : b = tiedLeft
    · have different : tiedRight ≠ b := by rw [eq]; decide
      exact Bool.false_ne_true ((other tiedRight tied_right.1.1 different _ atRight).symm.trans onRight)
    · exact Bool.false_ne_true ((other tiedLeft tied_left.1.1 (Ne.symm eq) _ atLeft).symm.trans on)

theorem tied_both_needed :
    Eligible tiedParts tiedLeft ∧ Eligible tiedParts tiedRight ∧
      (∃ a : Nat → Bool,(frame tied).eval a = true ∧ a (rail (0,true)) = true) ∧ 0 ∉ found tied := by
  let a (v : Nat) := ([0,3] : Names).contains v
  have model : tied.eval a = true := by decide +kernel
  have named : (0 : Nat) ∈ tied.vars.toFinset := by decide +kernel
  obtain ⟨c,compiled,marks⟩ := encode_autarky (AutarkyWidth.model_autarky tied a model)
  exact ⟨tied_left.1,tied_right.1,⟨c,(frame_model tied c).trans compiled,
    (marks (0,true)).mpr ⟨named,by decide⟩⟩,tied_no_single_release⟩

#print axioms mixed_center_recovered
#print axioms mixed_cleared
#print axioms tied_no_single_release
#print axioms tied_both_needed

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release.Controls
