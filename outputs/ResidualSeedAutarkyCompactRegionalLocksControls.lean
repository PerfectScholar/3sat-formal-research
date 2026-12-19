import ResidualSeedAutarkyCompactRegionalLocks
import ResidualConditionalHornGroupedAffineQuotientRecursionRegionalProjection

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)
open TwoTerminal (localRows)
open AutarkyWidth (rail)

set_option maxRecDepth 42000
set_option maxHeartbeats 26000000

theorem representable_checked {f : CNF Nat} {ports : Names} (inside : ports ⊆ f.vars)
    {bs : List (CNF Nat)} (cut : CoverSearch.plan 1 f = some bs) :
    (fromSlices bs ports).isSome = BinaryCoreSummary.exactCheck f ports := by
  have packageEq : RegionalProjection.package f ports = fromSlices bs ports := by
    simp [RegionalProjection.package,cut]
  apply Bool.eq_iff_iff.mpr
  rw [← packageEq,package_complete cut]
  constructor
  · rintro ⟨h,wide,proj⟩
    apply (BinaryCoreSummary.exact_iff_majority f ports inside).mpr
    intro a b c ha hb hc
    exact (proj _).mp (BinaryCoreSummary.widthTwo_majority h wide a b c
      ((proj a).mpr ha) ((proj b).mpr hb) ((proj c).mpr hc))
  · intro check
    exact ⟨_,BinaryCoreSummary.summary_width _ _,(BinaryCoreSummary.exactCheck_iff f ports inside).mp check⟩

/-- The controls use finite local tables as independent certificates for the executable boundary checks. -/
private def referenceLocks (p : Parts) (b : Names) : Names :=
  let f := localRows p.2 b
  let ports := boundary p.1.distinctVars b
  match CoverSearch.plan 1 f with
  | none => b
  | some _ => if BinaryCoreSummary.exactCheck f ports then [] else ports

def insideTest (p : Parts) (b : Names) : Bool :=
  (boundary p.1.distinctVars b).all (localRows p.2 b).distinctVars.contains

private theorem reference_locks {p : Parts} {b : Names} (test : insideTest p b = true) :
    locksFor p b = referenceLocks p b := by
  let f := localRows p.2 b
  let ports := boundary p.1.distinctVars b
  have inside : ports ⊆ f.vars := fun _ hv =>
    CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp test _ hv))
  change locksOf b ports (CoverSearch.plan 1 f) =
    (match CoverSearch.plan 1 f with
    | none => b
    | some _ => if BinaryCoreSummary.exactCheck f ports then [] else ports)
  cases cut : CoverSearch.plan 1 f with
  | none => rfl
  | some bs => simp only [locksOf,representable_checked inside cut]

def naeAt (i : Nat) : CNF Nat :=
  [[(i,true),(i+1,true),(i+2,true)],[(i,false),(i+1,false),(i+2,false)]]

def uneven : CNF Nat := naeAt 0 ++ naeAt 3 ++ naeAt 6 ++
  [[(0,true),(3,true)],[(1,true),(6,true)],[(2,false),(9,true)],[(2,true),(9,false)]]

def unresolved : CNF Nat := naeAt 0 ++ [[(2,false),(9,true)],[(2,true),(9,false)]]

def partsOfFixture : Parts := partition (frame uneven)
def central : Names := [3,4,6,5,2,7]
private def liveRails (v : Nat) : Bool := ([8,11,13,14,17,19] : Names).contains v

theorem tested_inside : (sourceRegions partsOfFixture.2).all (insideTest partsOfFixture) = true := by
  decide +kernel

theorem central_check :
    central ∈ sourceRegions partsOfFixture.2 ∧
      ((CoverSearch.plan 1 (localRows partsOfFixture.2 central)).map List.length) = some 3 ∧
      BinaryCoreSummary.exactCheck (localRows partsOfFixture.2 central)
        (boundary partsOfFixture.1.distinctVars central) = false := by
  decide +kernel

theorem mixed_profile :
    (sourceRegions partsOfFixture.2).map (fun b => (b,locksFor partsOfFixture b)) =
      [([15,16,18,17,14,19],[]),([9,10,12,11,8,13],[]),
       ([3,4,6,5,2,7],[3,4,6,5,2,7])] := by
  have same : (sourceRegions partsOfFixture.2).map (fun b => (b,locksFor partsOfFixture b)) =
      (sourceRegions partsOfFixture.2).map (fun b => (b,referenceLocks partsOfFixture b)) :=
    List.map_congr_left fun b hb => congrArg (b,·) (reference_locks (List.all_eq_true.mp tested_inside b hb))
  exact same.trans (by decide +kernel)

private theorem fixture_model : FrameModel uneven liveRails := by
  have compiled : (compile uneven).eval liveRails = true := by decide +kernel
  refine ⟨(frame_model uneven liveRails).trans compiled,?_⟩
  intro b hb v hv
  have listed : (b,locksFor partsOfFixture b) ∈
      (sourceRegions partsOfFixture.2).map (fun b => (b,locksFor partsOfFixture b)) := List.mem_map_of_mem hb
  have frozen : v ∈
      (((sourceRegions partsOfFixture.2).map (fun b => (b,locksFor partsOfFixture b))).map Prod.snd).flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_map_of_mem listed,hv⟩
  rw [mixed_profile] at frozen
  have checked :
      (([([15,16,18,17,14,19],[]),([9,10,12,11,8,13],[]),([3,4,6,5,2,7],[3,4,6,5,2,7])] :
        List (Names × Names)).map Prod.snd).flatten.all (fun n => !liveRails n) = true := by decide +kernel
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp checked v frozen

theorem recovered_leaves : ([3,4,5,6,7,8] : Names) ⊆ found uneven := by
  have rawWidth : uneven.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have width : CoverSearch.widthThree (frame uneven) = true := List.all_eq_true.mpr fun r hr =>
    decide_eq_true (Paired.frame_width (fun s hs => of_decide_eq_true (List.all_eq_true.mp rawWidth s hs)) r hr)
  have marks : ([3,4,5,6,7,8] : Names).all (fun v =>
      uneven.distinctVars.contains v && (liveRails (rail (v,true)) || liveRails (rail (v,false)))) = true := by
    decide +kernel
  intro v hv
  obtain ⟨seen,active⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp marks v hv)
  refine found_iff.mpr ⟨width,CNF.mem_distinctVars.mp (List.contains_iff_mem.mp seen),?_⟩
  rcases Bool.or_eq_true_iff.mp active with on | on
  · exact ⟨true,liveRails,fixture_model,on⟩
  · exact ⟨false,liveRails,fixture_model,on⟩

private theorem seed_keeps : SeedAutarky.step uneven = uneven := by decide +kernel

theorem leaves_removed : (Partial.step uneven).Sublist unresolved := by
  have eraseKnown : UniformAutarky.erase [3,4,5,6,7,8] uneven = unresolved := by decide +kernel
  rw [← eraseKnown,← seed_keeps]
  change (UniformAutarky.erase (combined uneven) (SeedAutarky.step uneven)).Sublist
    (UniformAutarky.erase [3,4,5,6,7,8] (SeedAutarky.step uneven))
  exact Paired.erase_sublist_of_subset (fun _ h => List.mem_append_right _ (recovered_leaves h)) _

theorem previous_declines : RegionalProjection.step uneven = uneven := by
  have h₁ : RegionalProjection.prepare partsOfFixture = none := by
    have ⟨center,phaseCount,failed⟩ := central_check
    obtain ⟨bs,cut,_⟩ := Option.map_eq_some_iff.mp phaseCount
    have good := List.all_eq_true.mp tested_inside central center
    have inside : boundary partsOfFixture.1.distinctVars central ⊆ (localRows partsOfFixture.2 central).vars :=
      fun v hv => CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp good v hv))
    have disagree := (representable_checked inside cut).trans failed
    have impossible : (RegionalProjection.package (localRows partsOfFixture.2 central)
        (boundary partsOfFixture.1.distinctVars central)).isSome = false := by
      simpa [RegionalProjection.package,cut] using disagree
    cases h : RegionalProjection.prepare partsOfFixture with
    | none => rfl
    | some q =>
      have someFlag : (RegionalProjection.prepare partsOfFixture).isSome = true := by simp [h]
      have letFail := (prepare_iff _).mp someFlag central center
      simp [impossible] at letFail
  have h₂ : RegionalProjection.scan uneven = none := by
    have eq : RegionalProjection.prepare (partition (frame uneven)) = none := h₁
    simp [RegionalProjection.scan,eq]
  have blocked : (parts (frame uneven)).all (fun g => !(CoverSearch.plan 2 g).isSome) = true := by
    decide +kernel
  have blank : Paired.foundWith (CoverSearch.plan 2) uneven = [] := by
    cases h : Paired.foundWith (CoverSearch.plan 2) uneven with
    | nil => rfl
    | cons v vs =>
      have member : v ∈ Paired.foundWith (CoverSearch.plan 2) uneven := h.symm ▸ List.mem_cons_self
      obtain ⟨_,g,hg,⟨bs,got⟩,_,_⟩ :=
        (Paired.found_iff_with (fun ok => CoverSearch.plan_exact ok)).mp member
      have no := List.all_eq_true.mp blocked g hg
      simp [got] at no
  simp only [RegionalProjection.step,h₂,Option.elim_none,Paired.stepWith,blank,seed_keeps]
  simp [UniformAutarky.erase,UniformAutarky.touches]

private def toy : Parts :=
  ([[(rail (0,true),false),(200,true)],[(100,false),(201,true)],[(101,false),(202,true)]],
   [mutex 0,[(rail (0,true),false),(100,true),(101,true)]])

private def toyBits (v : Nat) : Bool := v == rail (0,false)

theorem thawed_interior :
    live (buildBank (Partial.prepare toy)) (rail (0,false)) = true ∧
      ∃ b ∈ sourceRegions toy.2, rail (0,false) ∈ b ∧
        rail (0,false) ∉ locksFor toy b ∧ locksFor toy b ≠ [] := by
  have noEmpty : ∀ r ∈ toy.2,r ≠ [] := by decide +kernel
  have short : ∀ r ∈ toy.1,r.length ≤ 2 := by decide +kernel
  have zero : toy.2.eval (fun _ => false) = true := by decide +kernel
  have membership : (sourceRegions toy.2).all (insideTest toy) = true := by decide +kernel
  have equal : ∀ b ∈ sourceRegions toy.2,locksFor toy b = referenceLocks toy b :=
    fun b hb => reference_locks (List.all_eq_true.mp membership b hb)
  have check : (sourceRegions toy.2).all
      (fun b => (referenceLocks toy b).all (fun n => !toyBits n)) = true := by decide +kernel
  constructor
  · apply (live_exact_with_locks (prepare_law toy zero) noEmpty short (rail (0,false))).mpr
    refine ⟨toyBits,by decide +kernel,?_,by decide +kernel⟩
    intro b hb n hn
    rw [equal b hb] at hn
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (List.all_eq_true.mp check b hb) n hn
  · have witness : (sourceRegions toy.2).any (fun b =>
        b.contains (rail (0,false)) && !(referenceLocks toy b).contains (rail (0,false)) &&
          !(referenceLocks toy b).isEmpty) = true := by decide +kernel
    obtain ⟨b,hb,good⟩ := List.any_eq_true.mp witness
    refine ⟨b,hb,?_⟩
    rw [equal b hb]
    simpa [Bool.and_eq_true,List.contains_iff_mem,and_assoc] using good

theorem central_live_unrestricted :
    (∃ (d : Finset Nat) (a : Nat → Bool), 0 ∈ d ∧ AutarkyWidth.Autarky uneven d a) ∧
      0 ∉ found uneven := by
  constructor
  · let a (v : Nat) := ([0,3,6] : Names).contains v
    have yes : uneven.eval a = true := by decide +kernel
    have member : (0 : Nat) ∈ uneven.vars.toFinset := by decide +kernel
    exact ⟨_,a,member,AutarkyWidth.model_autarky _ _ yes⟩
  · intro foundHere
    obtain ⟨_,_,b,a,⟨_,off⟩,on⟩ := found_iff.mp foundHere
    have center := central_check.1
    have shape : (central,locksFor partsOfFixture central) ∈
        (sourceRegions partsOfFixture.2).map (fun b => (b,locksFor partsOfFixture b)) :=
      List.mem_map_of_mem center
    rw [mixed_profile] at shape
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
    have frozen : locksFor partsOfFixture central = central := by
      rcases shape with h | h | h
      · exact ((show central ≠ [15,16,18,17,14,19] by decide) h.1).elim
      · exact ((show central ≠ [9,10,12,11,8,13] by decide) h.1).elim
      · exact h.2
    have pinned : rail (0,b) ∈ locksFor partsOfFixture central := by
      rw [frozen]
      cases b <;> decide
    have no := off central center _ pinned
    exact Bool.false_ne_true (no.symm.trans on)

#print axioms mixed_profile
#print axioms recovered_leaves
#print axioms leaves_removed
#print axioms previous_declines
#print axioms thawed_interior
#print axioms central_live_unrestricted

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls
