import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverProjection

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000

abbrev Choice := List Word × List Selection
abbrev Plan := Anchors × Choice

def plan (known : List Report) (names : List Nat) (pair : Anchors) : Option Choice :=
  let board := cards known names pair
  let palette := minimum board
  if palette.length < board.length then some (palette,assign board palette) else none

def pairs (names : List Nat) : List Anchors :=
  names.flatMap fun a => names.map fun b => (a,b)

def discover (f : Rows) : Option Plan :=
  let known := reports f
  let names := pivots f
  (pairs names).findSome? fun pair => (plan known names pair).map (pair,·)

def solve (f : Rows) : Option Bool :=
  (SharedWord.solve f).orElse fun _ =>
    if narrow f then
      (discover f).bind fun p => SharedWord.solve (rewrite f p.2.2)
    else none

theorem plan_spec {known : List Report} {names : List Nat} {pair : Anchors} {c : Choice}
    (found : plan known names pair = some c) :
    c.1 = minimum (cards known names pair) ∧ c.2 = assign (cards known names pair) c.1 ∧
      c.1.length < (cards known names pair).length := by
  simp only [plan] at found
  split at found
  · next better =>
    cases found
    exact ⟨rfl,rfl,better⟩
  · cases found

theorem plan_optimal {known : List Report} {names : List Nat} {pair : Anchors} {c : Choice}
    (found : plan known names pair = some c) {other : List Word}
    (h : covers (cards known names pair) other = true) (valid : other ⊆ keys) :
    c.1.length ≤ other.length := by
  rw [(plan_spec found).1]
  exact minimum_optimal (cards_covered ..) h valid

theorem plan_valid {f : Rows} {pair : Anchors} {c : Choice}
    (found : plan (reports f) (pivots f) pair = some c) :
    (c.2.map Prod.fst).Nodup ∧ Valid f pair c.2 ∧
      (∀ s ∈ c.2,s.2.1 ∈ c.1) ∧ c.1.length < c.2.length := by
  obtain ⟨chosen,hits,shorter⟩ := plan_spec found
  have cover : covers (cards (reports f) (pivots f) pair) c.1 = true := by
    rw [chosen]
    exact (minimum_sound (cards_covered ..)).2
  have names : c.2.map Prod.fst = (cards (reports f) (pivots f) pair).map Prod.fst := by
    rw [hits,assign_names cover]
  have nd : (c.2.map Prod.fst).Nodup := names ▸ cards_names_nodup (List.nodup_dedup _)
  have inspect (s : Selection) (hs : s ∈ c.2) :
      (s.1 ∈ f.vars ∧ (pair.1 ≠ s.1 ∧ pair.2 ≠ s.1) ∧
          Safe f ((s.1,pair),orient s.2.1 s.2.2)) ∧ s.2.1 ∈ c.1 := by
    rw [hits] at hs
    obtain ⟨r,hr,sn,option,key⟩ := assign_member hs
    obtain ⟨live,h,_⟩ := cards_member hr
    have atTarget : s.2 ∈ options (reports f) pair s.1 := by simpa only [sn,← h] using option
    obtain ⟨okay,_,safe⟩ := options_sound atTarget
    have stable : (pair.1 ≠ s.1 ∧ pair.2 ≠ s.1) ∧ pair.1 ≠ pair.2 := by
      simpa only [admissible,Bool.and_eq_true_iff,bne_iff_ne] using okay
    exact ⟨⟨List.mem_dedup.mp (sn ▸ live),stable.1,fits_safe safe⟩,key⟩
  have count := congrArg List.length names
  simp only [List.length_map] at count
  exact ⟨nd,(fun s hs => (inspect s hs).1),(fun s hs => (inspect s hs).2),by rwa [count]⟩

theorem plan_reduces {f : Rows} {pair : Anchors} {c : Choice}
    (found : plan (reports f) (pivots f) pair = some c) :
    (rewrite f c.2).vars.toFinset.card + c.2.length ≤ f.vars.toFinset.card + c.1.length := by
  obtain ⟨nd,valid,key,_⟩ := plan_valid found
  let live := f.vars.toFinset
  let retired := (c.2.map Prod.fst).toFinset
  let roots := (representatives c.2 c.1).toFinset
  have retire : retired ⊆ live := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (valid s hs).1
  have included : (rewrite f c.2).vars.toFinset ⊆ (live \ retired) ∪ roots := by
    intro v hv
    obtain ⟨old,out|rep⟩ := rewrite_support (fun s hs => ⟨(valid s hs).1,key s hs⟩)
      (List.mem_toFinset.mp hv)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr old,fun h => out (List.mem_toFinset.mp h)⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr rep)
  have kept := (Finset.card_le_card included).trans (Finset.card_union_le _ _)
  have count := Finset.card_sdiff_add_card_eq_card retire
  have left : retired.card = c.2.length := by simp only [retired,List.toFinset_card_of_nodup nd,List.length_map]
  have right : roots.card ≤ c.1.length := (List.toFinset_card_le _).trans (representatives_bound ..)
  change (rewrite f c.2).vars.toFinset.card + c.2.length ≤ live.card + c.1.length
  omega

theorem discover_plan {f : Rows} {p : Plan} (hit : discover f = some p) :
    plan (reports f) (pivots f) p.1 = some p.2 := by
  obtain ⟨_,pair,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  cases h : plan (reports f) (pivots f) pair with
  | none => simp only [h,Option.map_none,reduceCtorEq] at found
  | some c =>
    have same : (pair,c) = p := by simpa only [h,Option.map_some,Option.some.injEq] using found
    exact same ▸ h

theorem discover_reduces {f : Rows} {p : Plan} (hit : discover f = some p) :
    (rewrite f p.2.2).vars.toFinset.card < f.vars.toFinset.card := by
  have saved := plan_reduces (discover_plan hit)
  have positive := (plan_valid (discover_plan hit)).2.2.2
  omega

theorem discover_projects {f : Rows} {p : Plan} (hit : discover f = some p) (a : Nat → Bool) :
    (∃ b,(rewrite f p.2.2).eval b = true ∧ ∀ v,v ∉ p.2.2.map Prod.fst → b v = a v) ↔
      ∃ b,f.eval b = true ∧ ∀ v,v ∉ p.2.2.map Prod.fst → b v = a v :=
  let good := plan_valid (discover_plan hit)
  rewrite_projects good.1 good.2.1 a

theorem discover_exact {f : Rows} {p : Plan} (width : ∀ r ∈ f,r.length ≤ 3) (hit : discover f = some p) :
    rewrite f p.2.2 ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ rewrite f p.2.2,r.length ≤ 3) ∧ (rewrite f p.2.2).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right (rewrite_width width _),and_iff_right width]
  exact ⟨fun ⟨a,on⟩ => by
    obtain ⟨b,yes,_⟩ := (discover_projects hit a).mp ⟨a,on,fun _ _ => rfl⟩
    exact ⟨b,yes⟩,fun ⟨a,on⟩ => by
    obtain ⟨b,yes,_⟩ := (discover_projects hit a).mpr ⟨a,on,fun _ _ => rfl⟩
    exact ⟨b,yes⟩⟩

theorem keeps_verdict {f : Rows} {b : Bool} (hit : SharedWord.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : SharedWord.solve f with
  | some value =>
    have same : value = b := by simpa [solve,old] using hit
    exact same ▸ SharedWord.solve_exact old
  | none =>
    by_cases width : narrow f = true
    · cases moved : discover f with
      | none => simp [solve,old,width,moved] at hit
      | some p =>
        have answer : SharedWord.solve (rewrite f p.2.2) = some b := by
          simpa [solve,old,width,moved] using hit
        exact (SharedWord.solve_exact answer).trans (discover_exact ((narrow_exact _).mp width) moved)
    · simp [solve,old,width] at hit

#print axioms plan_optimal
#print axioms plan_reduces
#print axioms discover_reduces
#print axioms discover_projects
#print axioms keeps_verdict
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover
