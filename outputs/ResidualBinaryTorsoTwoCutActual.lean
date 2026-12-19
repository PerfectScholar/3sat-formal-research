import ResidualBinaryTorsoTwoCutNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open Articulation.Contraction

local notation "oldDirect" => Articulation.Contraction.Sweep.direct
local notation "oldDirectExact" => Articulation.Contraction.Sweep.direct_exact
local notation "oldSweep" => Articulation.Contraction.Sweep.solve

set_option maxHeartbeats 1700000

def onFixed (f : CNF Nat) : Option Bool := (oldDirect f).orElse (fun _ => attempt f)

def solve (f : CNF Nat) : Option Bool := (oldDirect f).orElse (fun _ => onFixed (Sweep.run f))

def Coverage (f : CNF Nat) : Prop :=
  Articulation.Contraction.Sweep.Coverage f ∨ HasPair (Sweep.run f)

theorem onFixed_exact {f : CNF Nat} {b : Bool} (h : onFixed f = some b) :
    b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ => oldDirectExact) (fun _ => attempt_exact) h

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) :
    b = true ↔ f.Satisfiable :=
  Mixed.orElse_sound (fun _ => oldDirectExact)
    (fun _ hit => (onFixed_exact hit).trans (Sweep.run_sat f)) h

theorem solve_retains {f : CNF Nat} {b : Bool} (h : oldSweep f = some b) :
    solve f = some b := by
  cases done : oldDirect f with
  | some a =>
    simpa only [Articulation.Contraction.Sweep.solve,solve,done,Option.orElse_some] using h
  | none =>
    have later : oldDirect (Sweep.run f) = some b := by
      simpa only [Articulation.Contraction.Sweep.solve,done,Option.orElse_none] using h
    simp only [solve,done,Option.orElse_none,onFixed,later,Option.orElse_some]

theorem solve_total {f : CNF Nat} (wide : WidthThree f) (cover : Coverage f) :
    ∃ b,solve f = some b := by
  rcases cover with old | pair
  · obtain ⟨b,h⟩ := Articulation.Contraction.Sweep.solve_total wide old
    exact ⟨b,solve_retains h⟩
  · have decision : ∃ b,onFixed (Sweep.run f) = some b :=
      Mixed.orElse_later (attempt_total (Sweep.run_width wide) pair)
    exact Mixed.orElse_later decision

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) := by
  let direct := Articulation.Contraction.Sweep.direct_poly
  exact Mixed.orElse_poly direct ((Mixed.orElse_poly direct attempt_poly).comp Sweep.run_poly)

end CanonicalResidual.BinaryTorsoPath.TwoCut

namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

open Cslib.Logic.PL Cslib.Complexity

theorem fixed_arm_open {f : CNF Nat} (fixed : pick f = none) {v : Nat} (live : v ∈ f.distinctVars)
    {s : TwoTerminal.Names} (part : s ∈ Articulation.regions (f,v)) :
    let answer := Articulation.localProfile (TwoTerminal.localRows f s,v)
    answer.1 = none ∨ answer.2 = none := by
  have empty := (pick_none_iff f).mp fixed v live
  dsimp only
  cases h : Articulation.localProfile (TwoTerminal.localRows f s,v) with
  | mk low high =>
    cases low with
    | none => exact .inl rfl
    | some x =>
      cases high with
      | none => exact .inr rfl
      | some y =>
        have hit : (s,x,y) ∈ selected (f,v) := List.mem_filterMap.mpr
          ⟨s,part,by simp [h,pack]⟩
        exact (List.not_mem_nil (empty ▸ hit)).elim

theorem fixed_geometry {f : CNF Nat} (done : pick f = none) {v : Nat} (live : v ∈ f.distinctVars) :
    let q := (f,v)
    (Articulation.regions q).length ≤ 1 ∨
      (1 < (Articulation.regions q).length ∧
        ∀ s ∈ Articulation.regions q,
          let a := Articulation.localProfile (TwoTerminal.localRows f s,v)
          a.1 = none ∨ a.2 = none) := by
  by_cases small : (Articulation.regions (f,v)).length ≤ 1
  · exact .inl small
  · exact .inr ⟨Nat.lt_of_not_ge small,fun s hs => fixed_arm_open (s := s) done live hs⟩

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open CanonicalResidual.BinaryTorsoPath.Articulation.Contraction

set_option maxHeartbeats 1800000

def articulationFixedResidual (g : Gadget) (f : CNF Nat) : CNF Nat := Sweep.run (directHardResidual g f)

attribute [local irreducible] directHardResidual Sweep.run BinaryTorsoPath.Articulation.regions
  BinaryTorsoPath.Articulation.localProfile in
theorem fixedResidual_oneCut_geometry (g : Gadget) (f : CNF Nat) {v : Nat}
    (live : v ∈ (articulationFixedResidual g f).distinctVars) :
    let q := (articulationFixedResidual g f,v)
    (BinaryTorsoPath.Articulation.regions q).length ≤ 1 ∨
      (1 < (BinaryTorsoPath.Articulation.regions q).length ∧
        ∀ s ∈ BinaryTorsoPath.Articulation.regions q,
          let a := BinaryTorsoPath.Articulation.localProfile (TwoTerminal.localRows q.1 s,v)
          a.1 = none ∨ a.2 = none) :=
  Sweep.fixed_geometry (f := articulationFixedResidual g f)
    (Sweep.run_fixed (directHardResidual g f)) live

theorem unresolved_reaches_articulationFixed (g : Gadget) (f : CNF Nat)
    (h : withArticulationSweep g f = none) :
    hardCoveringResult g f = none ∧ Sweep.direct (articulationFixedResidual g f) = none := by
  unfold withArticulationSweep at h
  cases old : hardCoveringResult g f with
  | some b => simp [old] at h
  | none =>
    refine ⟨rfl,?_⟩
    simp only [old,Option.orElse_none,Sweep.solve] at h
    cases first : Sweep.direct (directHardResidual g f) with
    | some a => simp [first] at h
    | none => simpa only [first,Option.orElse_none,articulationFixedResidual] using h

def withTwoCut (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => BinaryTorsoPath.TwoCut.solve (directHardResidual g f))

theorem two_cut_exact {g : Gadget} {f : CNF Nat} {b : Bool} (h : withTwoCut g f = some b) :
    b = true ↔ f ∈ EUThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => hard_covering_result_exact)
    (fun _ hit => (BinaryTorsoPath.TwoCut.solve_exact hit).trans (hard_table_exact g f)) h

theorem two_cut_retains {g : Gadget} {f : CNF Nat} {b : Bool}
    (h : withArticulationSweep g f = some b) : withTwoCut g f = some b := by
  cases old : hardCoveringResult g f with
  | some c => simpa only [withArticulationSweep,withTwoCut,old,Option.orElse_some] using h
  | none =>
    have kept := BinaryTorsoPath.TwoCut.solve_retains
      (by simpa only [withArticulationSweep,old,Option.orElse_none] using h)
    simpa only [withTwoCut,old,Option.orElse_none] using kept

attribute [local irreducible] hardCoveringResult directHardResidual BinaryTorsoPath.TwoCut.solve
  ComputableInPolyTime encList encPair in
theorem two_cut_poly (g : Gadget) :
    ComputableInPolyTime (withTwoCut g) encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly (hard_covering_result_poly g)
    (ComputableInPolyTime.comp BinaryTorsoPath.TwoCut.solve_poly (hard_table_poly g))

theorem P_eq_NP_of_covered_two_cut (g : Gadget)
    (cover : ∀ f,hardCoveringResult g f = none →
      BinaryTorsoPath.TwoCut.Coverage (directHardResidual g f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let ask (r : CNF Nat) : Bool := (BinaryTorsoPath.TwoCut.solve r).getD false
  have cost : ComputableInPolyTime ask encCNF encBool :=
    optionGetDWithInput BinaryTorsoPath.TwoCut.solve_poly (const false)
  apply P_eq_NP_of_unresolved_table_solver g ask cost _ enc
  intro f old
  obtain ⟨b,hit⟩ := BinaryTorsoPath.TwoCut.solve_total (actual_direct_width g f) (cover f old)
  simpa only [ask,hit,Option.getD_some] using BinaryTorsoPath.TwoCut.solve_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
