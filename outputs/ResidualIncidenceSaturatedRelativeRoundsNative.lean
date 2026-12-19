import ResidualIncidenceSaturatedRelativeRounds

namespace CanonicalResidual.IncidenceSaturated.Relative.Rounds

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.UnitAnchor.Adaptive
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (clean_poly early_residual_poly)

set_option maxHeartbeats 1050000
set_option maxRecDepth 11000

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev S := encPair C B

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  (AutarkyProfile.dedup_poly BatchBinary.encRow).comp clean_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  let f := fst C B
  let stopped : ComputableInPolyTime (fun s : State => (s.1,true)) S S :=
    f.prod (const (encOut := B) true)
  let reduced := Relative.reduce_poly.comp f
  have cleanResult : ComputableInPolyTime (fun p : State × CNF Nat => (normalize p.2,false))
      (encPair S C) S :=
    (normalize_poly.comp (snd S C)).prod (const (encOut := B) false)
  have next := optionElimWithInput (body := fun (_ : State) g => (normalize g,false))
    reduced stopped cleanResult
  have matched : ComputableInPolyTime (fun s : State => match reduce s.1 with
      | none => (s.1,true)
      | some g => (normalize g,false)) S S := by
    apply next.of_enc_eq
    intro s
    change S (match reduce s.1 with | none => (s.1,true) | some g => (normalize g,false)) =
      S ((reduce s.1).elim (s.1,true) fun g => (normalize g,false))
    cases reduce s.1 <;> rfl
  have valid := ScopeProjection.width_poly.comp f
  unfold advance
  exact (snd C B).ite id' (valid.ite matched stopped)

theorem sweep_poly : ComputableInPolyTime sweep C C := by
  have fuel : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.length+1) C encUnary :=
    unary_add' ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)) (const 1)
  have init : ComputableInPolyTime (fun f : CNF Nat => (f,false)) C S :=
    id'.prod (const (encOut := B) false)
  have bound := ((PolyBounded.const 2).mul SymbolicBlock.storage_poly).add (PolyBounded.const 2)
  have execute := iterate fuel init advance_poly bound (fun f k _ => by
    have shape := run_snapshot f k
    have visible : (run f k).1.distinctVars ⊆ f.distinctVars :=
      fun _ used => CNF.mem_distinctVars.mpr (shape.1 (CNF.mem_distinctVars.mp used))
    have bounded := SymbolicBlock.storage_of_shape visible shape.2
    change (C (run f k).1).length ≤ _ at bounded
    change (S (run f k)).length ≤ _
    simp only [S,length_encPair,encBool_apply,List.length_singleton]
    omega)
  exact (fst C B).comp execute

attribute [local irreducible] sweep in
theorem source_sweep_poly : ComputableInPolyTime sourceSweep C C := by
  unfold sourceSweep
  exact sweep_poly.comp early_residual_poly

def finishBinary (f : CNF Nat) : Option Bool := TwoTerminal.finishBinary (sourceSweep f)

theorem finish_binary_exact {f : CNF Nat} {b : Bool} (hit : finishBinary f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (TwoTerminal.finishBinary_sound hit).trans (source_sweep_sat f)

attribute [local irreducible] sourceSweep TwoTerminal.finishBinary in
theorem finish_binary_poly : ComputableInPolyTime finishBinary C (encOption B) := by
  unfold finishBinary
  exact ComputableInPolyTime.comp (f := TwoTerminal.finishBinary) (g := sourceSweep)
    TwoTerminal.finishBinary_poly source_sweep_poly

attribute [local irreducible] sourceSweep in
theorem P_eq_NP_of_rounds_core_solver (solve : CNF Nat → Bool)
    (native : ComputableInPolyTime solve C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → reduce f = none → (solve f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => solve (sourceSweep f))
    (native.comp source_sweep_poly) _ enc
  intro f
  exact (correct _ (source_sweep_width f) (source_sweep_fixed f)).trans (source_sweep_sat f)

end CanonicalResidual.IncidenceSaturated.Relative.Rounds
