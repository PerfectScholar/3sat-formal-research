import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedReuse

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CommonQuotient (Plan)
open SignedSharing (encForm encTriple)

set_option maxHeartbeats 1350000

def result (p : Plan) (s : State) : Option Bool := TwoTerminal.finishBinary (contract p (formula s))

def withPlan (limit : Nat) (s : State) (p : Plan) : Option Bool :=
  (result p s).orElse (fun _ => result p (RegionPeel.core limit s))

def run (limit : Nat) (s : State) : Option Bool :=
  withPlan limit s (buildPlan s)

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (run limit (UnitGround.prepare q)).orElse (fun _ => EqualQuotient.solve limit cap q)

private theorem peel_restricts (limit : Nat) (s : State) : Restricts (RegionPeel.core limit s) s :=
  ⟨RegionPeel.core_frame limit s,RegionPeel.core_rows limit s⟩

theorem result_sound {s t : State} (width : Width s) (sub : Restricts t s)
    {b : Bool} (answer : result (buildPlan s) t = some b) :
    b = true ↔ Sat t :=
  (TwoTerminal.finishBinary_sound answer).trans (plan_valid_for_restriction width sub)

attribute [local irreducible] result RegionPeel.core EqualQuotient.solve

theorem run_sound {limit : Nat} {s : State} (width : Width s) {b : Bool}
    (answer : run limit s = some b) : b = true ↔ Sat s := by
  have sub := peel_restricts limit s
  cases first : result (buildPlan s) s with
  | none =>
    have answer' : result (buildPlan s) (RegionPeel.core limit s) = some b := by
      simpa [run,withPlan,first] using answer
    exact (result_sound width sub answer').trans (RegionPeel.core_sat limit s)
  | some v =>
    have same : v = b := by simpa [run,withPlan,first] using answer
    subst b
    exact result_sound width ⟨rfl,.refl _⟩ first

theorem run_retains {limit : Nat} {s : State} {b : Bool}
    (first : SignedQuotient.decide s = some b) : run limit s = some b := by
  have h : result (buildPlan s) s = some b := by
    unfold result
    exact first
  simp [run,withPlan,h]

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool}
    (answer : solve limit cap q = some b) : b = true ↔ Pinned q := by
  cases first : run limit (UnitGround.prepare q) with
  | none =>
    exact EqualQuotient.solve_sound (by simpa [solve,first] using answer)
  | some v =>
    have same : v = b := by simpa [solve,first] using answer
    subst b
    exact (run_sound (UnitGround.prepare_width q) first).trans (UnitGround.prepare_exact q)

attribute [local irreducible] run UnitGround.prepare SignedQuotient.attempt SignedQuotient.solve

private theorem missed_before {limit : Nat} {q : Query}
    (miss : run limit (UnitGround.prepare q) = none) : SignedQuotient.attempt q = none := by
  cases old : SignedQuotient.attempt q with
  | none => rfl
  | some b =>
    unfold SignedQuotient.attempt at old
    have new : run limit (UnitGround.prepare q) = some b := run_retains (limit := limit) old
    exact new.symm.trans miss

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : SignedQuotient.solve limit cap q = some b) : solve limit cap q = some b := by
  cases first : run limit (UnitGround.prepare q) with
  | none =>
    have oldAttempt : SignedQuotient.attempt q = none := missed_before (q := q) first
    have oldAnswer : EqualQuotient.solve limit cap q = some b := by
      simpa [SignedQuotient.solve,oldAttempt] using old
    simpa [solve,first] using oldAnswer
  | some v =>
    have newer := (run_sound (UnitGround.prepare_width q) first).trans (UnitGround.prepare_exact q)
    have eq := Bool.eq_iff_iff.mpr (newer.trans (SignedQuotient.solve_sound old).symm)
    simp [solve,first,eq]

private abbrev S := UnitGround.encState
private abbrev C := encCNF
private abbrev P := encList (encPair encNat (encPair encNat encBool))
private abbrev B := encBool
private abbrev O := encOption B
private abbrev A := encPair S P

private theorem formula_poly : ComputableInPolyTime formula S C :=
  listAppend' (fst C encForm) (flatMapWithInput (snd C encForm) (Anchors.rowCNF_poly.comp (snd S encTriple)))

private theorem result_poly :
    ComputableInPolyTime (fun t : State × Plan => result t.2 t.1) A O := by
  have compiled := contract_poly.comp ((snd S P).prod (formula_poly.comp (fst S P)))
  exact (TwoTerminal.finishBinary_poly.comp compiled).of_enc_eq (fun t => by unfold result; rfl)

private theorem withPlan_poly (limit : Nat) :
    ComputableInPolyTime (fun t : State × Plan => withPlan limit t.1 t.2) A O := by
  have next := result_poly.comp (((RegionPeel.core_poly limit).comp (fst S P)).prod (snd S P))
  exact (optionElimWithInput (body := fun (_ : State × Plan) b => some b)
    result_poly next ((optionSome B).comp (snd A B))).of_enc_eq (fun t => by
      cases h : result t.2 t.1 <;> simp [withPlan,h])

theorem run_poly (limit : Nat) : ComputableInPolyTime (run limit) S O := by
  have packed : ComputableInPolyTime (fun s : State => (s, buildPlan s)) S A :=
    (id' (encIn := S)).prod buildPlan_poly
  exact ((withPlan_poly limit).comp packed).of_enc_eq (fun _ => by unfold run; rfl)

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b)
    ((run_poly limit).comp UnitGround.prepare_poly) (EqualQuotient.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by
      cases h : run limit (UnitGround.prepare q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse
