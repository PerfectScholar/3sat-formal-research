import ResidualBinaryTorsoTwoCutSymmetric

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Symmetric

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor
open Articulation.Contraction
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator (either_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev B := encBool
private abbrev O := encOption B
private abbrev OP := encPair O O
private abbrev P := encPair OP OP
private abbrev D := encPair C (encList C)
private abbrev R := encPair E D
private abbrev W := encPair (encPair E P) C
private abbrev I := encPair B (encPair OP Q)
private abbrev T := encPair B (encPair P Q)

set_option maxHeartbeats 240000

theorem closed_poly : ComputableInPolyTime closed C B := by
  let lit := encPair N B
  let row := encList lit
  have flipLit : ComputableInPolyTime (Std.Sat.Literal.negate : Literal Nat → Literal Nat) lit lit :=
    (fst N B).prod (bool_not.comp (snd N B))
  have flipRow : ComputableInPolyTime flipped row row := map flipLit
  let args := fst (encPair C row) row
  let candidate := snd (encPair C row) row
  have found := anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => p.2 == r)
    (fst C row) (beq args.snd' candidate)
  have member : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.contains p.2) (encPair C row) B :=
    found.of_enc_eq fun p => congrArg B (List.contains_eq_any_beq (l := p.1) (a := p.2))
  exact allWithInput id' (member.comp ((fst C row).prod (flipRow.comp (snd C row))))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem usePair_poly (a b : Bits) : ComputableInPolyTime
    (fun w : Bool × ((Option Bool × Option Bool) × Query) =>
      updatePair w.1 w.2.1.1 w.2.1.2 (fun _ => Early.phase w.2.2.2 w.2.2.1 a)
        (fun _ => Early.phase w.2.2.2 w.2.2.1 b)) I OP := by
  let on := fst B (encPair OP Q)
  let rest := snd B (encPair OP Q)
  let states := rest.fst'
  let x := states.fst'
  let y := states.snd'
  let u := (Early.phase_poly a).comp rest.snd'
  let v := (Early.phase_poly b).comp rest.snd'
  let no := const (some false) (encIn := I) (encOut := O)
  let liveX := bool_not.comp (beq x no)
  let liveY := bool_not.comp (beq y no)
  let share := bool_and' (bool_and' on liveX) liveY
  -- Save the first local answer before branching, so the successful branch never recomputes it.
  let stored := snd I O
  have bind := (optionIsSome stored).ite stored (v.comp (fst I O))
  have reply : ComputableInPolyTime (fun w : Bool × ((Option Bool × Option Bool) × Query) =>
      reuse (fun _ => Early.phase w.2.2.2 w.2.2.1 a) (fun _ => Early.phase w.2.2.2 w.2.2.1 b)) I O :=
    bind.comp (id'.prod u)
  let data := fst OP O
  let r := snd OP O
  have paired := ((Early.both_poly.comp (data.fst'.prod r)).prod
    (Early.both_poly.comp (data.snd'.prod r))).comp (states.prod reply)
  have separate := ((beq x no).ite no (Early.both_poly.comp (x.prod u))).prod
    ((beq y no).ite no (Early.both_poly.comp (y.prod v)))
  exact share.ite paired separate

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem update_poly : ComputableInPolyTime
    (fun w : Bool × (Profile × Query) => update w.1 (Early.phase w.2.2.2 w.2.2.1) w.2.1) T P := by
  let on := fst B (encPair P Q)
  let table := (snd B (encPair P Q)).fst'
  let q := (snd B (encPair P Q)).snd'
  let cell (b : Bits) := (Early.value_poly b).comp table
  let inputs (a : Bits) := on.prod (((cell a).prod (cell (opposite a))).prod q)
  have summary := ((usePair_poly diag (opposite diag)).comp (inputs diag)).prod
    ((usePair_poly cross (opposite cross)).comp (inputs cross))
  let d := fst OP OP
  let c := snd OP OP
  exact (((d.fst'.prod c.fst').prod (c.snd'.prod d.snd')).comp summary)

attribute [local irreducible] update ComputableInPolyTime encPair encList in
theorem step_poly : ComputableInPolyTime
    (fun w : (Pins × Profile) × CNF Nat => step w.1.1 w.1.2 w.2) W P := by
  let input := fst (encPair E P) C
  let f := snd (encPair E P) C
  have args : ComputableInPolyTime (fun w : (Pins × Profile) × CNF Nat =>
      (closed w.2,w.1.2,(w.2,w.1.1))) W T :=
    (closed_poly.comp f).prod (input.snd'.prod (f.prod input.fst'))
  exact update_poly.comp args

theorem finish_poly : ComputableInPolyTime
    (fun w : Pins × (CNF Nat × List (CNF Nat)) => finish w.1 w.2) R P :=
  foldlWith (step := step) (fst E D) (snd E D).snd' Early.start_poly step_poly (.const 40)
    (fun _ _ _ => Early.table_size _)

attribute [local irreducible] finish Early.prepare ComputableInPolyTime encPair encList in
theorem inspect_poly : ComputableInPolyTime inspect Q P := by
  have ready : ComputableInPolyTime (fun q : Query => (q.2,Early.prepare q)) Q R :=
    (snd C E).prod Early.prepare_poly
  exact finish_poly.comp ready

attribute [local irreducible] inspect ComputableInPolyTime encPair encList in
theorem tryPins_poly : ComputableInPolyTime tryPins Q O := by
  let p := snd C E
  let cell := Early.value_poly
  have values := cons' (cell (false,false)) (cons' (cell (false,true))
    (cons' (cell (true,false)) (cons' (cell (true,true)) (const [] (encOut := encList O)))))
  exact (beq p.fst' p.snd').ite (const none) (either_poly.comp (values.comp inspect_poly))

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let trial := fun (f : CNF Nat) e => tryPins (f,e)
  have pick := findWithInput (test := fun f e => (trial f e).isSome)
    TwoCut.candidates_poly (optionIsSome tryPins_poly)
  have result := optionElimWithInput (body := trial) pick (const none) tryPins_poly
  apply result.of_enc_eq
  intro f
  rw [attempt,← Early.find_bind]
  cases ((candidates f).find? (fun e => (tryPins (f,e)).isSome)) <;> rfl

def onFixed (f : CNF Nat) : Option Bool := (Sweep.direct f).orElse (fun _ => attempt f)

def solve (f : CNF Nat) : Option Bool := (Sweep.direct f).orElse (fun _ => onFixed (Sweep.run f))

theorem solve_exact {f : CNF Nat} {a : Bool} (h : solve f = some a) : a = true ↔ f.Satisfiable := by
  apply Mixed.orElse_sound (fun _ => Sweep.direct_exact) ?_ h
  intro _ hit
  exact (Mixed.orElse_sound (fun _ => Sweep.direct_exact) (fun _ => attempt_exact) hit).trans (Sweep.run_sat f)

theorem solve_retains (f : CNF Nat) : Refines (solve f) (Early.solve f) := by
  intro a h
  cases first : Sweep.direct f with
  | some b => simpa only [solve,Early.solve,first,Option.orElse_some] using h
  | none =>
    simp only [solve,Early.solve,first,Option.orElse_none,onFixed,Early.onFixed] at h ⊢
    cases next : Sweep.direct (Sweep.run f) with
    | some b => simpa only [next,Option.orElse_some] using h
    | none =>
      simp only [next,Option.orElse_none] at h ⊢
      exact attempt_retains _ _ h

theorem solve_poly : ComputableInPolyTime solve C O :=
  Mixed.orElse_poly Sweep.direct_poly ((Mixed.orElse_poly Sweep.direct_poly attempt_poly).comp Sweep.run_poly)

end CanonicalResidual.BinaryTorsoPath.TwoCut.Symmetric

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Padding (Gadget)

def withSymmetricTwoCut (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => BinaryTorsoPath.TwoCut.Symmetric.solve (directHardResidual g f))

theorem symmetric_two_cut_exact {g : Gadget} {f : CNF Nat} {a : Bool}
    (h : withSymmetricTwoCut g f = some a) : a = true ↔ f ∈ EUThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => hard_covering_result_exact)
    (fun _ hit => (BinaryTorsoPath.TwoCut.Symmetric.solve_exact hit).trans (hard_table_exact g f)) h

theorem symmetric_two_cut_retains (g : Gadget) (f : CNF Nat) :
    BinaryTorsoPath.TwoCut.Symmetric.Refines (withSymmetricTwoCut g f) (withEarlyTwoCut g f) := by
  intro a h
  cases orig : hardCoveringResult g f with
  | some b => simpa only [withSymmetricTwoCut,withEarlyTwoCut,orig,Option.orElse_some] using h
  | none =>
    simp only [withSymmetricTwoCut,withEarlyTwoCut,orig,Option.orElse_none] at h ⊢
    exact BinaryTorsoPath.TwoCut.Symmetric.solve_retains _ a h

attribute [local irreducible] hardCoveringResult directHardResidual BinaryTorsoPath.TwoCut.Symmetric.solve
  ComputableInPolyTime encList encPair in
theorem symmetric_two_cut_poly (g : Gadget) :
    ComputableInPolyTime (withSymmetricTwoCut g) encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly (hard_covering_result_poly g)
    (ComputableInPolyTime.comp BinaryTorsoPath.TwoCut.Symmetric.solve_poly (hard_table_poly g))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
