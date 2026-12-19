import ResidualColourPaletteBoundaryGateWitnessConditionalBinaryEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle encRows)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2250000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev G := encPair C O
private abbrev I := encPair G C
private abbrev Q := encPair I L
private abbrev P := encPair Q R
private abbrev Result := encOption B
private abbrev Reply := encPair L Result
private abbrev Replies := encList Reply
private abbrev Frames := encPair C (encList (encPair R N))
private abbrev Frame := encPair Frames O
private abbrev ScopeCode := encPair encRows C
private abbrev Raw := encPair B (encPair ScopeCode R)

theorem shortRow_poly : ComputableInPolyTime shortRow R B :=
  unary_le' (length_list L) (const 2)

theorem thinPart_poly : ComputableInPolyTime thinPart C C := filter shortRow_poly

theorem slice_poly : ComputableInPolyTime slice (encPair C (encPair L C)) C := by
  let rest := snd C (encPair L C)
  let unit := cons' rest.fst' (const ([] : Clause Nat))
  let body := cons' unit (thinPart_poly.comp rest.snd')
  exact listAppend' (fst C (encPair L C)) body

theorem projection_poly : ComputableInPolyTime (fun p : Query × Clause Nat => projection p.1 p.2) P C :=
  Pinned.visible_poly.comp ((snd Q R).prod (fst Q R).fst'.snd')

theorem overlay_poly : ComputableInPolyTime (fun p : Query × CNF Nat => overlay p.1 p.2)
    (encPair Q C) O := by
  let q := fst Q C
  let args := q.fst'.fst'.fst'.prod (q.snd'.prod (snd Q C))
  exact GuardImplicationTable.build_poly.comp (slice_poly.comp args)

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem sweep_poly : ComputableInPolyTime (fun p : Query × Clause Nat => sweep p.1 p.2) P R := by
  let context := encPair O R
  let t := (fst context L).fst'
  let l := snd context L
  let query := GuardImplicationTable.precedes_poly.comp (t.prod (l.prod (negate_poly.comp l)))
  let step := filterWithInput
    (test := fun (p : GuardImplicationTable.Oracle × Clause Nat) l => !GuardImplicationTable.precedes p.1 l l.negate)
    (snd O R) (bool_not.comp query)
  let table := overlay_poly.comp ((fst Q R).prod projection_poly)
  exact step.comp (table.prod (snd Q R))

theorem close_poly : ComputableInPolyTime close Q R := by
  let q := fst I L
  let orig := q.snd'
  let seed := Pinned.close_poly.comp ((q.fst'.snd'.prod orig).prod (snd I L))
  let fuel := Closure.alphabetCount_poly.comp orig
  let cap := seed.polyBounded_length
  exact iterateWith (step := sweep) (id' (encIn := Q)) fuel seed sweep_poly cap (fun p i _ =>
    length_encList_sublist L (iterate_sublist p _ i))

theorem finalRows_poly : ComputableInPolyTime finalRows Q C := projection_poly.comp (id'.prod close_poly)

theorem covered_poly : ComputableInPolyTime covered (encPair O C) B := by
  let env := encPair O C
  let row := encPair env R
  let t := (fst row L).fst'.fst'
  let l := snd row L
  have query : ComputableInPolyTime (fun p : ((GuardImplicationTable.Oracle × CNF Nat) × Clause Nat) × Literal Nat =>
      GuardImplicationTable.precedes p.1.1.1 (Std.Sat.Literal.negate p.2) p.2) (encPair row L) B :=
    GuardImplicationTable.precedes_poly.comp (t.prod ((negate_poly.comp l).prod l))
  let enough := anyWithInput
    (test := fun (p : (GuardImplicationTable.Oracle × CNF Nat) × Clause Nat) (l : Literal Nat) =>
      GuardImplicationTable.precedes p.1.1 (Std.Sat.Literal.negate l) l)
    (snd env R) query
  exact allWithInput
    (test := fun (p : GuardImplicationTable.Oracle × CNF Nat) r =>
      shortRow r || r.any (fun t => GuardImplicationTable.precedes p.1 (Std.Sat.Literal.negate t) t))
    (snd O C) (bool_or' (shortRow_poly.comp (snd env R)) enough)

theorem answer_poly : ComputableInPolyTime answer Q Result := by
  let projected := id'.prod finalRows_poly
  let data := overlay_poly.prod (snd Q C)
  let ok := covered_poly.ite (const (encOut := Result) (some true)) (const none)
  exact ((fst O C).fst'.ite (const (some false)) ok).comp (data.comp projected)

theorem forced_poly : ComputableInPolyTime (fun p : Query × Literal Nat => forced p.1 p.2) (encPair Q L) B := by
  let p := fst Q L
  let l := snd Q L
  let table := overlay_poly.comp (p.prod (finalRows_poly.comp p))
  exact GuardImplicationTable.precedes_poly.comp (table.prod ((negate_poly.comp l).prod l))

theorem reports_poly : ComputableInPolyTime reports I Replies :=
  mapWithInput (f := fun (q : Input) t => (t,answer (q,t)))
    (Blockers.alphabet_poly.comp (snd G C)) ((snd I L).prod answer_poly)

theorem positive_poly : ComputableInPolyTime positive Replies B := by
  have check : ComputableInPolyTime (fun p : Bank × (Literal Nat × Option Bool) => p.2.2 == some true)
      (encPair Replies Reply) B :=
    beq (snd Replies Reply).snd' (const (some true))
  exact anyWithInput (test := fun (_ : Bank) (r : Literal Nat × Option Bool) => r.2 == some true) id' check

theorem dead_poly : ComputableInPolyTime (fun p : Bank × Literal Nat => dead p.1 p.2)
    (encPair Replies L) B := by
  let param := encPair Replies L
  let entry := snd param Reply
  let name := beq entry.fst' (fst param Reply).snd'
  let found := beq entry.snd' (const (some false))
  exact anyWithInput (test := fun (p : Bank × Literal Nat) e => (e.1 == p.2) && (e.2 == some false))
    (fst Replies L) (bool_and' name found)

theorem blocked_poly : ComputableInPolyTime blocked (encPair Replies C) B := by
  let env := encPair Replies C
  let row := encPair env R
  let check := dead_poly.comp ((fst row L).fst'.fst'.prod (snd row L))
  let no := allWithInput (test := fun (p : (Bank × CNF Nat) × Clause Nat) t => dead p.1.1 t)
    (snd env R) check
  exact anyWithInput (test := fun (p : Bank × CNF Nat) r => r.all (dead p.1))
    (snd Replies C) no

theorem conclude_poly : ComputableInPolyTime conclude (encPair Replies C) Result :=
  (positive_poly.comp (fst Replies C)).ite (const (some true))
    (blocked_poly.ite (const (some false)) (const none))

theorem solveInput_poly : ComputableInPolyTime solveInput I Result :=
  conclude_poly.comp (reports_poly.prod (snd G C))

theorem fromFrame_poly : ComputableInPolyTime fromFrame Frame Result := by
  let data := fst Frames O
  let g := data.fst'.prod (snd Frames O)
  let rows := (map Semantic.demand_poly).comp data.snd'
  let reduced := Pinned.execute_poly.comp (g.prod rows)
  exact solveInput_poly.comp (g.prod reduced)

theorem fromScope_poly : ComputableInPolyTime fromScope ScopeCode Result :=
  fromFrame_poly.comp (Exchange.attach_poly.comp Latent.openFrame_poly)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result := by
  let data := (snd B (encPair ScopeCode R)).fst'
  let scope := data.fst'.prod (WitnessSplit.trim_poly.comp data)
  exact (fst B (encPair ScopeCode R)).ite (const (some false)) (fromScope_poly.comp scope)

theorem direct_poly : ComputableInPolyTime direct C Result := by
  let base := thinPart_poly.prod (GuardImplicationTable.build_poly.comp thinPart_poly)
  exact solveInput_poly.comp (base.prod id')

theorem run_poly : ComputableInPolyTime run C Result :=
  orElse_poly Pinned.run_poly (orElse_poly (attempt_poly.comp WitnessSplit.prepare_poly) direct_poly)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary
