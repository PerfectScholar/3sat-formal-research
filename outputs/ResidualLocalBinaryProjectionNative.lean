import ResidualLocalBinaryProjectionContraction

namespace CanonicalResidual.LocalClauseRepair.BinaryProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 6600
set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encList N
private abbrev P := encList C
private abbrev O := encOracle
private abbrev Os := encList O
private abbrev J := encPair C R
private abbrev X := encPair J P
private abbrev S := encPair C P
private abbrev U := encOption C

theorem words_poly : ComputableInPolyTime words J C :=
  Probe.SupportClosure.LinearSeeds.assignments_poly.comp (scope_poly.comp (snd C R))

attribute [local irreducible] nearby words in
theorem family_poly : ComputableInPolyTime family J P := by
  let specialize := SemanticSupport.FloodClosure.restrictList_poly.comp
    ((nearby_poly.comp (fst J R)).prod (snd J R))
  exact (AutarkyProfile.dedup_poly C).comp
    (mapWithInput (f := fun q p => (nearby q).restrictList p) words_poly specialize)

attribute [local irreducible] scope in
theorem surface_poly : ComputableInPolyTime surface J W := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C R)
  let bound := scope_poly.comp (fst J N).snd'
  let keep := bool_not.comp (contains bound (snd J N))
  exact filterWithInput (test := fun (q : Job) v => !(scope q.2).contains v) names keep

attribute [local irreducible] exteriorBinary GuardImplicationTable.build in
theorem phaseTables_poly : ComputableInPolyTime (fun x : Job × Profiles => phaseTables x.1 x.2) X Os := by
  let ctx := fst (encPair C P) C
  let combine := listAppend' ctx.fst' (snd (encPair C P) C)
  let table := GuardImplicationTable.build_poly.comp combine
  let all := mapWithInput (f := fun (x : CNF Nat × Profiles) p => GuardImplicationTable.build (x.1 ++ p))
    (snd C P) table
  exact all.comp ((exteriorBinary_poly.comp (fst J P)).prod (snd J P))

attribute [local irreducible] negations ProjectedPins.Shared.check in
theorem learned_poly : ComputableInPolyTime (fun x : List Oracle × Clause Nat => learned x.1 x.2)
    (encPair Os R) B := by
  let ctx := fst (encPair Os R) O
  let pins := negations_poly.comp ctx.snd'
  let test := GuardedPrivateEnvelope.pins_poly.comp ((snd (encPair Os R) O).prod pins)
  exact allWithInput (test := fun (x : List Oracle × Clause Nat) o => !ProjectedPins.Shared.check o (negations x.2))
    (fst Os R) (bool_not.comp test)

attribute [local irreducible] surface learned phaseTables in
theorem summaryWith_poly : ComputableInPolyTime (fun x : Job × Profiles => summaryWith x.1 x.2) X C := by
  let catalog := GuardPrivate.catalog_poly.comp (surface_poly.comp (fst J P))
  let body := filterWithInput (test := fun (x : List Oracle × CNF Nat) r => learned x.1 r)
    (snd Os C) (learned_poly.comp ((fst (encPair Os C) R).fst'.prod (snd (encPair Os C) R)))
  exact body.comp (phaseTables_poly.prod catalog)

attribute [local irreducible] blocks GuardImplicationTable.build in
theorem exactWith_poly : ComputableInPolyTime (fun x : CNF Nat × Profiles => exactWith x.1 x.2) S B := by
  let table := GuardImplicationTable.build_poly.comp (fst C P)
  let packed := (table.prod (const (encOut := R) [])).prod (snd C P)
  exact bool_not.comp ((blocks_poly 8).comp packed)

attribute [local irreducible] scope in
theorem outside_poly : ComputableInPolyTime outside J C :=
  TwoTerminal.outsideRows_poly.comp ((fst C R).prod (scope_poly.comp (snd C R)))

attribute [local irreducible] exteriorBinary negations ProjectedPins.Shared.check in
theorem trim_poly : ComputableInPolyTime (fun x : Job × CNF Nat => trim x.1 x.2) (encPair J C) C := by
  let ctx := fst (encPair O C) R
  let pins := negations_poly.comp (snd (encPair O C) R)
  let test := GuardedPrivateEnvelope.pins_poly.comp (ctx.fst'.prod pins)
  let rows := filterWithInput (test := fun (x : Oracle × CNF Nat) r => ProjectedPins.Shared.check x.1 (negations r))
    (snd O C) test
  let oracle := GuardImplicationTable.build_poly.comp (exteriorBinary_poly.comp (fst J C))
  exact (AutarkyProfile.dedup_poly R).comp (rows.comp (oracle.prod (snd J C)))

attribute [local irreducible] outside trim in
theorem replaceWith_poly : ComputableInPolyTime (fun x : Job × CNF Nat => replaceWith x.1 x.2)
    (encPair J C) C :=
  listAppend' (outside_poly.comp (fst J C)) trim_poly

theorem shape_poly : ComputableInPolyTime shape J B := by
  let valid := OneSAT.computableInPolyTime_exactClauseCheck.comp (snd C R)
  let narrow := allWithInput (test := fun (_ : Job) (r : Clause Nat) => decide (r.length ≤ 3))
    (fst C R) (unary_le' ((length_list L).comp (snd J R)) (const 3))
  exact bool_and' valid narrow

attribute [local irreducible] shape family summaryWith exactWith replaceWith in
theorem project_poly : ComputableInPolyTime project J U := by
  let state := encPair J S
  let formatted := (id' (encIn := J)).prod family_poly
  let data := ((fst J P).prod (summaryWith_poly.prod (snd J P))).comp formatted
  let allowed := exactWith_poly.comp (snd J S)
  let replace := replaceWith_poly.comp ((fst J S).prod (snd J S).fst')
  let success := (optionSome C).comp replace
  let output := ite' allowed success (const (encIn := state) (encOut := U) none)
  exact ite' shape_poly (output.comp data) (const none)

attribute [local irreducible] project bits in
theorem reducing_poly : ComputableInPolyTime reducing J U := by
  let previous := (encoding_length C).comp (fst J C).fst'
  let candidate := (encoding_length C).comp (snd J C)
  let small := unary_lt' candidate previous
  have keep : ComputableInPolyTime
      (fun x : Job × CNF Nat => if bits x.2 < bits x.1.1 then some x.2 else none) (encPair J C) U :=
    (ite_decide small ((optionSome C).comp (snd J C)) (const none)).of_enc_eq
      (fun _ => by simp [bits])
  let next := optionElimWithInput
    (body := fun (q : Job) g => if bits g < bits q.1 then some g else none)
    project_poly (const none) keep
  exact next.of_enc_eq (fun q => by
    cases h : project q with
    | none => simp [reducing,h]
    | some g => by_cases small : bits g < bits q.1 <;> simp [reducing,h,Option.filter,small])

attribute [local irreducible] reducing in
theorem pick_poly : ComputableInPolyTime pick C U :=
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (id' (encIn := C)) reducing_poly

attribute [local irreducible] pick in
theorem step_poly : ComputableInPolyTime step C C := optionGetDWithInput pick_poly id'

attribute [local irreducible] step in
theorem saturate_poly : ComputableInPolyTime saturate C C :=
  iterateWith (par := fun f : CNF Nat => f) (step := fun _ => step) id' (encoding_length C) id'
    (step_poly.comp (snd C C)) PolyBounded.self (fun f n _ => iteration_bits f n)

def run (f : CNF Nat) : Option Bool :=
  (LocalClauseRepair.run f).orElse (fun _ => LocalClauseRepair.run (saturate f))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases earlier : LocalClauseRepair.run f with
  | none =>
    have next : LocalClauseRepair.run (saturate f) = some b := by simpa [run,earlier] using hit
    exact (LocalClauseRepair.run_exact next).trans (saturate_exact f)
  | some c =>
    exact LocalClauseRepair.run_exact (earlier.trans (by simpa [run,earlier] using hit))

theorem run_extends {f : CNF Nat} {b : Bool} (old : LocalClauseRepair.run f = some b) : run f = some b := by
  simp [run,old]

attribute [local irreducible] saturate LocalClauseRepair.run in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let dispatcher := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    LocalClauseRepair.run_poly (LocalClauseRepair.run_poly.comp saturate_poly) ((optionSome B).comp (snd C B))
  exact dispatcher.of_enc_eq (fun f => by cases h : LocalClauseRepair.run f <;> simp [run,h])

end CanonicalResidual.LocalClauseRepair.BinaryProjection
