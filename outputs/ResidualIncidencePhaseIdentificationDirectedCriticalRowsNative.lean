import ResidualIncidencePhaseIdentificationDirectedCriticalRowsEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly narrow_poly narrow)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOracle
private abbrev J := encPair L R
private abbrev Js := encList J
private abbrev T := encPair R O
private abbrev Ts := encList T
private abbrev G := encPair L O
private abbrev Gs := encList G
private abbrev K := encPair N N
private abbrev E := encPair N L
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev D := encPair Ns Es
private abbrev Scope := encPair (encPair F Ns) Gs
private abbrev Verdict := encOption B

private theorem short_rows_poly : ComputableInPolyTime binaryRows F F :=
  filter (unary_le' (length_list L) (const 2))

private theorem tail_poly :
    ComputableInPolyTime (fun p : Clause' × Nat => tail p.1 p.2) (encPair R N) R := by
  let pair := encPair R N
  have accepted : ComputableInPolyTime (fun p : (Clause' × Nat) × Literal Nat => p.2.1 != p.1.2)
      (encPair pair L) B := bool_not.comp (beq (snd pair L).fst' (fst pair L).snd')
  let remaining := filterWithInput (test := fun (p : Clause' × Nat) (l : Literal Nat) => l.1 != p.2) (fst R N) accepted
  exact Canonical.canonical_poly.comp remaining

private theorem inRow_poly : ComputableInPolyTime inRow R Js := by
  let l := snd R L
  let opposed := l.fst'.prod (bool_not.comp l.snd')
  let targets := filterWithInput (test := fun (r : Clause') (l : Literal Nat) => !r.contains l.negate)
    id' (bool_not.comp (contains (fst R L) opposed))
  let packet := tail_poly.comp ((fst R L).prod l.fst')
  exact mapWithInput (f := fun (r : Clause') (l : Literal Nat) => (l,tail r l.1)) targets (l.prod packet)

attribute [local irreducible] inRow in
private theorem jobs_poly : ComputableInPolyTime jobs F Js :=
  flatMapWithInput (f := fun (_ : Rows) r => inRow r) id' (inRow_poly.comp (snd F R))

private theorem keys_poly : ComputableInPolyTime keys Js F :=
  (AutarkyProfile.dedup_poly R).comp (map (snd L R))

attribute [local irreducible] keys in
theorem buildCache_poly : ComputableInPolyTime
    (fun p : Rows × List Job => buildCache p.1 p.2) (encPair F Js) Ts := by
  let Frame := encPair F F
  let Work := encPair Frame F
  let data := ((fst F Js).prod (short_rows_poly.comp (fst F Js))).prod
    (keys_poly.comp (snd F Js))
  let c := snd Work R
  let args := (fst Work R).fst'.prod c
  let lookup := OracleTable.build_poly.comp (ProbeRows.prepared_poly.comp args)
  let collect := mapWithInput (f := fun (p : (Rows × Rows) × Rows) c =>
    (c,OracleTable.build (ProbeRows.prepared p.1.1 p.1.2 c))) (snd Frame F) (c.prod lookup)
  exact collect.comp data

private theorem read_poly : ComputableInPolyTime (fun p : Table × Clause' => read p.1 p.2) (encPair Ts R) O := by
  let slot := encPair Ts R
  let cell := snd slot T
  let found := findWithInput (test := fun (p : Table × Clause') c => c.1 == p.2)
    (fst Ts R) (beq cell.fst' (fst slot T).snd')
  let result := optionMapWithInput (f := fun (_ : Table × Clause') c => c.2) found cell.snd'
  exact optionGetDWithInput result (const (false,[]))

attribute [local irreducible] jobs read buildCache in
theorem reports_poly : ComputableInPolyTime reports F Gs := by
  let Work := encPair Ts Js
  let w := fst Work J
  let j := snd Work J
  let lookup := read_poly.comp (w.fst'.prod j.snd')
  let done := mapWithInput (f := fun (p : Table × List Job) j => (j.1,read p.1 j.2))
    (snd Ts Js) (j.fst'.prod lookup)
  exact done.comp ((buildCache_poly.comp (id'.prod jobs_poly)).prod jobs_poly)

attribute [local irreducible] ProjectedPins.Shared.check in
private theorem noWrong_poly : ComputableInPolyTime
    (fun p : (Oracle × Nat) × (Bool × Bool) => noWrong p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair O N) (encPair B B)) B := by
  let pair := encPair B B
  let left := fst (encPair O N) pair
  let right := snd (encPair O N) pair
  let stays := bool_not.comp right.snd'
  let wrong := right.fst'.ite right.snd' stays
  let pin := cons' (left.snd'.prod wrong) (const (encOut := R) [])
  have run := bool_not.comp (pins_poly.comp (left.fst'.prod pin))
  exact run.of_enc_eq (fun p => by cases h : p.2.1 <;> simp [noWrong,signedValue,Function.comp_apply,h])

attribute [local irreducible] noWrong in
private theorem each_poly : ComputableInPolyTime (fun p : Rule × Report => each p.1 p.2) (encPair E G) B := by
  let e := fst E G
  let r := snd E G
  let unrelated := bool_not.comp (beq r.fst'.fst' e.snd'.fst')
  let query := (r.snd'.prod e.fst').prod (e.snd'.snd'.prod r.fst'.snd')
  exact bool_or' unrelated (noWrong_poly.comp query)

private theorem approves_poly : ComputableInPolyTime (fun p : List Report × Rule => approves p.1 p.2)
    (encPair Gs E) B := by
  let call := encPair Gs E
  let e := (fst call G).snd'
  exact allWithInput (test := fun (p : List Report × Rule) r => each p.2 r) (fst Gs E)
    (each_poly.comp (e.prod (snd call G)))

attribute [local irreducible] approves Directed.anyCandidate in
private theorem candidate_poly :
    ComputableInPolyTime (fun p : (Rows × List Report) × (Nat × Nat) => candidate p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair F Gs) K) (encOption E) := by
  let input := fst (encPair F Gs) K
  let ids := snd (encPair F Gs) K
  let code (b : Bool) := ids.fst'.prod (ids.snd'.prod (const (encOut := B) b))
  let test (b : Bool) := approves_poly.comp (input.snd'.prod (code b))
  let result (b : Bool) := (optionSome E).comp (code b)
  let prior := Directed.anyCandidate_poly.comp (input.fst'.prod ids)
  let program := (beq ids.fst' ids.snd').ite (const none)
    ((test false).ite (result false) ((test true).ite (result true) prior))
  exact program.of_enc_eq (fun p => by simp [candidate,Function.comp_apply])

private theorem optionList_poly : ComputableInPolyTime (Option.toList (α := Rule)) (encOption E) Es := by
  apply (optionElimWithInput (body := fun (_ : Option Rule) e => [e])
    id' (const []) (cons' (snd (encOption E) E) (const []))).of_enc_eq
  intro k
  cases k <;> rfl

attribute [local irreducible] candidate in
private theorem outgoing_poly :
    ComputableInPolyTime (fun p : ((Rows × List Nat) × List Report) × Nat =>
      outgoing p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair Scope N) Es := by
  let env := fst (encPair Scope N) N
  let x := env.snd'
  let y := snd (encPair Scope N) N
  let query := (env.fst'.fst'.fst'.prod env.fst'.snd').prod (x.prod y)
  exact flatMapWithInput (f := fun (p : ((Rows × List Nat) × List Report) × Nat) y =>
    (candidate p.1.1.1 p.1.2 p.2 y).toList) (fst Scope N).fst'.snd'
    (optionList_poly.comp (candidate_poly.comp query))

attribute [local irreducible] reports outgoing in
theorem discover_poly : ComputableInPolyTime discover F D := by
  let names := (fst (encPair F Ns) Gs).snd'
  let dirs := flatMapWithInput (f := fun (p : (Rows × List Nat) × List Report) x => outgoing p.1.1 p.1.2 p.2 x)
    names outgoing_poly
  exact (names.prod dirs).comp ((id'.prod pivots_poly).prod reports_poly)

attribute [local irreducible] discover Reachability.forest in
theorem schedule_poly : ComputableInPolyTime schedule F Es :=
  Reachability.forest_poly.comp discover_poly

attribute [local irreducible] schedule Directed.rewrite in
theorem batch_poly : ComputableInPolyTime batch F F := Directed.rewrite_poly.comp (schedule_poly.prod id')

attribute [local irreducible] Reachability.solve Contextual.solve batch narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let fallback := narrow_poly.ite (Contextual.solve_poly.comp batch_poly) (const none)
  let program := optionElimWithInput (body := fun (_ : Rows) b => some b)
    Reachability.solve_poly fallback ((optionSome B).comp (snd F B))
  exact program.of_enc_eq (fun f => by unfold solve; cases Reachability.solve f <;> rfl)

#print axioms buildCache_poly
#print axioms reports_poly
#print axioms discover_poly
#print axioms batch_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows
