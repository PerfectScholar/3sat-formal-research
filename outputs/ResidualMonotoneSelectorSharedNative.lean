import ResidualMonotoneSelectorSharedSolve
import ResidualMonotoneSelectorNative
import ResidualMonotoneSelectorEntry

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.OppositeBinaryBalance
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents (combine_poly)
open CanonicalResidual.AutarkyProfile (dedup_poly)
open SelectorModes (shortBits_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair N N
private abbrev KS := encList P
private abbrev PS := encList KS
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev V := encList N
private abbrev T := encList V
private abbrev C := encCNF
private abbrev LL := encPair L (encPair L L)
private abbrev K := encPair P LL
private abbrev G := encPair P K
private abbrev GS := encList G
private abbrev E := encPair T GS
private abbrev Q := encPair E R
private abbrev Post := encPair P R
private abbrev Posts := encList Post
private abbrev PlanEnc := encPair C (encPair Posts PS)
private abbrev AN := AffineDenialFusion.encQuery

private theorem activeRows_poly : ComputableInPolyTime (fun p : Pins × Gated => activeRows p.1 p.2)
    (encPair R G) C := by
  let pins := fst R G
  let packet := (snd R G).snd'
  let h := lookup_poly.comp (pins.prod packet.fst'.fst')
  let t := lookup_poly.comp (pins.prod packet.fst'.snd')
  let on := const (encIn := encPair R G) (encOut := B) true
  exact shortBits_poly.comp ((on.prod packet).prod (h.prod t))

private theorem post_poly : ComputableInPolyTime (fun p : Pins × Gated => post p.1 p.2)
    (encPair R G) Posts := by
  let I := encPair R G
  let tag := (fst I R).snd'.fst'
  let written := mapWithInput (f := fun (p : Pins × Gated) (r : Clause Nat) => (p.2.1,r))
    activeRows_poly (tag.prod (snd I R))
  exact sensitiveOn_poly.ite written (const [])

theorem postings_poly : ComputableInPolyTime postings Q Posts := by
  let eval := post_poly.comp ((fst Q G).snd'.prod (snd Q G))
  exact flatMapWithInput (f := fun (q : Query) (g : Gated) => post q.2 g) (fst E R).snd' eval

theorem select_poly : ComputableInPolyTime (fun p : List Posting × Keys => select p.1 p.2)
    (encPair Posts KS) C := by
  let I := encPair Posts KS
  let keep := contains (fst I Post).snd' (snd I Post).fst'
  let chosen := filterWithInput (test := fun (p : List Posting × Keys) (q : Posting) => p.2.contains q.1)
    (fst Posts KS) keep
  exact (map (snd P R)).comp chosen

theorem differences_poly : ComputableInPolyTime differences PlanEnc (encList C) := by
  let part := snd C (encPair Posts PS)
  let pick := select_poly.comp ((fst PlanEnc KS).snd'.fst'.prod (snd PlanEnc KS))
  let rows := mapWithInput (f := fun (p : Plan) (k : Keys) => select p.2.1 k) part.snd' pick
  exact (dedup_poly C).comp rows

private theorem outside_poly : ComputableInPolyTime (fun p : Keys × Keys => outside p.1 p.2)
    (encPair KS KS) KS := by
  let I := encPair KS KS
  let keep := bool_not.comp (contains (fst I P).fst' (snd I P))
  exact filterWithInput (test := fun (p : Keys × Keys) (key : Pair) => !p.1.contains key)
    (snd KS KS) keep

theorem fixedKeys_poly : ComputableInPolyTime fixedKeys PS KS := by
  let I := encPair PS P
  let holds := contains (snd I KS) (fst I KS).snd'
  let inAll := allWithInput (test := fun (p : List Keys × Pair) (k : Keys) => k.contains p.2)
    (fst PS P) holds
  exact filterWithInput (test := fun (profiles : List Keys) (key : Pair) =>
    profiles.all (fun k => k.contains key))
    (ComputableInPolyTime.headD (encA := KS) (encL := PS) []) inAll

theorem makePlan_poly : ComputableInPolyTime makePlan Q PlanEnc := by
  let Raw := encPair C (encPair Posts PS)
  let base := materialize_poly.comp ((id' (encIn := Q)).prod (const ([] : Keys)))
  let gather := base.prod (postings_poly.prod basis_poly)
  let I := encPair Raw KS
  let scanned := fst Raw KS
  let must := snd Raw KS
  let compulsory := select_poly.comp (scanned.snd'.fst'.prod must)
  let core := listAppend' scanned.fst' compulsory
  let remain := bool_not.comp (contains (fst I Post).snd' (snd I Post).fst')
  let kept := filterWithInput (test := fun (p : (CNF Nat × (List Posting × List Keys)) × Keys) (q : Posting) =>
    !p.2.contains q.1) scanned.snd'.fst' remain
  let each := outside_poly.comp ((fst I KS).snd'.prod (snd I KS))
  let splits := mapWithInput (f := fun (p : (CNF Nat × (List Posting × List Keys)) × Keys) (k : Keys) =>
    outside p.2 k) scanned.snd'.snd' each
  let common := fixedKeys_poly.comp (snd C (encPair Posts PS)).snd'
  exact ((core.prod (kept.prod splits)).comp ((id' (encIn := Raw)).prod common)).comp gather

theorem closeCore_poly : ComputableInPolyTime closeCore C AN :=
  Feedback.closedRows_poly.comp
    ((const (encOut := XORSAT.encoding) ([] : AffineRows.Equations)).prod (id' (encIn := C)))

private theorem rootReply_poly : ComputableInPolyTime rootReply AN O := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst XORSAT.encoding C)
  exact live.ite SeedBinary.solve_poly (const (some false))

private theorem answerDelta_poly : ComputableInPolyTime (fun p : (Closed × Option Bool) × CNF Nat =>
    answerDelta p.1.1 p.1.2 p.2) (encPair (encPair AN O) C) O := by
  let cl := (fst (encPair AN O) C).fst'
  let more := snd (encPair AN O) C
  have empty : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B := by fun_prop
  let body := listAppend' cl.snd' more
  let attempt := Feedback.decide_poly.comp (cl.fst'.prod body)
  exact (empty.comp more).ite (fst (encPair AN O) C).snd' attempt

private theorem solveClosed_poly : ComputableInPolyTime (fun p : Plan × Closed => solveClosed p.1 p.2)
    (encPair PlanEnc AN) O := by
  let Raw := encPair PlanEnc AN
  let I := encPair Raw O
  let S := fst Raw O
  let observed := snd Raw O
  let failed := beq observed (const (some false))
  let extra := differences_poly.comp S.fst'
  let reply := ((fst I C).fst'.snd').prod (fst I C).snd'
  let answer := answerDelta_poly.comp (reply.prod (snd I C))
  let many := mapWithInput (f := fun (p : (Plan × Closed) × Option Bool) (extra : CNF Nat) =>
    answerDelta p.1.2 p.2 extra) extra answer
  exact (failed.ite (const (some false)) (combine_poly.comp many)).comp
    ((id' (encIn := Raw)).prod (rootReply_poly.comp (snd PlanEnc AN)))

theorem solvePlan_poly : ComputableInPolyTime solvePlan PlanEnc O := by
  let branch := (snd C (encPair Posts PS)).snd'
  have empty : ComputableInPolyTime (List.isEmpty (α := Keys)) PS B := by fun_prop
  let close := closeCore_poly.comp (fst C (encPair Posts PS))
  let ask := solveClosed_poly.comp ((id' (encIn := PlanEnc)).prod close)
  exact (empty.comp branch).ite (const (some false)) ask

theorem run_poly : ComputableInPolyTime run Q O :=
  (valid_poly.comp (fst E R)).ite (solvePlan_poly.comp makePlan_poly) (const none)

def runCNF (q : CNF Nat × Pins) : Option Bool :=
  (fromCNF q.1).bind fun inst => run (inst,q.2)

theorem runCNF_exact {q : CNF Nat × Pins} {b : Bool} (hit : runCNF q = some b) :
    b = true ↔ (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable := by
  unfold runCNF at hit
  cases found : fromCNF q.1 with
  | none => simp [found] at hit
  | some inst =>
    rw [found,Option.bind_some] at hit
    exact (run_exact hit).trans (exists_congr (fromCNF_exact found q.2)).symm

theorem runCNF_poly : ComputableInPolyTime runCNF (encPair C R) O := by
  let I := encPair C R
  let prep := fromCNF_poly.comp (fst C R)
  let query := (snd I E).prod (fst I E).snd'
  let ask := run_poly.comp query
  apply (optionElimWithInput (body := fun (q : CNF Nat × Pins) (inst : Instance) => run (inst,q.2))
    prep (const none) ask).of_enc_eq
  intro q
  simp only [runCNF,Function.comp_apply]
  cases fromCNF q.1 <;> rfl

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared
