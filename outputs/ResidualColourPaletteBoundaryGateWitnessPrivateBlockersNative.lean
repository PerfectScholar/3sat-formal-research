import ResidualColourPaletteBoundaryGateWitnessPrivateBlockersLoop
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly orElse_sound)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev OC := encPair O C
private abbrev A := encPair L L
private abbrev E := encPair A R
private abbrev K := encList E
private abbrev P := encPair E E
private abbrev MP := encOption P
private abbrev Q := encPair O (encPair C K)
private abbrev Piv := encPair L A
private abbrev ZoneCode := encPair O (encPair C Piv)
private abbrev RP := encPair R R
private abbrev ZoneRows := encPair ZoneCode RP
private abbrev SepCode := encPair OC (encPair L RP)
private abbrev GateCode := encPair OC P
private abbrev St := encPair C B
private abbrev Iter := encPair St K
private abbrev TickInput := encPair O Iter
private abbrev StageInput := encPair O (encPair K C)
private abbrev D := encRows
private abbrev Z := encPair R N
private abbrev Frames := encPair C (encList Z)
private abbrev Frame := encPair Frames O
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

private theorem contains_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.contains p.2) (encPair R L) B := by
  let q := encPair R L
  let test := beq (fst q L).snd' (snd q L)
  exact (anyWithInput (test := fun (p : Clause Nat × Literal Nat) r => p.2 == r)
    (fst R L) test).of_enc_eq (fun _ => by rw [List.any_beq])

theorem outside_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => outside p.1 p.2)
    (encPair C L) C := by
  let env := encPair C L
  let x := (fst env R).snd'
  let r := snd env R
  let reject := bool_not.comp (contains_poly.comp (r.prod x))
  have test : ComputableInPolyTime (fun p : (CNF Nat × Literal Nat) × Clause Nat =>
      !p.2.contains p.1.2) (encPair env R) B :=
    reject.of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => !r.contains p.2) (fst C L) test

theorem privateCandidate_poly : ComputableInPolyTime
    (fun p : Clause Nat × Literal Nat × Literal Nat => privateCandidate p.1 p.2.1 p.2.2)
    (encPair R A) B := by
  let r := fst R A
  let uv := snd R A
  let u := contains_poly.comp (r.prod uv.fst')
  let v := contains_poly.comp (r.prod uv.snd')
  exact (bool_and' u (bool_not.comp v)).of_enc_eq (fun _ => rfl)

theorem fitsThree_poly :
    ComputableInPolyTime (fun p : (Oracle × Pivot) × Literal Nat => fitsThree p.1.1 p.1.2 p.2)
      (encPair (encPair O Piv) L) B := by
  let q := fst (encPair O Piv) L
  let l := snd (encPair O Piv) L
  let fitX := bool_not.comp (Generated.conflict_poly.comp (q.fst'.prod (q.snd'.fst'.prod l)))
  let fitU := bool_not.comp (Generated.conflict_poly.comp (q.fst'.prod (q.snd'.snd'.fst'.prod l)))
  let fitV := bool_not.comp (Generated.conflict_poly.comp (q.fst'.prod (q.snd'.snd'.snd'.prod l)))
  exact (bool_and' (bool_and' fitX fitU) fitV).of_enc_eq (fun _ => rfl)

theorem permitted_poly : ComputableInPolyTime (fun p : (Zone × RowPair) × Literal Nat => permitted p.1 p.2)
    (encPair ZoneRows L) B := by
  let q := fst ZoneRows L
  let l := snd ZoneRows L
  let offLeft := bool_not.comp (contains_poly.comp (q.snd'.fst'.prod l))
  let offRight := bool_not.comp (contains_poly.comp (q.snd'.snd'.prod l))
  let rest := fitsThree_poly.comp ((q.fst'.fst'.prod q.fst'.snd'.snd').prod l)
  exact (bool_and' (bool_and' offLeft offRight) rest).of_enc_eq (fun _ => rfl)

theorem service_poly :
    ComputableInPolyTime (fun p : (Zone × RowPair) × Clause Nat => service p.1 p.2)
      (encPair ZoneRows R) B := by
  let q := fst ZoneRows R
  let r := snd ZoneRows R
  let piv := q.fst'.snd'.snd'.snd'
  let u := contains_poly.comp (r.prod piv.fst')
  let v := contains_poly.comp (r.prod piv.snd')
  let here := fst (encPair ZoneRows R) L
  let test := permitted_poly.comp (here.fst'.prod (snd (encPair ZoneRows R) L))
  let fresh := anyWithInput (test := fun (p : (Zone × RowPair) × Clause Nat) l => permitted p.1 l)
    r test
  exact (bool_or' (bool_or' u v) fresh).of_enc_eq (fun _ => rfl)

theorem rightRow_poly :
    ComputableInPolyTime (fun p : (Zone × Clause Nat) × Clause Nat => rightRow p.1 p.2)
      (encPair (encPair ZoneCode R) R) B := by
  let q := fst (encPair ZoneCode R) R
  let r := snd (encPair ZoneCode R) R
  let uv := q.fst'.snd'.snd'.snd'
  let privateOK := privateCandidate_poly.comp (r.prod (uv.snd'.prod uv.fst'))
  let ctx := q.fst'.prod (q.snd'.prod r)
  let every := allWithInput (test := service) (fst ZoneCode RP).snd'.fst' service_poly
  exact (bool_and' privateOK (every.comp ctx)).of_enc_eq (fun _ => rfl)

theorem leftRow_poly : ComputableInPolyTime (fun p : Zone × Clause Nat => leftRow p.1 p.2)
    (encPair ZoneCode R) B := by
  let q := fst ZoneCode R
  let r := snd ZoneCode R
  let privateOK := privateCandidate_poly.comp (r.prod q.snd'.snd'.snd')
  let right := anyWithInput (test := rightRow) q.snd'.fst' rightRow_poly
  exact (bool_and' privateOK right).of_enc_eq (fun _ => rfl)

theorem hasPrivatePair_poly : ComputableInPolyTime hasPrivatePair ZoneCode B :=
  anyWithInput (test := leftRow) (snd O (encPair C Piv)).fst' leftRow_poly

theorem mayNeedBoth_poly : ComputableInPolyTime mayNeedBoth ZoneCode B := by
  let uv := (snd O (encPair C Piv)).snd'.snd'
  let compatible := bool_not.comp (Generated.conflict_poly.comp ((fst O (encPair C Piv)).prod uv))
  exact (bool_and' compatible (bool_or' (beq uv.fst' uv.snd') hasPrivatePair_poly)).of_enc_eq (fun _ => rfl)

theorem clearAcross_poly : ComputableInPolyTime clearAcross SepCode B := by
  let q := fst SepCode L
  let builder := fst (encPair SepCode L) L
  let saved := builder.fst'
  let p := saved.snd'.fst'.prod (builder.snd'.prod (snd (encPair SepCode L) L))
  let input := saved.fst'.fst'.prod (saved.fst'.snd'.prod p)
  let test := bool_not.comp (mayNeedBoth_poly.comp input)
  let each := allWithInput (test := fun (p : Separation × Literal Nat) v =>
    !mayNeedBoth (p.1.1.1,p.1.1.2,p.1.2.1,p.2,v)) q.snd'.snd'.snd' test
  let left := (snd OC (encPair L RP)).snd'.fst'
  exact allWithInput (test := fun (p : Separation) u =>
    p.2.2.2.all fun v => !mayNeedBoth (p.1.1,p.1.2,p.2.1,u,v)) left each

theorem gate_poly : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × TwoWay.Pair => gate p.1 p.2)
    GateCode B := by
  let env := fst OC P
  let o := env.fst'
  let rows := env.snd'
  let a := (snd OC P).fst'
  let b := (snd OC P).snd'
  let x := a.fst'.snd'
  let y := a.fst'.fst'
  let z := b.fst'.fst'
  let common := beq x b.fst'.snd'
  let distinct := bool_not.comp (beq y z)
  let vy := bool_not.comp (Generated.conflict_poly.comp (o.prod (y.prod y)))
  let vz := bool_not.comp (Generated.conflict_poly.comp (o.prod (z.prod z)))
  let left := Generated.removeLiteral_poly.comp (a.snd'.prod x)
  let right := Generated.removeLiteral_poly.comp (b.snd'.prod x)
  let out := outside_poly.comp (rows.prod x)
  let sep := clearAcross_poly.comp ((o.prod out).prod (x.prod (left.prod right)))
  exact (bool_and' (bool_and' (bool_and' common distinct) (bool_and' vy vz)) sep).of_enc_eq
    (fun _ => rfl)

theorem forLeft_poly : ComputableInPolyTime forLeft (encPair Q E) MP := by
  let env := encPair Q E
  let ctx := fst env E
  let right := snd env E
  let output := ctx.snd'.prod right
  let look := ctx.fst'.fst'.prod ctx.fst'.snd'.fst'
  let cond := gate_poly.comp (look.prod output)
  have offer : ComputableInPolyTime (fun p : (Search × Record) × Record =>
      if gate (p.1.1.1,p.1.1.2.1) (p.1.2,p.2) then some (p.1.2,p.2) else none) (encPair env E) MP :=
    (cond.ite ((optionSome P).comp output) (const none)).of_enc_eq (fun _ => rfl)
  exact findSome_poly (fst Q E).snd'.snd' offer

theorem choose_poly : ComputableInPolyTime choose Q MP :=
  findSome_poly (snd O (encPair C K)).snd' forLeft_poly

theorem stage_poly : ComputableInPolyTime (fun p : Oracle × Book × CNF Nat => stage p.1 p.2)
    StageInput C := by
  let raw := encPair StageInput C
  let s := fst StageInput C
  let old := snd StageInput C
  let pivot := choose_poly.comp (s.fst'.prod (s.snd'.snd'.prod s.snd'.fst'))
  let p := fst raw P
  let x := (snd raw P).fst'.fst'.snd'
  let rowCut := TwoWay.cut_poly.comp (p.fst'.snd'.snd'.prod x)
  have branch : ComputableInPolyTime (fun p : ((Oracle × Book × CNF Nat) × CNF Nat) × Pair =>
      cut p.1.1.2.2 p.2.1.1.2) (encPair raw P) C :=
    rowCut.of_enc_eq (fun _ => rfl)
  let after := optionElimWithInput (body := fun (q : (Oracle × Book × CNF Nat) × CNF Nat) p =>
    cut q.1.2.2 p.1.1.2) pivot old branch
  let program := ((beq old s.snd'.snd').ite after old).comp
    (id'.prod TwoWay.stage_poly)
  apply program.of_enc_eq
  intro q
  by_cases same : TwoWay.stage q.1 q.2 = q.2.2
  · cases next : choose (q.1,q.2.2,q.2.1) <;> simp [stage,Function.comp_apply,same,next]
  · simp [stage,Function.comp_apply,same]

theorem tick_poly : ComputableInPolyTime (fun p : Oracle × Iteration => tick p.1 p.2) TickInput Iter := by
  let env := fst O Iter
  let st := snd O Iter
  let next := stage_poly.comp (env.prod (st.snd'.prod st.fst'.fst'))
  let prev := fst TickInput C
  let rows := snd TickInput C
  let done := bool_or' (beq rows prev.snd'.fst'.fst') (Closure.shortTest_poly.comp rows)
  let trim := Blockers.restrict_poly.comp ((Blockers.alphabet_poly.comp rows).prod prev.snd'.snd')
  let update := (rows.prod done).prod trim
  exact st.fst'.snd'.ite st (update.comp (id'.prod next))

private theorem tick_book_bits (o : Oracle) (s : Iteration) :
    (K (tick o s).2).length ≤ (K s.2).length := by
  unfold tick
  split
  · exact le_rfl
  · exact Blockers.restrict_bits _ _

theorem iterations_book_bits (q : Oracle × CNF Nat) (i : Nat) :
    (K ((tick q.1)^[i] (start true q)).2).length ≤ (K (prepare q)).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_book_bits _ _).trans ih

private theorem iterations_bits (q : Oracle × CNF Nat) (i : Nat) :
    (Iter ((tick q.1)^[i] (start true q))).length ≤ 4*(C q.2).length+5+(K (prepare q)).length := by
  let s := (tick q.1)^[i] (start true q)
  have small := iterations_book_bits q i
  have rows : (C s.1.1).length ≤ (C q.2).length := Closure.refines_bits (iterations_refine q i)
  have bit : (B s.1.2).length = 1 := by cases s.1.2 <;> rfl
  change ((encPair (encPair C B) K) s).length ≤ _
  rw [length_encPair,length_encPair,bit]
  change (K s.2).length ≤ _ at small
  omega

attribute [local irreducible] tick

theorem execute_poly : ComputableInPolyTime execute OC C := by
  let rows := snd O C
  let fuel := unary_add' (Closure.alphabetCount_poly.comp rows) (const 2)
  let rowSize := ((PolyBounded.const 4).mul rows.polyBounded_length).add (PolyBounded.const 5)
  let upper := rowSize.add Blockers.prepare_poly.polyBounded_length
  have loop := iterateWith (step := tick) (fst O C) fuel (Blockers.start_poly true)
    tick_poly upper (fun q i _ => iterations_bits q i)
  exact (Closure.shortTest_poly.comp rows).ite rows (((fst St K).fst').comp loop)

def tryClosure (p : Latent.Frame) : Option Bool :=
  Exchange.binaryAnswer (p.1.1,execute (p.2,p.1.2.map demand))

def solve (s : Scope) : Option Bool :=
  let p := Exchange.attach (Latent.openFrame s)
  (tryClosure p).orElse (fun _ => Exchange.finish p)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

theorem previous_availability (p : Latent.Frame) (hit : (TwoWay.tryClosure p).isSome = true) :
    (tryClosure p).isSome = true := by
  apply (Dominance.binaryAnswer_available _ _).mpr
  exact preserves_binary _ ((Dominance.binaryAnswer_available _ _).mp hit)

theorem tryClosure_exact {s : Scope} {ans : Bool}
    (found : tryClosure (Exchange.attach (Latent.openFrame s)) = some ans) :
    ans = true ↔ (Semantic.fold s).Satisfiable :=
  (Exchange.binaryAnswer_exact (compiled_binary _) found).trans
    ((execute_exact (compiled_binary _)).trans
      ((all_demands_exact s).trans (Semantic.fold_exact s).symm))

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ (Semantic.fold s).Satisfiable :=
  orElse_sound (fun _ seen => tryClosure_exact seen) (fun _ seen => Exchange.finish_exact seen) hit

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  apply Iff.trans _ (Semantic.foldCNF_exact f)
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · have result : false = b := by simpa [attempt,closed] using hit
    have folded : Semantic.foldCNF f = [[]] := by simp [Semantic.foldCNF,Semantic.foldPrepared,closed]
    rw [← result,folded]
    exact iff_of_false (by decide) (by rintro ⟨a,ha⟩; simp [CNF.eval_cons] at ha)
  · have result : solve (Roots.preparedScope (WitnessSplit.prepare f)) = some b := by
      simpa [attempt,closed] using hit
    simpa [Semantic.foldCNF,Semantic.foldPrepared,closed] using solve_exact result

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ seen => attempt_exact seen) (fun _ seen => Generated.run_exact seen) hit

theorem tryClosure_poly : ComputableInPolyTime tryClosure Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let reduced := execute_poly.comp (o.prod input)
  exact Exchange.binaryAnswer_poly.comp (raw.fst'.prod reduced)

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  (orElse_poly tryClosure_poly Exchange.finish_poly).comp (Exchange.attach_poly.comp Latent.openFrame_poly)

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact orElse_poly (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers
