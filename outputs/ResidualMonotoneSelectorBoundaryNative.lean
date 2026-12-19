import ResidualMonotoneSelectorBoundarySolve
import ResidualMonotoneSelectorSharedNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.OppositeBinaryBalance
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn encEqn)
open CanonicalResidual.AutarkyProfile (dedup_poly)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents (combine_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev VV := encList V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev A := XORSAT.encoding
private abbrev AN := AffineDenialFusion.encQuery
private abbrev SP := encPair VV V
private abbrev P := encPair N N
private abbrev KS := encList P
private abbrev PS := encList KS
private abbrev Post := encPair P R
private abbrev Posts := encList Post
private abbrev PlanEnc := encPair C (encPair Posts PS)
private abbrev Parts := encPair AN AN
private abbrev K := encPair P (encPair L (encPair L L))
private abbrev GS := encList (encPair P K)
private abbrev E := encPair VV GS
private abbrev Q := encPair E R

private theorem namesOfEqn_poly : ComputableInPolyTime (fun e : Eqn => e.vars) encEqn V := by
  fun_prop

private theorem namesOfRow_poly : ComputableInPolyTime (fun r : Clause Nat => r.map Prod.fst) R V :=
  map (fst N B)

theorem supports_poly : ComputableInPolyTime supports AN VV := by
  let equations := (map namesOfEqn_poly).comp (fst A C)
  let clauses := (map namesOfRow_poly).comp (snd A C)
  exact listAppend' equations clauses

private theorem hits_poly : ComputableInPolyTime (fun p : Names × Names => hits p.1 p.2)
    (encPair V V) B := by
  let I := encPair V V
  exact anyWithInput (test := fun (p : Names × Names) (n : Nat) => p.1.contains n)
    (snd V V) (contains (fst I N).fst' (snd I N))

theorem grow_poly : ComputableInPolyTime (fun q : Spread × Names => grow q.1 q.2)
    (encPair SP V) V := by
  let I := encPair SP V
  let J := encPair I N
  let ctx := fst J V
  let row := snd J V
  let seen := ctx.fst'.snd'
  let target := ctx.snd'
  let touches := hits_poly.comp (seen.prod row)
  let same := contains row target
  let exposes := bool_and' same touches
  let next := anyWithInput (test := fun (q : (Spread × Names) × Nat) (r : Names) =>
    r.contains q.2 && hits q.1.2 r) (fst I N).fst'.fst' exposes
  let visited := contains (fst I N).snd' (snd I N)
  exact filterWithInput (test := fun (q : Spread × Names) (n : Nat) =>
    q.2.contains n || q.1.1.any (fun row => row.contains n && hits q.2 row))
    (fst SP V).snd' (bool_or' visited next)

private theorem initial_poly : ComputableInPolyTime (fun q : Spread × Names => initial q.1 q.2)
    (encPair SP V) V := by
  let I := encPair SP V
  exact filterWithInput (test := fun (p : Spread × Names) (n : Nat) => p.2.contains n)
    (fst SP V).snd' (contains (fst I N).snd' (snd I N))

theorem within_poly : ComputableInPolyTime (fun q : Spread × Names => within q.1 q.2)
    (encPair SP V) V := by
  let catalogue := (fst SP V).snd'
  let budget := (length_list N).comp catalogue
  exact iterateWith (par := Prod.fst) (step := grow) (fst SP V) budget initial_poly
    grow_poly catalogue.polyBounded_length (fun q i _ => length_encList_sublist N (step_sublist q.1 q.2 i))

private theorem spread_poly : ComputableInPolyTime (fun p : Closed × Names => spread p.1 p.2)
    (encPair AN V) SP := by
  let rows := supports_poly.comp (fst AN V)
  let arena := listAppend' (snd AN V) ((ComputableInPolyTime.flatten N).comp rows)
  exact rows.prod ((dedup_poly N).comp arena)

theorem reachable_poly : ComputableInPolyTime (fun p : Closed × Names => reachable p.1 p.2)
    (encPair AN V) V :=
  within_poly.comp (spread_poly.prod (snd AN V))

theorem cut_poly : ComputableInPolyTime (fun p : Closed × Names => cut p.1 p.2)
    (encPair AN V) Parts := by
  let I := encPair AN V
  let eqn := snd I encEqn
  let req := fst I encEqn
  let touchEq := hits_poly.comp (req.snd'.prod (namesOfEqn_poly.comp eqn))
  let row := snd I R
  let base := fst I R
  let touchRow := hits_poly.comp (base.snd'.prod (namesOfRow_poly.comp row))
  let equations := (fst AN V).fst'
  let clauses := (fst AN V).snd'
  let nearE := filterWithInput (test := fun (p : Closed × Names) (e : Eqn) => hits p.2 e.vars)
    equations touchEq
  let farE := filterWithInput (test := fun (p : Closed × Names) (e : Eqn) => !hits p.2 e.vars)
    equations (bool_not.comp touchEq)
  let nearR := filterWithInput (test := fun (p : Closed × Names) (r : Clause Nat) => hits p.2 (r.map Prod.fst))
    clauses touchRow
  let farR := filterWithInput (test := fun (p : Closed × Names) (r : Clause Nat) => !hits p.2 (r.map Prod.fst))
    clauses (bool_not.comp touchRow)
  exact (nearE.prod nearR).prod (farE.prod farR)

theorem deltaSeeds_poly : ComputableInPolyTime deltaSeeds PlanEnc V := by
  let load := snd C (encPair Posts PS)
  let names := (ComputableInPolyTime.flatten P).comp load.snd'
  exact (CNF.computableInPolyTime_vars N).comp (select_poly.comp (load.fst'.prod names))

theorem splitCore_poly : ComputableInPolyTime (fun p : Plan × Closed => splitCore p.1 p.2)
    (encPair PlanEnc AN) Parts := by
  let core := snd PlanEnc AN
  let seed := deltaSeeds_poly.comp (fst PlanEnc AN)
  let reach := reachable_poly.comp (core.prod seed)
  exact cut_poly.comp (core.prod reach)

private theorem joinReplies_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool =>
    joinReplies p.1 p.2) (encPair O O) O := by
  let l := fst O O
  let r := snd O O
  let fail := bool_or' (beq l (const (some false))) (beq r (const (some false)))
  let good := bool_and' (beq l (const (some true))) (beq r (const (some true)))
  exact fail.ite (const (some false)) (good.ite (const (some true)) (const none))

private theorem solveInner_poly : ComputableInPolyTime (fun q : Plan × Closed => solveInner q.1 q.2)
    (encPair PlanEnc AN) O := by
  let I := encPair PlanEnc AN
  let st := (fst I C).snd'
  let extra := snd I C
  let query := st.fst'.prod (listAppend' st.snd' extra)
  let runs := mapWithInput (f := fun (p : Plan × Closed) (extra : CNF Nat) =>
    Feedback.decide (attach p.2 extra)) (differences_poly.comp (fst PlanEnc AN))
    (Feedback.decide_poly.comp query)
  exact combine_poly.comp runs

private theorem solveSplit_poly : ComputableInPolyTime (fun q : Plan × Split => solveSplit q.1 q.2)
    (encPair PlanEnc Parts) O := by
  let I := encPair PlanEnc Parts
  let R := encPair I O
  let p := fst I O
  let outside := snd I O
  let fail := beq outside (const (some false))
  let query := p.fst'.prod p.snd'.fst'
  let inner := solveInner_poly.comp query
  let together := joinReplies_poly.comp (outside.prod inner)
  let out := Feedback.decide_poly.comp (snd PlanEnc Parts).snd'
  exact (fail.ite (const (some false)) together).comp ((id' (encIn := I)).prod out)

attribute [local irreducible] solvePlan solveSplit splitCore closeCore in
theorem solvePlan_poly : ComputableInPolyTime solvePlan PlanEnc O := by
  let branch := (snd C (encPair Posts PS)).snd'
  have empty : ComputableInPolyTime (List.isEmpty (α := Keys)) PS B := by fun_prop
  let closed := closeCore_poly.comp (fst C (encPair Posts PS))
  let p := id' (encIn := PlanEnc)
  let pieces := splitCore_poly.comp (p.prod closed)
  let program := (empty.comp branch).ite (const (some false)) (solveSplit_poly.comp (p.prod pieces))
  exact program.of_enc_eq (fun q => by rw [solvePlan]; rfl)

attribute [local irreducible] run solvePlan makePlan in
theorem run_poly : ComputableInPolyTime run Q O := by
  let program := (valid_poly.comp (fst E R)).ite (solvePlan_poly.comp makePlan_poly) (const none)
  exact program.of_enc_eq (fun q => by rw [run]; rfl)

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

theorem solveSplitPrepared_poly : ComputableInPolyTime (fun q : Plan × Split => solveSplit q.1 q.2)
    (encPair PlanEnc Parts) O := solveSplit_poly

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary
