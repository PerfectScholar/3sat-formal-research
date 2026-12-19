import ResidualColourPaletteBoundaryGateWitnessSynchronizedExchangeLoop
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly orElse_sound)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev G := encPair C O
private abbrev GC := encPair G C
private abbrev A := encPair L L
private abbrev E := encPair A R
private abbrev K := encList E
private abbrev P := encPair E E
private abbrev MP := encOption P
private abbrev Q := encPair O K
private abbrev Piv := encPair L A
private abbrev St := encPair C B
private abbrev Iter := encPair St K
private abbrev TickInput := encPair G Iter
private abbrev StageInput := encPair G (encPair K C)
private abbrev D := encRows
private abbrev Z := encPair R N
private abbrev Frames := encPair C (encList Z)
private abbrev Frame := encPair Frames O
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

theorem without_poly :
    ComputableInPolyTime (fun q : Clause Nat × Literal Nat × Literal Nat => without q.1 q.2.1 q.2.2)
      (encPair R A) R := by
  let rs := fst R A
  let old := snd R A
  let first := Generated.removeLiteral_poly.comp (rs.prod old.fst')
  exact Generated.removeLiteral_poly.comp (first.prod old.snd')

private theorem empty_poly :
    ComputableInPolyTime (List.isEmpty (α := Literal Nat)) R B := by
  exact (beq id' (const ([] : Clause Nat))).of_enc_eq (fun r => by cases r <;> rfl)

private theorem allConflict_poly :
    ComputableInPolyTime (fun q : (Oracle × Literal Nat) × Clause Nat =>
      q.2.all fun t => conflict (q.1.1,q.1.2,t)) (encPair (encPair O L) R) B := by
  let env := encPair (encPair O L) R
  let ctx := fst env L
  let test := Generated.conflict_poly.comp (ctx.fst'.fst'.prod (ctx.fst'.snd'.prod (snd env L)))
  exact allWithInput (test := fun (q : (Oracle × Literal Nat) × Clause Nat) t =>
    conflict (q.1.1,q.1.2,t)) (snd (encPair O L) R) test

theorem gate_poly : ComputableInPolyTime (fun q : Oracle × Move => gate q.1 q.2)
    (encPair O P) B := by
  let o := fst O P
  let a := (snd O P).fst'
  let c := (snd O P).snd'
  let x := a.fst'.snd'
  let y := a.fst'.fst'
  let u := c.fst'.snd'
  let w := c.fst'.fst'
  let uNew := bool_not.comp (beq u x)
  let wNew := bool_not.comp (beq w x)
  let member := contains a.snd' u
  let fits := bool_not.comp (Generated.conflict_poly.comp (o.prod (y.prod w)))
  let residualL := without_poly.comp (a.snd'.prod (x.prod u))
  let residualR := without_poly.comp (c.snd'.prod (x.prod u))
  let empty := empty_poly.comp residualL
  let blocked := allConflict_poly.comp ((o.prod x).prod residualR)
  let first := bool_and' (bool_and' (bool_and' uNew wNew) member) fits
  exact (bool_and' (bool_and' first empty) blocked).of_enc_eq (fun _ => rfl)

theorem forLeft_poly : ComputableInPolyTime forLeft (encPair Q E) MP := by
  let env := encPair Q E
  let ctx := fst env E
  let right := snd env E
  let output := ctx.snd'.prod right
  let cond := gate_poly.comp (ctx.fst'.fst'.prod output)
  have offer : ComputableInPolyTime (fun p : (Query × Record) × Record =>
      if gate p.1.1.1 (p.1.2,p.2) then some (p.1.2,p.2) else none) (encPair env E) MP :=
    (cond.ite ((optionSome P).comp output) (const none)).of_enc_eq (fun _ => rfl)
  exact findSome_poly (fst Q E).snd' offer

theorem choose_poly : ComputableInPolyTime choose Q MP :=
  findSome_poly (snd O K) forLeft_poly

theorem stage_poly : ComputableInPolyTime (fun p : Background × Book × CNF Nat => stage p.1 p.2)
    StageInput C := by
  let raw := encPair StageInput C
  let s := fst StageInput C
  let old := snd StageInput C
  let pivot := choose_poly.comp (s.fst'.snd'.prod s.snd'.fst')
  let p := fst raw P
  let x := (snd raw P).fst'.fst'.snd'
  let rowCut := TwoWay.cut_poly.comp (p.fst'.snd'.snd'.prod x)
  have branch : ComputableInPolyTime (fun p : ((Background × Book × CNF Nat) × CNF Nat) × Pair =>
      cut p.1.1.2.2 p.2.1.1.2) (encPair raw P) C :=
    rowCut.of_enc_eq (fun _ => rfl)
  let after := optionElimWithInput (body := fun (q : (Background × Book × CNF Nat) × CNF Nat) p =>
    cut q.1.2.2 p.1.1.2) pivot old branch
  let program := ((beq old s.snd'.snd').ite after old).comp
    (id'.prod Refutation.stage_poly)
  apply program.of_enc_eq
  intro q
  by_cases same : Refutation.stage q.1 q.2 = q.2.2
  · cases next : choose (q.1.2,q.2.1) <;> simp [stage,Function.comp_apply,same,next]
  · simp [stage,Function.comp_apply,same]

theorem tick_poly : ComputableInPolyTime (fun p : Background × Iteration => tick p.1 p.2) TickInput Iter := by
  let env := fst G Iter
  let st := snd G Iter
  let next := stage_poly.comp (env.prod (st.snd'.prod st.fst'.fst'))
  let prev := fst TickInput C
  let rows := snd TickInput C
  let done := bool_or' (beq rows prev.snd'.fst'.fst') (Closure.shortTest_poly.comp rows)
  let trim := Blockers.restrict_poly.comp ((Blockers.alphabet_poly.comp rows).prod prev.snd'.snd')
  let update := (rows.prod done).prod trim
  exact st.fst'.snd'.ite st (update.comp (id'.prod next))

private theorem tick_book_bits (o : Background) (s : Iteration) :
    (K (tick o s).2).length ≤ (K s.2).length := by
  unfold tick
  split
  · exact le_rfl
  · exact Blockers.restrict_bits _ _

theorem iterations_book_bits (q : Background × CNF Nat) (i : Nat) :
    (K ((tick q.1)^[i] (Refutation.initial q)).2).length ≤ (K (prepare (q.1.2,q.2))).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_book_bits _ _).trans ih

private theorem iterations_bits (q : Background × CNF Nat) (i : Nat) :
    (Iter ((tick q.1)^[i] (Refutation.initial q))).length ≤ 4*(C q.2).length+5+(K (prepare (q.1.2,q.2))).length := by
  let s := (tick q.1)^[i] (Refutation.initial q)
  have small := iterations_book_bits q i
  have rows : (C s.1.1).length ≤ (C q.2).length := Closure.refines_bits (iterations_refine q i)
  have bit : (B s.1.2).length = 1 := by cases s.1.2 <;> rfl
  change ((encPair (encPair C B) K) s).length ≤ _
  rw [length_encPair,length_encPair,bit]
  change (K s.2).length ≤ _ at small
  omega

attribute [local irreducible] tick

theorem execute_poly : ComputableInPolyTime execute GC C := by
  let rows := snd G C
  let fuel := unary_add' (Closure.alphabetCount_poly.comp rows) (const 2)
  let rowSize := ((PolyBounded.const 4).mul rows.polyBounded_length).add (PolyBounded.const 5)
  let saved := Blockers.prepare_poly.comp ((fst G C).snd'.prod rows)
  let upper := rowSize.add saved.polyBounded_length
  have loop := iterateWith (step := tick) (fst G C) fuel Refutation.initial_poly
    tick_poly upper (fun q i _ => iterations_bits q i)
  exact (Closure.shortTest_poly.comp rows).ite rows (((fst St K).fst').comp loop)

def tryClosure (p : Latent.Frame) : Option Bool :=
  Exchange.binaryAnswer (p.1.1,execute ((p.1.1,p.2),p.1.2.map demand))

def solve (s : Scope) : Option Bool :=
  let p := Exchange.attach (Latent.openFrame s)
  (tryClosure p).orElse (fun _ => Exchange.finish p)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

theorem previous_availability (p : Latent.Frame) (hit : (Refutation.tryClosure p).isSome = true) :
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

private theorem preserves_choice {a b backup : Option Bool}
    (extend : a.isSome = true → b.isSome = true)
    (seen : (a.orElse fun _ => backup).isSome = true) :
    (b.orElse fun _ => backup).isSome = true := by
  cases a <;> cases b <;> cases backup <;> simp_all

private theorem previous_solve_available (s : Scope) (seen : (Refutation.solve s).isSome = true) :
    (solve s).isSome = true := by
  unfold solve Refutation.solve at *
  exact preserves_choice (previous_availability _) seen

private theorem previous_attempt_available (q : Bool × Setup)
    (seen : (Refutation.attempt q).isSome = true) : (attempt q).isSome = true := by
  by_cases closed : q.1 = true
  · simp [attempt,closed]
  · simp only [attempt,Refutation.attempt,closed] at seen ⊢
    exact previous_solve_available _ seen

theorem preserves_previous_answer {f : CNF Nat} {ans : Bool}
    (prior : Refutation.run f = some ans) : run f = some ans := by
  have known : (Refutation.run f).isSome = true := by simp [prior]
  have now : (run f).isSome = true := by
    unfold run Refutation.run at *
    exact preserves_choice (previous_attempt_available _) known
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp now
  have same : answer = ans :=
    Bool.eq_iff_iff.mpr ((run_exact found).trans (Refutation.run_exact prior).symm)
  exact found.trans (congrArg some same)

theorem tryClosure_poly : ComputableInPolyTime tryClosure Frame Result := by
  let raw := fst Frames O
  let o := snd Frames O
  let input := (map Semantic.demand_poly).comp raw.snd'
  let reduced := execute_poly.comp ((raw.fst'.prod o).prod input)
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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized
