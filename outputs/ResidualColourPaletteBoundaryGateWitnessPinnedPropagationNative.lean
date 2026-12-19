import ResidualColourPaletteBoundaryGateWitnessPinnedPropagationLoop
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly orElse_sound)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev OC := encPair O C
private abbrev G := encPair C O
private abbrev GC := encPair G C
private abbrev A := encPair L L
private abbrev E := encPair A R
private abbrev K := encList E
private abbrev P := encPair E E
private abbrev MP := encOption P
private abbrev Test := encPair OC L
private abbrev Sweep := encPair OC R
private abbrev S := encPair B R
private abbrev Tag := encPair L S
private abbrev Tags := encList Tag
private abbrev Q := encPair O (encPair Tags K)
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

theorem visible_poly : ComputableInPolyTime visible (encPair R C) C := by
  let env := encPair R C
  let f := Dominance.narrowRow_poly.comp ((fst env R).fst'.prod (snd env R))
  exact mapWithInput (f := fun (p : Clause Nat × CNF Nat) r => narrowRow (p.1,r)) (snd R C) f

private theorem oneList_eq (r : Clause Nat) :
    (one r).toList = if r.length = 1 then r else [] := by
  rcases r with _ | ⟨t,_ | ⟨u,rest⟩⟩ <;> simp [one]

private theorem units_list (rs : CNF Nat) :
    units rs = rs.flatMap fun r => (one r).toList := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change List.filterMap one rs = _ at ih
    cases h : one r <;> simp [units,h,ih]

theorem units_poly : ComputableInPolyTime units C R := by
  let oneRow := beq (length_list L) (const (encOut := U) 1)
  have copy : ComputableInPolyTime (fun r : Clause Nat => (one r).toList) R R := by
    apply (oneRow.ite id' (const ([] : Clause Nat))).of_enc_eq
    intro r
    simp [oneList_eq]
  exact (flatMapWithInput (f := fun (_ : CNF Nat) r => (one r).toList) id' (copy.comp (snd C R))).of_enc_eq
    (fun rs => by rw [units_list])

theorem seed_poly : ComputableInPolyTime seed Test R := by
  let ctx := fst Test L
  let vals := Blockers.alphabet_poly.comp (fst OC L).snd'
  let pin := cons' ctx.snd' (const ([] : Clause Nat))
  let fits := Exchange.fits_poly.comp ((ctx.fst'.fst'.prod pin).prod (snd Test L))
  exact filterWithInput (test := fun (q : Query) t => Exchange.fits ((q.1.1,[q.2]),t)) vals fits

theorem sweep_poly : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Clause Nat => sweep p.1 p.2)
    Sweep R := by
  let env := encPair Sweep C
  let pool := (fst Sweep C).snd'
  let rows := snd Sweep C
  let visible := visible_poly.comp ((snd OC R).prod (fst OC R).snd')
  let stopped := contains rows (const ([] : Clause Nat))
  let ctx := fst env L
  let forced := units_poly.comp ctx.snd'
  let test := Exchange.fits_poly.comp ((ctx.fst'.fst'.fst'.prod forced).prod (snd env L))
  let reduced := filterWithInput (test := fun (p : ((Oracle × CNF Nat) × Clause Nat) × CNF Nat) t =>
    Exchange.fits ((p.1.1.1,units p.2),t)) pool test
  exact (stopped.ite pool reduced).comp (id'.prod visible)

theorem close_poly : ComputableInPolyTime close Test R := by
  let params := fst OC L
  let orig := params.snd'
  let fuel := Closure.alphabetCount_poly.comp orig
  let upper := (Blockers.alphabet_poly.comp orig).polyBounded_length
  exact iterateWith (step := sweep) params fuel seed_poly sweep_poly upper (fun q i _ =>
    length_encList_sublist L ((iterate_sublist q.1 (seed q) i).trans List.filter_sublist))

theorem inspect_poly : ComputableInPolyTime inspect Test S := by
  let v := visible_poly.comp (close_poly.prod (fst OC L).snd')
  let check := (contains (id' (encIn := C)) (const ([] : Clause Nat))).prod units_poly
  exact check.comp v

theorem reports_poly : ComputableInPolyTime reports OC Tags := by
  let pick := snd OC L
  let check := pick.prod inspect_poly
  exact mapWithInput (f := fun (q : Oracle × CNF Nat) l => (l,inspect (q,l)))
    (Blockers.alphabet_poly.comp (snd O C)) check

theorem dead_poly : ComputableInPolyTime dead Tags R := by
  let sub := filterWithInput (test := fun (_ : Reports) e => e.2.1) id' (snd Tags Tag).snd'.fst'
  exact (map (fst L S)).comp sub

theorem keepIfLive_poly : ComputableInPolyTime keepIfLive (encPair Tags R) R := by
  let env := encPair R R
  let gone := (fst env L).fst'
  let test := bool_not.comp (contains gone (snd env L))
  let retain := filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => !p.1.contains l)
    (snd R R) test
  exact retain.comp ((dead_poly.comp (fst Tags R)).prod (snd Tags R))

theorem prune_poly : ComputableInPolyTime prune (encPair Tags C) C := by
  let rows := snd Tags C
  let live := keepIfLive_poly.comp ((fst Tags C).prod (Blockers.alphabet_poly.comp rows))
  exact visible_poly.comp (live.prod rows)

theorem forces_poly : ComputableInPolyTime (fun q : Reports × Literal Nat × Literal Nat => forces q.1 q.2.1 q.2.2)
    (encPair Tags A) B := by
  let p := fst (encPair Tags A) Tag
  let profile := snd (encPair Tags A) Tag
  let name := beq profile.fst' p.snd'.fst'
  let forced := contains profile.snd'.snd' p.snd'.snd'
  have test : ComputableInPolyTime (fun q : (Reports × Literal Nat × Literal Nat) × (Literal Nat × Report) =>
      (q.2.1 == q.1.2.1) && q.2.2.2.contains q.1.2.2) (encPair (encPair Tags A) Tag) B :=
    (bool_and' name forced).of_enc_eq (fun _ => rfl)
  exact anyWithInput (test := fun (q : Reports × Literal Nat × Literal Nat) e =>
    (e.1 == q.2.1) && e.2.2.contains q.2.2) (fst Tags A) test

private theorem scans_poly : ComputableInPolyTime (fun q : (Oracle × Literal Nat) × Clause Nat =>
    q.2.all fun t => conflict (q.1.1,q.1.2,t)) (encPair (encPair O L) R) B := by
  let env := encPair (encPair O L) R
  let ctx := fst env L
  let test := Generated.conflict_poly.comp (ctx.fst'.fst'.prod (ctx.fst'.snd'.prod (snd env L)))
  exact allWithInput (test := fun (q : (Oracle × Literal Nat) × Clause Nat) t =>
    conflict (q.1.1,q.1.2,t)) (snd (encPair O L) R) test

theorem aligned_poly : ComputableInPolyTime (fun q : Oracle × Move => aligned q.1 q.2)
    (encPair O P) B := by
  let o := fst O P
  let a := (snd O P).fst'
  let c := (snd O P).snd'
  let x := a.fst'.snd'
  let u := c.fst'.snd'
  let old := x.prod u
  let left := Synchronized.without_poly.comp (a.snd'.prod old)
  let right := Synchronized.without_poly.comp (c.snd'.prod old)
  let leftScan := scans_poly.comp ((o.prod u).prod left)
  let rightScan := scans_poly.comp ((o.prod x).prod right)
  exact (bool_and' leftScan rightScan).of_enc_eq (fun _ => rfl)

theorem gate_poly : ComputableInPolyTime (fun q : (Oracle × Reports) × Move => gate q.1 q.2)
    (encPair (encPair O Tags) P) B := by
  let env := fst (encPair O Tags) P
  let o := env.fst'
  let a := (snd (encPair O Tags) P).fst'
  let c := (snd (encPair O Tags) P).snd'
  let x := a.fst'.snd'
  let y := a.fst'.fst'
  let u := c.fst'.snd'
  let w := c.fst'.fst'
  let uNew := bool_not.comp (beq u x)
  let wNew := bool_not.comp (beq w x)
  let member := contains a.snd' u
  let fit := bool_not.comp (Generated.conflict_poly.comp (o.prod (y.prod w)))
  let forced := forces_poly.comp (env.snd'.prod (x.prod u))
  let both := aligned_poly.comp (o.prod (snd (encPair O Tags) P))
  let first := bool_and' (bool_and' (bool_and' uNew wNew) member) fit
  exact (bool_and' (bool_and' first forced) both).of_enc_eq (fun _ => rfl)

theorem forLeft_poly : ComputableInPolyTime forLeft (encPair Q E) MP := by
  let env := encPair Q E
  let ctx := fst env E
  let right := snd env E
  let output := ctx.snd'.prod right
  let read := ctx.fst'.fst'.prod ctx.fst'.snd'.fst'
  let cond := gate_poly.comp (read.prod output)
  have offer : ComputableInPolyTime (fun p : (Search × Record) × Record =>
      if gate (p.1.1.1,p.1.1.2.1) (p.1.2,p.2) then some (p.1.2,p.2) else none) (encPair env E) MP :=
    (cond.ite ((optionSome P).comp output) (const none)).of_enc_eq (fun _ => rfl)
  exact findSome_poly (fst Q E).snd'.snd' offer

theorem choose_poly : ComputableInPolyTime choose Q MP :=
  findSome_poly (snd O (encPair Tags K)).snd' forLeft_poly

theorem stage_poly : ComputableInPolyTime (fun q : Background × Book × CNF Nat => stage q.1 q.2)
    StageInput C := by
  let args := encPair StageInput C
  let input := fst StageInput C
  let prior := snd StageInput C
  let rows := input.snd'.snd'
  let saved := encPair args Tags
  let base := fst args Tags
  let bank := snd args Tags
  let makeBank := reports_poly.comp (input.fst'.snd'.prod rows)
  let gone := dead_poly.comp bank
  let noneGone := beq gone (const ([] : Clause Nat))
  let after := prune_poly.comp (bank.prod base.fst'.snd'.snd')
  let piv := choose_poly.comp (base.fst'.fst'.snd'.prod (bank.prod base.fst'.snd'.fst'))
  let data := fst saved P
  let x := (snd saved P).fst'.fst'.snd'
  let cut := TwoWay.cut_poly.comp (data.fst'.fst'.snd'.snd'.prod x)
  have branch : ComputableInPolyTime
      (fun p : (((Background × Book × CNF Nat) × CNF Nat) × Reports) × Move =>
        TwoWay.cut p.1.1.1.2.2 p.2.1.1.2) (encPair saved P) C :=
    cut.of_enc_eq (fun _ => rfl)
  let high := optionElimWithInput
    (body := fun (q : ((Background × Book × CNF Nat) × CNF Nat) × Reports) p =>
      TwoWay.cut q.1.1.2.2 p.1.1.2) piv base.snd' branch
  have guard : ComputableInPolyTime (fun p : ((Background × Book × CNF Nat) × CNF Nat) × Reports =>
      (dead p.2).isEmpty) saved B :=
    noneGone.of_enc_eq (fun p => by
      change B (dead p.2).isEmpty = B (dead p.2 == [])
      cases dead p.2 <;> rfl)
  let deeper := (guard.ite high after).comp (id'.prod makeBank)
  let program := ((beq prior rows).ite deeper prior).comp (id'.prod Synchronized.stage_poly)
  apply program.of_enc_eq
  intro q
  let bank := reports (q.1.2,q.2.2)
  by_cases previous : Synchronized.stage q.1 q.2 = q.2.2
  · by_cases h : dead bank = []
    · cases p : choose (q.1.2,bank,q.2.1) <;> simp [stage,Function.comp_apply,bank,previous,h,p]
    · simp [stage,Function.comp_apply,bank,previous,h]
  · simp [stage,Function.comp_apply,previous]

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

theorem previous_availability (p : Latent.Frame) (hit : (Synchronized.tryClosure p).isSome = true) :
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

private theorem previous_solve_available (s : Scope) (seen : (Synchronized.solve s).isSome = true) :
    (solve s).isSome = true := by
  unfold solve Synchronized.solve at *
  exact preserves_choice (previous_availability _) seen

private theorem previous_attempt_available (q : Bool × Setup)
    (seen : (Synchronized.attempt q).isSome = true) : (attempt q).isSome = true := by
  by_cases closed : q.1 = true
  · simp [attempt,closed]
  · simp only [attempt,Synchronized.attempt,closed] at seen ⊢
    exact previous_solve_available _ seen

theorem preserves_previous_answer {f : CNF Nat} {ans : Bool}
    (prior : Synchronized.run f = some ans) : run f = some ans := by
  have known : (Synchronized.run f).isSome = true := by simp [prior]
  have now : (run f).isSome = true := by
    unfold run Synchronized.run at *
    exact preserves_choice (previous_attempt_available _) known
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp now
  have same : answer = ans :=
    Bool.eq_iff_iff.mpr ((run_exact found).trans (Synchronized.run_exact prior).symm)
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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned
