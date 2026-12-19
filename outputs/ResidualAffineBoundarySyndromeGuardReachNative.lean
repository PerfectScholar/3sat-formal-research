import ResidualAffineBoundarySyndromeGuardReachParser

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encOption L
private abbrev W := encPair V E
private abbrev Ws := encList W
private abbrev O := encOption C
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev A := encOption N
private abbrev Reply := encOption B

private theorem edgeRow_poly : ComputableInPolyTime edgeRow E R :=
  cons' ((fst N N).prod (const (encOut := B) false))
    (cons' ((snd N N).prod (const (encOut := B) true)) (const []))

theorem frame_poly : ComputableInPolyTime frame Es C :=
  cons' (const [(0,true)]) (cons' (const [(1,false)]) (map edgeRow_poly))

theorem clash_poly : ComputableInPolyTime clash Es B :=
  GuardImplicationTable.build_poly.fst'.comp frame_poly

private theorem without_poly :
    ComputableInPolyTime (fun p : List Wire × Literal Nat => without p.1 p.2) (encPair Ws L) Es := by
  let a := encPair Ws L
  let wire := snd a W
  let guard := (optionSome L).comp (fst a W).snd'
  have keep : ComputableInPolyTime (fun p : List Wire × Literal Nat => p.1.filter (fun w => !(w.1 == some p.2)))
      a Ws := filterWithInput
    (test := fun (p : List Wire × Literal Nat) (w : Wire) => !(w.1 == some p.2)) (fst Ws L)
    (bool_not.comp (beq wire.fst' guard))
  exact (map (snd V E)).comp keep

private theorem optionList_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime Option.toList (encOption enc) (encList enc) := by
  let input := encOption enc
  let code := optionElimWithInput (body := fun (_ : Option α) l => [l]) (id' (encIn := input)) (const [])
    (cons' (snd input enc) (const []))
  exact code.of_enc_eq (fun p => by cases p <;> rfl)

theorem guards_poly : ComputableInPolyTime guards Ws R :=
  (AutarkyProfile.dedup_poly L).comp (flatMapWithInput (f := fun (_ : List Wire) (w : Wire) => w.1.toList) id'
    ((optionList_poly L).comp (snd Ws W).fst'))

attribute [local irreducible] clash without in
theorem mandatory_poly : ComputableInPolyTime mandatory Ws R :=
  filterWithInput (test := fun (ws : List Wire) l => !clash (without ws l)) guards_poly
    (bool_not.comp (clash_poly.comp without_poly))

theorem bySet_poly :
    ComputableInPolyTime (fun p : List Wire × Clause Nat => bySet p.1 p.2) (encPair Ws R) Es := by
  let a := encPair Ws R
  let row := (fst a W).snd'
  let wire := snd a W
  let tag := wire.fst'
  let ctx := fst (encPair a W) L
  have test : ComputableInPolyTime (fun p : (List Wire × Clause Nat) × Wire => on p.1.2.contains p.2.1)
      (encPair a W) B := by
    exact optionElimWithInput (body := fun (p : (List Wire × Clause Nat) × Wire) l => p.1.2.contains l)
      tag (const true) (contains ctx.fst'.snd' (snd (encPair a W) L))
  let items := filterWithInput (test := fun (p : List Wire × Clause Nat) (w : Wire) => on p.2.contains w.1) (fst Ws R) test
  exact (map (snd V E)).comp items

attribute [local irreducible] clash mandatory bySet in
theorem summary_poly : ComputableInPolyTime summary Ws O := by
  have gather := id'.prod mandatory_poly
  let a := encPair Ws R
  let one := (optionSome C).comp (cons' (snd Ws R) (const []))
  let verified := clash_poly.comp bySet_poly
  let attempt := (verified.ite one (const none)).comp gather
  have all := clash_poly.comp (map (snd V E))
  exact (all.ite attempt (const (some []))).of_enc_eq
    (fun _ => by simp only [summary,full,Function.comp_apply]; rfl)

private theorem tagEdge_poly : ComputableInPolyTime tagEdge E E :=
  (binary_add' (fst N N) (const 2)).prod (binary_add' (snd N N) (const 2))

theorem box_poly : ComputableInPolyTime box R (encOption E) := by
  let count := length_list L
  let l := headD (encA := L) (encL := R) (0,false)
  let idAt := binary_add' l.fst' (const 2)
  let first := (optionSome E).comp ((const 0).prod idAt)
  let last := (optionSome E).comp (idAt.prod (const 1))
  let one := l.snd'.ite first last
  let other := optionMapWithInput (f := fun (_ : Clause Nat) e => tagEdge e)
    ImplicationDiscovery.identify_poly (tagEdge_poly.comp (snd R E))
  apply ((decide_eq' count (const 0)).ite (const (some (0,1))) ((decide_eq' count (const 1)).ite one other)).of_enc_eq
  intro c
  rcases c with _ | ⟨⟨j,b⟩,_ | ⟨r,rs⟩⟩
  · rfl
  · cases b <;> rfl
  · rfl

private theorem split_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => (exterior p.1 p.2,interior p.1 p.2))
    (encPair Ns R) (encPair R R) := by
  let ctx := fst (encPair Ns R) L
  let literal := snd (encPair Ns R) L
  let yes := contains ctx.fst' literal.fst'
  let ls := snd Ns R
  let out := filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1) ls yes
  let inside := filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => !p.1.contains l.1)
    ls (bool_not.comp yes)
  exact out.prod inside

attribute [local irreducible] box in
theorem emit_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => emit p.1 p.2)
    (encPair R R) (encOption W) := by
  let c := fst R R
  let few := unary_le' ((length_list L).comp c) (const 1)
  let h := fst (encPair R R) E
  let payload := box_poly.comp (snd R R)
  let lifted := optionMapWithInput (f := fun (p : Clause Nat × Clause Nat) e => (p.1.head?,e))
    payload ((listHead?WithInput h.fst').prod (snd (encPair R R) E))
  exact (few.ite lifted (const none)).of_enc_eq (fun _ => by simp only [emit,Function.comp_apply,decide_eq_true_eq])

theorem parse_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => parse p.1 p.2)
    (encPair Ns R) (encOption W) := emit_poly.comp split_poly

attribute [local irreducible] parse in
theorem valid_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => valid p.1 p.2) (encPair Ns C) B := by
  let ctx := fst (encPair Ns C) R
  let c := snd (encPair Ns C) R
  exact allWithInput (test := fun (p : List Nat × CNF Nat) r => (parse p.1 r).isSome)
    (snd Ns C) (optionIsSome (parse_poly.comp (ctx.fst'.prod c)))

attribute [local irreducible] parse in
theorem decoded_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => decoded p.1 p.2)
    (encPair Ns C) Ws := by
  let ctx := fst (encPair Ns C) R
  let c := snd (encPair Ns C) R
  exact flatMapWithInput (f := fun (p : List Nat × CNF Nat) r => (parse p.1 r).toList)
    (snd Ns C) ((optionList_poly W).comp (parse_poly.comp (ctx.fst'.prod c)))

attribute [local irreducible] valid summary decoded in
theorem project_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => project p.1 p.2)
    (encPair Ns C) O := by
  exact (valid_poly.ite (summary_poly.comp decoded_poly) (const none)).of_enc_eq
    (fun _ => by simp only [project,Function.comp_apply])

theorem names_poly : ComputableInPolyTime (fun p : Equations × Option Nat => names p.1 p.2) (encPair G A) Ns :=
  listAppend' ((optionList_poly N).comp (snd G A)) (AffineRows.labels_poly.comp (fst G A))

attribute [local irreducible] names project finishOne in
theorem solveAt_poly : ComputableInPolyTime (fun p : State × Option Nat => solveAt p.1 p.2)
    (encPair Q A) Reply := by
  let q := fst Q A
  let ctx := fst (encPair Q A) C
  let visible := names_poly.comp (q.fst'.prod (snd Q A))
  let chosen := project_poly.comp (visible.prod q.snd')
  have run := optionElimWithInput (body := fun (p : State × Option Nat) g => finishOne (p.1.1,g))
    chosen (const none) (finishOne_poly.comp (ctx.fst'.fst'.prod (snd (encPair Q A) C)))
  apply run.of_enc_eq
  intro p
  change Reply ((project (names p.1.1 p.2) p.1.2).bind (fun f => finishOne (p.1.1,f))) =
    Reply ((project (names p.1.1 p.2) p.1.2).elim none (fun f => finishOne (p.1.1,f)))
  cases project (names p.1.1 p.2) p.1.2 <;> rfl

theorem candidates_poly : ComputableInPolyTime candidates C (encList A) :=
  cons' (const none) ((map (optionSome N)).comp (CNF.computableInPolyTime_distinctVars N))

theorem attempt_poly : ComputableInPolyTime attempt Q Reply :=
  findSome_poly (candidates_poly.comp (snd G C)) solveAt_poly

def first (cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (closure f)).orElse fun _ => Fusion.solveCNF cap f

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt ([],f)).orElse fun _ => first cap f

private theorem first_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : first cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold first at found
  cases h : attempt (closure f) with
  | none => exact Fusion.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    exact same ▸ ((attempt_exact h).trans (closure_sat f))

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF at found
  cases h : attempt ([],f) with
  | none => exact first_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    have sat : Satisfiable ([],f) ↔ f.Satisfiable := by simp [Satisfiable,AffineSystem.Holds,CNF.Satisfiable]
    exact same ▸ ((attempt_exact h).trans sat)

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : Fusion.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  cases got : solveCNF cap f with
  | none =>
    have unavailable := got
    unfold solveCNF first at unavailable
    cases h : attempt ([],f) <;> cases j : attempt (closure f) <;> simp [h,j,prior] at unavailable
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((solveCNF_exact got).trans (Fusion.solveCNF_exact prior).symm)
    exact congrArg some same

attribute [local irreducible] attempt closure Fusion.solveCNF in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C Reply := by
  have withClosure : ComputableInPolyTime (first cap) C Reply :=
    orElse_poly (attempt_poly.comp closure_poly) (Fusion.solveCNF_poly cap)
  exact orElse_poly (attempt_poly.comp ((const []).prod id')) withClosure

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
