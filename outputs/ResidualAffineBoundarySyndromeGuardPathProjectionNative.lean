import ResidualAffineBoundarySyndromeGuardPathProjectionRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseLearning (pin pin_poly)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire bySet clash guards bySet_poly clash_poly guards_poly valid decoded valid_poly decoded_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial (closure closure_sat closure_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Ws := encList (encPair (encOption L) (encPair N N))
private abbrev Ns := encList N
private abbrev Scopes := encList Ns
private abbrev Wc := encPair Ws C
private abbrev Wr := encPair Ws R
private abbrev Q := encPair G C
private abbrev O := encOption C
private abbrev Reply := encOption B

private theorem prepend_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List (List α) => p.1.flatMap fun l => p.2.map (l :: ·))
      (encPair (encList enc) (encList (encList enc))) (encList (encList enc)) := by
  let row := encList enc
  let rows := encList row
  let argument := encPair row rows
  let one := encPair argument enc
  let appendOne := cons' ((fst one row).snd') (snd one row)
  let each := mapWithInput (f := fun (p : (List α × List (List α)) × α) r => p.2 :: r)
    (fst argument enc).snd' appendOne
  exact flatMapWithInput (f := fun (p : List α × List (List α)) l => p.2.map (l :: ·))
    (fst row rows) each

private theorem choices_poly (cap : Nat) : ComputableInPolyTime (choices cap) C C := by
  induction cap with
  | zero =>
    exact ((listIsEmpty' R).ite (const ([[]] : CNF Nat)) (const [])).of_enc_eq (fun _ => rfl)
  | succ n ih =>
    let head := headD (encA := R) (encL := C) []
    let rest := ih.comp (listTail R)
    let more := (prepend_poly L).comp (head.prod rest)
    exact ((listIsEmpty' R).ite (const ([[]] : CNF Nat)) more).of_enc_eq (fun _ => rfl)

private theorem available_poly :
    ComputableInPolyTime (fun p : List Wire × Clause Nat => available p.1 p.2) Wr R := by
  let ctx := fst Wr L
  exact filterWithInput (test := fun (p : List Wire × Clause Nat) l => !p.2.contains l)
    (guards_poly.comp (fst Ws R)) (bool_not.comp (contains ctx.snd' (snd Wr L)))

attribute [local irreducible] available bySet clash in
private theorem testDrop_poly :
    ComputableInPolyTime (fun p : List Wire × Clause Nat => testDrop p.1 p.2) Wr (encOption R) := by
  let reach := clash_poly.comp (bySet_poly.comp ((fst Ws R).prod available_poly))
  exact (reach.ite ((optionSome R).comp available_poly) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList choices testDrop in
theorem search_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Wire × CNF Nat => search cap p.1 p.2) Wc (encOption R) := by
  unfold search
  let ctx := fst Wc R
  have inspect : ComputableInPolyTime (fun p : (List Wire × CNF Nat) × Clause Nat => testDrop p.1.1 p.2)
      (encPair Wc R) (encOption R) := testDrop_poly.comp (ctx.fst'.prod (snd Wc R))
  exact findSome_poly ((choices_poly cap).comp (snd Ws C)) inspect

private theorem withoutLabel_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => withoutLabel p.1 p.2) (encPair R L) R := by
  let argument := encPair R L
  exact filterWithInput (test := fun (p : Clause Nat × Literal Nat) l => l != p.2)
    (fst R L) (bool_not.comp (beq (snd argument L) (fst argument L).snd'))

attribute [local irreducible] withoutLabel bySet clash in
private theorem trimStep_poly :
    ComputableInPolyTime (fun p : (List Wire × Clause Nat) × Literal Nat => trimStep p.1.1 p.1.2 p.2)
      (encPair Wr L) R := by
  let ctx := fst Wr L
  let smaller := withoutLabel_poly.comp (ctx.snd'.prod (snd Wr L))
  let yes := clash_poly.comp (bySet_poly.comp (ctx.fst'.prod smaller))
  exact (yes.ite smaller ctx.snd').of_enc_eq (fun _ => rfl)

theorem minimize_poly :
    ComputableInPolyTime (fun p : List Wire × Clause Nat => minimize p.1 p.2) Wr R := by
  exact foldlWith_of_bounded_growth (step := trimStep) (fst Ws R) (snd Ws R) (snd Ws R)
    trimStep_poly (growth := fun _ => 0) (PolyBounded.const 0)
    (fun p r l _ => by simpa only [Nat.add_zero] using length_encList_sublist L (trimStep_sublist p.1 r l))

attribute [local irreducible] search minimize in
private theorem collect_poly (cap fuel : Nat) :
    ComputableInPolyTime (fun p : List Wire × CNF Nat => collect cap fuel p.1 p.2) Wc O := by
  let current := (optionSome C).comp (snd Ws C)
  let query := search_poly cap
  induction fuel with
  | zero =>
    exact ((optionIsSome query).ite (const none) current).of_enc_eq (fun p => by
      rcases p with ⟨ws,known⟩
      rw [collect]
      cases search cap ws known <;> rfl)
  | succ n ih =>
    let ctx := fst Wc R
    let row := minimize_poly.comp (ctx.fst'.prod (snd Wc R))
    let rest := ih.comp (ctx.fst'.prod (cons' row ctx.snd'))
    let code := optionElimWithInput
      (body := fun (p : List Wire × CNF Nat) r => collect cap n p.1 (minimize p.1 r :: p.2)) query current rest
    exact code.of_enc_eq (fun p => by
      rcases p with ⟨ws,known⟩
      rw [collect]
      cases search cap ws known <;> rfl)

theorem summarize_poly (cap : Nat) : ComputableInPolyTime (summarize cap) Ws O :=
  (collect_poly cap cap).comp (id'.prod (const []))

attribute [local irreducible] valid decoded summarize in
theorem project_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Nat × CNF Nat => project cap p.1 p.2) (encPair Ns C) O :=
  (valid_poly.ite ((summarize_poly cap).comp decoded_poly) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] XORSAT.solve pin in
theorem solveProjected_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State => solveProjected cap p.1 p.2) Q B := by
  let rows := snd G C
  let frame := fst G C
  let nil := (listIsEmpty' R).comp rows
  let finish := XORSAT.computableInPolyTime_solve.comp frame
  induction cap with
  | zero => exact (nil.ite finish (const false)).of_enc_eq (fun _ => rfl)
  | succ n ih =>
    let ctx := fst Q L
    let newFrame := cons' (pin_poly.comp (snd Q L)) ctx.fst'
    let step := ih.comp (newFrame.prod ((listTail R).comp ctx.snd'))
    let one := (headD (encA := R) (encL := C) []).comp rows
    let any := anyWithInput (test := fun (p : State) l => solveProjected n (pin l :: p.1) p.2.tail) one step
    exact (nil.ite finish any).of_enc_eq (fun _ => rfl)

attribute [local irreducible] project solveProjected in
theorem solveAt_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × List Nat => solveAt cap p.1 p.2) (encPair Q Ns) Reply := by
  let q := fst Q Ns
  let names := listAppend' (snd Q Ns) (AffineRows.labels_poly.comp q.fst')
  let reduce := (project_poly cap).comp (names.prod q.snd')
  let ctx := fst (encPair Q Ns) C
  exact optionMapWithInput (f := fun (p : State × List Nat) g => solveProjected cap p.1.1 g)
    reduce ((solveProjected_poly cap).comp (ctx.fst'.fst'.prod (snd (encPair Q Ns) C)))

def scopes : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, vars =>
    let shorter := scopes n vars
    [] :: vars.flatMap fun v => shorter.map (v :: ·)

theorem scopes_complete {width : Nat} {vars ns : List Nat} (few : ns.length ≤ width)
    (present : ns ⊆ vars) : ns ∈ scopes width vars := by
  induction width generalizing ns with
  | zero =>
    have empty : ns = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero few)
    subst ns
    simp [scopes]
  | succ n ih =>
    cases ns with
    | nil => exact List.mem_cons_self
    | cons v vs =>
      have hv : v ∈ vars := present List.mem_cons_self
      have hs := ih (by simpa using few) (fun _ h => present (List.mem_cons_of_mem _ h))
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨vs,hs,rfl⟩⟩)

theorem scopes_poly (width : Nat) : ComputableInPolyTime (scopes width) Ns Scopes := by
  induction width with
  | zero => exact const [[]]
  | succ n ih =>
    let larger := (prepend_poly N).comp (id'.prod ih)
    exact (cons' (const []) larger).of_enc_eq (fun _ => rfl)

def attempt (width cap : Nat) (q : State) : Option Bool :=
  (scopes width q.2.distinctVars).findSome? (solveAt cap q)

theorem attempt_exact {width cap : Nat} {q : State} {b : Bool} (found : attempt width cap q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨ns,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact solveAt_exact hit

theorem attempt_discovers {width cap : Nat} {q : State} {ns : List Nat}
    (few : ns.length ≤ width) (present : ns ⊆ q.2.distinctVars) {g : CNF Nat}
    (found : project cap (visible q.1 ns) q.2 = some g) : (attempt width cap q).isSome = true := by
  cases h : attempt width cap q with
  | some b => rfl
  | none =>
    have miss := List.findSome?_eq_none_iff.mp h ns (scopes_complete few present)
    simp [solveAt,found] at miss

theorem attempt_poly (width cap : Nat) : ComputableInPolyTime (attempt width cap) Q Reply :=
  findSome_poly ((scopes_poly width).comp ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)))
    (solveAt_poly cap)

def afterClosure (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap (closure f)).orElse fun _ => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.solveCNF fallback f

def solveCNF (width cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt width cap ([],f)).orElse fun _ => afterClosure width cap fallback f

private theorem afterClosure_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : afterClosure width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold afterClosure at found
  cases h : attempt width cap (closure f) with
  | none => exact CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.solveCNF_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    exact same ▸ ((attempt_exact h).trans (closure_sat f))

theorem solveCNF_exact {width cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF width cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveCNF at found
  cases h : attempt width cap ([],f) with
  | none => exact afterClosure_exact (by simpa only [h,Option.orElse_none] using found)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using found
    have sat : Satisfiable ([],f) ↔ f.Satisfiable := by simp [Satisfiable,AffineSystem.Holds,CNF.Satisfiable]
    exact same ▸ ((attempt_exact h).trans sat)

attribute [local irreducible] attempt CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.closure CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.solveCNF in
theorem solveCNF_poly (width cap fallback : Nat) : ComputableInPolyTime (solveCNF width cap fallback) C Reply := by
  have last : ComputableInPolyTime (afterClosure width cap fallback) C Reply :=
    orElse_poly ((attempt_poly width cap).comp closure_poly) (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.solveCNF_poly fallback)
  exact orElse_poly ((attempt_poly width cap).comp ((const []).prod id')) last

end CanonicalResidual.PhaseJoin.GuardPathProjection
