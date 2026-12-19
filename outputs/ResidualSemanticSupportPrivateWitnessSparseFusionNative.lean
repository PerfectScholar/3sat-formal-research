import ResidualSemanticSupportPrivateWitnessSparseFusion

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Join (Factor Board encNames encFactor encBoard)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Q := encNames
private abbrev Both := encPair Q Q
private abbrev S := encList Both
private abbrev F := encFactor
private abbrev B := encBoard
private abbrev P := encPair F F
private abbrev E := encPair B P
private abbrev O := encOption B
private abbrev C := encCNF

theorem restrict_poly : ComputableInPolyTime (fun p : Names × Names => restrict p.1 p.2) Both Q :=
  filterWithInput (test := fun (p : Names × Names) v => p.2.contains v) (fst Q Q)
    (contains (fst Both N).snd' (snd Both N))

theorem shared_poly : ComputableInPolyTime (fun p : Pair => shared p.1 p.2) P Q :=
  restrict_poly.comp (((AutarkyProfile.dedup_poly N).comp (fst F F).fst').prod (snd F F).fst')

attribute [local irreducible] restrict in
theorem fragments_poly : ComputableInPolyTime
    (fun p : (Names × Names) × Factor => fragments p.1.1 p.1.2 p.2) (encPair Both F) S := by
  let job := encPair Both F
  let q := encPair Both (encList Q)
  let ctx := fst q Q
  let row := snd q Q
  let stage := (fst Both F)
  let factor := snd Both F
  let own := restrict_poly.comp (stage.snd'.prod factor.fst')
  let inputs := (stage.fst'.prod own).prod factor.snd'
  let slot := (restrict_poly.comp (ctx.fst'.fst'.prod row)).prod
    (restrict_poly.comp (ctx.fst'.snd'.prod row))
  have cross := mapWithInput (f := fun (p : (Names × Names) × List Names) w =>
    (restrict p.1.1 w,restrict p.1.2 w)) (snd Both (encList Q)) slot
  unfold fragments
  exact ((AutarkyProfile.dedup_poly Both).comp cross).comp inputs

theorem stitch_poly : ComputableInPolyTime
    (fun p : (Names × Names) × Names × Names => stitch p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair Both Both) Q := by
  let ctx := fst (encPair Both Both) N
  let v := snd (encPair Both Both) N
  let owned := contains ctx.fst'.snd' v
  let left := contains ctx.snd'.fst' v
  let right := contains ctx.snd'.snd' v
  exact filterWithInput
    (test := fun (p : (Names × Names) × Names × Names) v =>
      if p.1.2.contains v then p.2.1.contains v else p.2.2.contains v)
    (fst Both Both).fst' (owned.ite left right)

attribute [local irreducible] stitch in
theorem combine_poly : ComputableInPolyTime
    (fun p : (Names × Names) × List Signature × List Signature => combine p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair Both (encPair S S)) (encList Q) := by
  let q := encPair Both (encPair S S)
  let link := encPair q Both
  let ctx := fst link Both
  let l := ctx.snd'
  let r := snd link Both
  let hits := filterWithInput
    (test := fun (p : ((Names × Names) × List Signature × List Signature) × Signature) r => r.1 == p.2.1)
    (fst q Both).snd'.snd' (beq r.fst' l.fst')
  let merge := stitch_poly.comp (ctx.fst'.fst'.prod (l.snd'.prod r.snd'))
  let emit := mapWithInput (f := fun (p : ((Names × Names) × List Signature × List Signature) × Signature)
      (r : Signature) => stitch p.1.1.1 p.1.1.2 p.2.2 r.2) hits merge
  unfold combine
  exact (AutarkyProfile.dedup_poly Q).comp (flatMapWithInput (snd Both (encPair S S)).fst' emit)

attribute [local irreducible] fragments combine shared in
theorem fuse_poly : ComputableInPolyTime (fun p : Names × Pair => fuse p.1 p.2)
    (encPair Q P) F := by
  let q := encPair Q P
  let exterior := fst Q P
  let pair := snd Q P
  let share := shared_poly.comp pair
  let zone := encPair q Q
  let ctx := fst q Q
  let fragmentArgs := (snd q Q).prod ctx.fst'
  let left := fragments_poly.comp (fragmentArgs.prod ctx.snd'.fst')
  let right := fragments_poly.comp (fragmentArgs.prod ctx.snd'.snd')
  let input := (ctx.fst'.prod ctx.snd'.fst'.fst').prod (left.prod right)
  let summarize := combine_poly.comp input
  unfold fuse
  exact exterior.prod (summarize.comp ((id' (encIn := q)).prod share))

theorem rest_poly : ComputableInPolyTime (fun p : Board × Pair => rest p.1 p.2) E B := by
  let sides := snd B P
  let left := Join.remainder_poly.comp ((fst B P).prod sides.fst')
  unfold rest
  exact Join.remainder_poly.comp (left.prod sides.snd')

attribute [local irreducible] rest in
theorem boundary_poly : ComputableInPolyTime (fun p : Board × Pair => boundary p.1 p.2) E Q := by
  let pair := snd B P
  let both := (AutarkyProfile.dedup_poly N).comp (listAppend' pair.fst'.fst' pair.snd'.fst')
  unfold boundary
  exact Join.common_poly.comp (both.prod rest_poly)

attribute [local irreducible] boundary rest fuse in
theorem replace_poly : ComputableInPolyTime (fun p : Board × Pair => replace p.1 p.2) E B := by
  let summary := fuse_poly.comp (boundary_poly.prod (snd B P))
  unfold replace
  exact cons' summary rest_poly

attribute [local irreducible] replace shared in
theorem offer_poly : ComputableInPolyTime (fun p : Board × Pair => offer p.1 p.2) E O := by
  let pair := snd B P
  let share := shared_poly.comp pair
  let skip := bool_or' (beq pair.fst' pair.snd') ((listIsEmpty' N).comp share)
  let after := snd E B
  let before := (fst E B).fst'
  let size := encoding_length B
  let cap := unary_le' (size.comp after) (size.comp before)
  let pass := cap.ite ((optionSome B).comp after) (const none)
  let body := pass.comp ((id' (encIn := E)).prod replace_poly)
  apply (skip.ite (const none) body).of_enc_eq
  intro p
  by_cases no : (p.2.1 == p.2.2 || (shared p.2.1 p.2.2).isEmpty) = true
  · simp [offer,no]
  · simp [offer,no]

attribute [local irreducible] Join.step offer in
theorem step_poly : ComputableInPolyTime step B O := by
  have fresh := findSome_poly Join.pairs_poly offer_poly
  have run := optionElimWithInput (body := fun (_ : Board) t => some t)
    Join.step_poly fresh ((optionSome B).comp (snd B B))
  apply run.of_enc_eq
  intro ts
  cases h : Join.step ts <;> simp [step,h]

attribute [local irreducible] step in
theorem advance_poly : ComputableInPolyTime advance B B := by
  have run := optionElimWithInput (body := fun (_ : Board) t => t) step_poly id' (snd B B)
  apply run.of_enc_eq
  intro ts
  change B ((step ts).getD ts) = B ((step ts).elim ts id)
  cases step ts <;> rfl

attribute [local irreducible] advance in
theorem run_poly : ComputableInPolyTime run B B := by
  let move (_ : Board) (t : Board) := advance t
  have next : ComputableInPolyTime (fun p : Board × Board => move p.1 p.2) (encPair B B) B :=
    advance_poly.comp (snd B B)
  have bound (ts : Board) (n : Nat) : (B ((advance^[n]) ts)).length ≤ (B ts).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_preserves _).2.trans ih
  unfold run
  exact iterateWith (step := move) id' (length_list F) id' next PolyBounded.self (fun ts n _ => bound ts n)

theorem solve_poly : ComputableInPolyTime solve B (encOption encBool) :=
  Join.finish_poly.comp run_poly

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solve (Join.fromCNF f) else some false

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff _).mp narrow
    have good := solve_exact (show solve (Join.fromCNF f) = some b from by simpa [raw,narrow] using hit)
    exact good.trans ((exists_congr (Join.from_cnf_exact width)).trans (and_iff_right width).symm)
  · rw [raw,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun h => Bool.noConfusion h,fun h => (narrow ((width_iff _).mpr h.1)).elim⟩

attribute [local irreducible] solve Join.fromCNF in
theorem raw_poly : ComputableInPolyTime raw C (encOption encBool) := by
  unfold raw
  exact width_poly.ite (solve_poly.comp Join.from_cnf_poly) (const (some false))

def attempt (s k : Nat) (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => Join.attempt s k f)

theorem attempt_exact {s k : Nat} {f : CNF Nat} {b : Bool} (known : attempt s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases fresh : raw f with
  | none => exact Join.attempt_exact (by simpa [attempt,fresh] using known)
  | some r => exact raw_exact (fresh.trans (by simpa [attempt,fresh] using known))

theorem attempt_preserves {s k : Nat} {f : CNF Nat} {b : Bool}
    (old : Join.attempt s k f = some b) : attempt s k f = some b := by
  cases fresh : raw f with
  | none => simp [attempt,fresh,old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact fresh).trans (Join.attempt_exact old).symm)
    simp [attempt,fresh,same]

attribute [local irreducible] Join.attempt raw in
theorem attempt_poly (s k : Nat) : ComputableInPolyTime (attempt s k) C (encOption encBool) := by
  let sure := (optionSome encBool).comp (snd C encBool)
  let flow := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    raw_poly (Join.attempt_poly s k) sure
  apply flow.of_enc_eq
  intro f
  cases h : raw f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse
