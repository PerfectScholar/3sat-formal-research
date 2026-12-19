import ResidualConditionalPartitionRectangular

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull (frame_pin)
open CanonicalResidual.OppositeBinaryBalance.Feedback (snapshot_exact)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice_exact)

set_option maxRecDepth 9000
set_option maxHeartbeats 3400000

def partialProjectAt (p : Query × Nat) : Option Residual :=
  (Recovery.recoverAt p).map fun s => completedImages s (Rectangular.shared s) p.1.2

theorem partialProjectAt_complete (p : Query × Nat) :
    (partialProjectAt p).isSome = (Recovery.recoverAt p).isSome := by simp [partialProjectAt]

theorem partialProjectAt_exact {p : Query × Nat} {out : Residual}
    (hit : partialProjectAt p = some out) :
    Satisfiable out ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  unfold partialProjectAt at hit
  obtain ⟨s,recovered,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [completedImages_exact (Rectangular.shared_partial s)]
  obtain ⟨_,phases⟩ := Recovery.recoverAt_models recovered
  constructor
  · rintro ⟨a,⟨b,on⟩,valid⟩
    exact ⟨a,(frame_pin ((phases b a).mpr on)).2,valid⟩
  · rintro ⟨a,model⟩
    let b := a p.2
    have focused := (slice_exact p.1 p.2 b a).mpr ⟨model,rfl⟩
    have atBoard := ((snapshot_exact _ a).mpr focused).1
    exact ⟨a,⟨b,(phases b a).mp atBoard⟩,model.2⟩

theorem partialProjectAt_shape {p : Query × Nat} {out : Residual}
    (hit : partialProjectAt p = some out) {k : Nat}
    (width : ∀ r ∈ p.1.2,r.length ≤ k) :
    (∀ r ∈ out.1,r.length ≤ k) ∧ (∀ r ∈ out.2,r.length ≤ k) ∧
      out.1.length ≤ p.1.2.length ∧ out.2.length ≤ p.1.2.length := by
  unfold partialProjectAt at hit
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨image_width width,image_width width,image_length ..,image_length ..⟩

def partialSolveAt (p : Query × Nat) : Option Bool := (partialProjectAt p).bind decideResidual

theorem partialSolveAt_exact {p : Query × Nat} {b : Bool} (hit : partialSolveAt p = some b) :
    b = true ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  obtain ⟨out,project,solved⟩ := Option.bind_eq_some_iff.mp hit
  exact (decideResidual_exact solved).trans (partialProjectAt_exact project)

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev C := encCNF
private abbrev R := encPair C C
private abbrev T := encPair B N
private abbrev Ts := encList T
private abbrev E := encPair N (encPair T T)
private abbrev Es := encList E
private abbrev D := encPair Es (encPair Ts Ts)
private abbrev Cs := encList (encPair N (encPair N B))
private abbrev S := encPair N (encPair Cs Cs)
private abbrev SK := encPair S K
private abbrev P := encPair encQuery N

private theorem realTag_poly : ComputableInPolyTime Rectangular.realTag T T := by
  let n := snd B N
  have twice : ComputableInPolyTime (fun x : Tag => 2*x.2) T N := by
    simpa only [two_mul] using binary_add' n n
  exact (fst B N).prod twice

private theorem pad_poly :
    ComputableInPolyTime (fun p : Nat × List Tag => Rectangular.pad p.1 p.2) (encPair U Ts) Ts := by
  let visible := snd U Ts
  let used := (length_list T).comp visible
  let spare := unary_sub' (fst U Ts) used
  exact listAppend' ((map realTag_poly).comp visible) (replicate spare (const Rectangular.dummyTag))

private theorem padded_poly : ComputableInPolyTime Rectangular.padData D D := by
  let entries := fst Es (encPair Ts Ts)
  let args := snd Es (encPair Ts Ts)
  let n := unary_max' ((length_list T).comp args.fst') ((length_list T).comp args.snd')
  let row := fst N (encPair T T)
  let tags := snd N (encPair T T)
  let rekey := row.prod ((realTag_poly.comp tags.fst').prod (realTag_poly.comp tags.snd'))
  exact ((map rekey).comp entries).prod
    ((pad_poly.comp (n.prod args.fst')).prod (pad_poly.comp (n.prod args.snd')))

theorem shared_poly : ComputableInPolyTime Rectangular.shared S K :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp
    (proposed_poly.comp (padded_poly.comp incidence_poly))

private theorem finish_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × Keys => finishPhase p.1 p.2 b) SK K := by
  let scan := filterWithInput (test := fun (p : Switch × Keys) u => !coverage p.1 p.2 b u)
    (names_poly.comp (fst S K)) (bool_not.comp (coverage_poly b))
  let ctx := fst SK N
  let allNames := names_poly.comp ctx.fst'
  let target := (chosen_poly b).comp ((ctx.fst'.prod allNames).prod (snd SK N))
  let extras := mapWithInput (f := fun (p : Switch × Keys) u => chosen p.1 (names p.1) b u) scan target
  exact listAppend' (snd S K) ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp extras)

theorem completedImages_poly :
    ComputableInPolyTime (fun p : (Switch × Keys) × CNF Nat => completedImages p.1.1 p.1.2 p.2)
      (encPair SK C) R := by
  let prep := fst SK C
  let f := snd SK C
  let imageAt (b : Bool) := (image_poly b).comp
    (((prep.fst'.prod ((finish_poly b).comp prep))).prod f)
  exact (imageAt false).prod (imageAt true)

theorem partialProjectAt_poly : ComputableInPolyTime partialProjectAt P (encOption R) := by
  let ctx := fst P S
  let chart := snd P S
  let keys := shared_poly.comp chart
  let output := completedImages_poly.comp ((chart.prod keys).prod ctx.fst'.snd')
  exact optionMapWithInput (f := fun (p : Query × Nat) s => completedImages s (Rectangular.shared s) p.1.2)
    Recovery.recoverAt_poly output

theorem partialSolveAt_poly : ComputableInPolyTime partialSolveAt P (encOption B) := by
  let eval := optionElimWithInput (body := fun (_ : Query × Nat) p => decideResidual p) partialProjectAt_poly
    (const none) (decideResidual_poly.comp (snd P R))
  exact eval.of_enc_eq (fun p => by cases h : partialProjectAt p <;> simp [partialSolveAt,h])

open CanonicalResidual.AlternatingCycleParity (guardEq)

def deficientRaw : Query := ([],guardEq true (3,4) ++ guardEq false (1,2))

def unequalRaw : Query := ([],guardEq true (1,2))

set_option maxHeartbeats 20000000 in
theorem deficient_raw_decided :
    projectAt (deficientRaw,0) = none ∧ partialProjectAt (deficientRaw,0) = some ([],[]) ∧
      partialSolveAt (deficientRaw,0) = some true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem unequal_raw_decided :
    projectAt (unequalRaw,0) = none ∧ partialProjectAt (unequalRaw,0) = some ([],[]) ∧
      partialSolveAt (unequalRaw,0) = some true := by
  decide +kernel

theorem deficient_chart_keeps_two_shared :
    (Rectangular.shared bottleneck).length = 2 ∧
      (finishPhase bottleneck (Rectangular.shared bottleneck) false).length = 3 ∧
      (finishPhase bottleneck (Rectangular.shared bottleneck) true).length = 3 := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal
