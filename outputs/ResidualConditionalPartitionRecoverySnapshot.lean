import ResidualConditionalPartitionRecoveryNative

namespace CanonicalResidual.ConditionalPartitionParity.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice slice_exact)
open CanonicalResidual.OppositeBinaryBalance.Feedback (snapshot snapshot_exact)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary (frames frames_poly)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull (frame_pin)

set_option maxRecDepth 9000
set_option maxHeartbeats 2700000

def recoverAt (p : Query × Nat) : Option Switch := recoverPair (p.2,frames p)

theorem recoverAt_models {p : Query × Nat} {s : Switch} (hit : recoverAt p = some s) :
    s.1 = p.2 ∧ ∀ (b : Bool) (a : Assignment),
      (snapshot (slice p.1 p.2 b)).1.Holds a ↔ InPhase s b a := by
  obtain ⟨same,h⟩ := recoverPair_exact hit
  refine ⟨same,fun b a => ?_⟩
  have branch : (if b then (frames p).2 else (frames p).1) = (snapshot (slice p.1 p.2 b)).1 := by
    cases b <;> rfl
  specialize h b a
  change (if b then (frames p).2 else (frames p).1).Holds a ∧ a p.2 = b ↔ _ at h
  rw [branch] at h
  exact ⟨fun on => h.mp ⟨on,(frame_pin on).1⟩,fun on => (h.mpr on).1⟩

def shareAt (p : Query × Nat) : Option Query :=
  (recoverAt p).bind fun s => (merge s).map fun F => (F,p.1.2)

theorem shareAt_exact {p : Query × Nat} {out : Query} (hit : shareAt p = some out)
    (a : Assignment) : CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds out a ↔
      CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  cases h : recoverAt p with
  | none => simp [shareAt,h] at hit
  | some s =>
    cases merged : merge s with
    | none => simp [shareAt,h,merged] at hit
    | some F =>
      have eq : (F,p.1.2) = out := by simpa [shareAt,h,merged] using hit
      subst out
      obtain ⟨_,views⟩ := recoverAt_models h
      change (F.Holds a ∧ p.1.2.eval a = true) ↔ (p.1.1.Holds a ∧ p.1.2.eval a = true)
      constructor
      · rintro ⟨board,valid⟩
        obtain ⟨b,phase⟩ := (merge_exact merged a).mp board
        exact ⟨(frame_pin ((views b a).mpr phase)).2,valid⟩
      · intro valid
        let b := a p.2
        have pinned := (slice_exact p.1 p.2 b a).mpr ⟨valid,rfl⟩
        have frame := ((snapshot_exact _ a).mpr pinned).1
        exact ⟨(merge_exact merged a).mpr ⟨b,(views b a).mp frame⟩,valid.2⟩

theorem shareAt_shape {p : Query × Nat} {out : Query} (hit : shareAt p = some out) :
    out.2 = p.1.2 ∧ ∀ r ∈ out.1,r.vars.length ≤ 3 := by
  unfold shareAt at hit
  obtain ⟨s,_,one⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨F,merged,rfl⟩ := Option.map_eq_some_iff.mp one
  unfold merge at merged
  split at merged
  · obtain rfl := Option.some.inj merged
    exact ⟨rfl,fun _ used => mergeBoard_width used⟩
  · cases merged

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev P := encPair Q N
private abbrev L := encList (encPair N (encPair N B))
private abbrev S := encPair N (encPair L L)

theorem recoverAt_poly : ComputableInPolyTime recoverAt P (encOption S) :=
  recoverPair_poly.comp ((snd Q N).prod frames_poly)

theorem shareAt_poly : ComputableInPolyTime shareAt P (encOption Q) := by
  let context := encPair P S
  let populate := optionMapWithInput (f := fun (p : (Query × Nat) × Switch) (F : Board) => (F,p.1.1.2))
    (merge_poly.comp (snd P S)) ((snd context G).prod (fst context G).fst'.fst'.snd')
  let done := optionElimWithInput (body := fun (p : Query × Nat) (s : Switch) =>
    (merge s).map (fun F => (F,p.1.2))) recoverAt_poly (const none) populate
  exact done.of_enc_eq (fun p => by cases h : recoverAt p <;> simp [shareAt,h])

def stableRaw : Query :=
  ([],[[(0,true),(1,false),(2,true)],[(0,true),(2,false),(1,true)],
    [(0,false),(1,true),(2,true)],[(0,false),(1,false),(2,false)]])

set_option maxHeartbeats 15000000 in
theorem raw_stable_recovered_and_shared : (shareAt (stableRaw,0)).isSome = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
theorem raw_crossed_recovered_and_refused :
    (recoverAt (CanonicalResidual.AlternatingCycleParity.input 2,0)).isSome = true ∧
      shareAt (CanonicalResidual.AlternatingCycleParity.input 2,0) = none := by
  decide +kernel

def redundantWide : Board := [⟨[1,2],false⟩,⟨[3,4],true⟩,⟨[1,2,3,4],true⟩]

theorem redundant_wide_recovers : (recover ((0,false),redundantWide)).isSome = true := by
  decide +kernel

theorem genuine_wide_refused : recover ((0,false),[⟨[1,2,3],false⟩]) = none := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Recovery
