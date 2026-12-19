import ResidualFanoRectangleAuto

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Auto

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2150000
set_option maxRecDepth 7000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev NN := encList N
private abbrev K := encPair N N
private abbrev E := encPair K N
private abbrev I := encList E
private abbrev D := encPair (encPair N K) N
private abbrev DD := encList D
private abbrev R := encPair I E
private abbrev J := encPair C I
private abbrev X := encPair J D
private abbrev P := encPair NN (encPair NN NN)
private abbrev A := encPair D P

private theorem anchored_poly : ComputableInPolyTime anchored R DD := by
  let q := fst R E
  let e := snd R E
  let fixed := q.snd'.fst'
  let next := e.fst'
  let place := (fixed.fst'.prod (fixed.snd'.prod next.fst')).prod next.snd'
  have tags : ComputableInPolyTime (fun q : Index × Entry => q.1.filter (fun e => e.2 == q.2.2)) R I :=
    filterWithInput (test := fun (q : Index × Entry) e => e.2 == q.2.2) (fst I E)
      (beq e.snd' q.snd'.snd')
  exact mapWithInput (f := fun (q : Index × Entry) e => frame q.2 e) tags place

theorem candidates_poly : ComputableInPolyTime candidates I DD := by
  have pairs : ComputableInPolyTime (fun idx : Index => idx.flatMap fun e => anchored (idx,e)) I DD :=
    flatMapWithInput (encB := D) (f := fun (idx : Index) e => anchored (idx,e)) id' anchored_poly
  exact (AutarkyProfile.dedup_poly D).comp pairs

theorem readIndex_poly : ComputableInPolyTime readIndex C I :=
  index_poly.comp GlobalCut.recover_poly

private theorem bankAt_poly : ComputableInPolyTime bankAt X A := by
  let k := snd J D
  let i := (fst J D).snd'
  exact k.prod (findPorts_poly.comp (i.prod k))

theorem attempt_poly : ComputableInPolyTime attempt X (encOption B) := by
  let flag := active_poly.comp ((snd D P).comp bankAt_poly)
  let folded := applyBank_poly.comp (((fst J D).fst').prod bankAt_poly)
  exact flag.ite (CommonPivot.tryCommon_poly.comp folded) (const none)

theorem select_poly : ComputableInPolyTime select J (encOption D) :=
  findWithInput (test := fun (q : Indexed) k => (attempt (q,k)).isSome)
    (candidates_poly.comp (snd C I)) (optionIsSome attempt_poly)

theorem scan_poly : ComputableInPolyTime scan J (encOption B) :=
  optionElimWithInput (body := fun (q : Indexed) k => attempt (q,k)) select_poly (const none) attempt_poly

theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let fallback := scan_poly.comp ((id' (encIn := C)).prod readIndex_poly)
  have fromRaw := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    CommonPivot.tryCommon_poly fallback ((optionSome B).comp (snd C B))
  exact fromRaw.of_enc_eq (fun f => by cases h : CommonPivot.tryCommon f <;> simp [run,h])

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Auto
