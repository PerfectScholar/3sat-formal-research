import ResidualImplicationSyndromeScaffoldTriangleRefold
import ResidualImplicationSyndromeScaffoldZeroSumsNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple render)

set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encList N
private abbrev C := encCNF
private abbrev T := encPair N (encPair N N)
private abbrev Ts := encList T
private abbrev P := encPair T (encPair T (encPair T T))
private abbrev Ps := encList P

private theorem names_poly : ComputableInPolyTime Barrier.names T V := by
  let x := fst N (encPair N N)
  let yz := snd N (encPair N N)
  exact cons' x (cons' yz.fst' (cons' yz.snd' (const (encOut := V) [])))

private theorem privateNames_poly : ComputableInPolyTime privateNames P V := by
  let packed := (snd T (encPair T (encPair T T)))
  let s := names_poly.comp packed.fst'
  let t := names_poly.comp packed.snd'.fst'
  let r := names_poly.comp packed.snd'.snd'
  refine (listAppend' (listAppend' s t) r).of_enc_eq ?_
  intro c
  rw [privateNames_fields]
  rfl

private theorem rows_poly : ComputableInPolyTime rows P Ts := by
  let p := fst T (encPair T (encPair T T))
  let tail := snd T (encPair T (encPair T T))
  let s := tail.fst'
  let b := tail.snd'.fst'
  let r := tail.snd'.snd'
  let trip := fun {a b c : Cell → Nat} (aP : ComputableInPolyTime a P N)
    (bP : ComputableInPolyTime b P N) (cP : ComputableInPolyTime c P N) => aP.prod (bP.prod cP)
  exact cons' s (cons' (trip p.fst' s.fst' b.fst') (cons' (trip p.snd'.fst' s.snd'.fst' b.snd'.fst')
    (cons' (trip p.snd'.snd' s.snd'.snd' b.snd'.snd') (cons' (trip b.fst' r.fst' r.snd'.snd')
      (cons' (trip b.snd'.fst' r.fst' r.snd'.fst')
        (cons' (trip b.snd'.snd' r.snd'.fst' r.snd'.snd') (const (encOut := Ts) [])))))))

private theorem secondAt_poly :
    ComputableInPolyTime (fun p : List Triple × (Triple × Nat) => secondAt p.1 p.2.1 p.2.2)
      (encPair Ts (encPair T N)) T := by
  let q := encPair Ts (encPair T N)
  let r := snd q T
  let p := (fst q T).snd'
  let other := bool_not.comp (beq r p.fst')
  let keyed := beq r.snd'.fst' p.snd'
  exact optionGetDWithInput (findWithInput (fst Ts (encPair T N)) (bool_and' other keyed))
    (const (encOut := T) (0,0,0))

private theorem firstAt_poly :
    ComputableInPolyTime (fun p : List Triple × Nat => firstAt p.1 p.2) (encPair Ts N) T := by
  let q := encPair Ts N
  exact optionGetDWithInput
    (findWithInput (fst Ts N) (beq (snd q T).fst' (fst q T).snd')) (const (encOut := T) (0,0,0))

theorem propose_poly : ComputableInPolyTime (fun p : List Triple × Triple => propose p.1 p.2)
    (encPair Ts T) P := by
  let ts := fst Ts T
  let center := snd Ts T
  let mate := fun {v : List Triple × Triple → Nat} (vP : ComputableInPolyTime v (encPair Ts T) N) =>
    secondAt_poly.comp (ts.prod (center.prod vP))
  let a := mate center.fst'
  let b := mate center.snd'.fst'
  let c := mate center.snd'.snd'
  let front := a.fst'.prod (b.fst'.prod c.fst')
  let stems := a.snd'.snd'.prod (b.snd'.snd'.prod c.snd'.snd')
  let lowerA := firstAt_poly.comp (ts.prod a.snd'.snd')
  let lowerB := firstAt_poly.comp (ts.prod b.snd'.snd')
  let rim := lowerA.snd'.fst'.prod (lowerB.snd'.snd'.prod lowerA.snd'.snd')
  exact front.prod (center.prod (stems.prod rim))

private theorem nodupTest_poly : ComputableInPolyTime nodupTest V B :=
  beq ((length_list N).comp (AutarkyProfile.dedup_poly N)) (length_list N)

private theorem avoids_poly : ComputableInPolyTime (fun p : List Nat × List Nat => avoids p.1 p.2)
    (encPair V V) B := by
  let q := encPair V V
  let test := bool_not.comp (contains (fst q N).fst' (snd q N))
  exact allWith test id' (snd V V)

private theorem subsetRows_poly :
    ComputableInPolyTime (fun p : List Triple × List Triple => subsetRows p.1 p.2) (encPair Ts Ts) B := by
  let q := encPair Ts Ts
  exact allWith (contains (fst q T).snd' (snd q T)) id' (fst Ts Ts)

private theorem plausible_poly :
    ComputableInPolyTime (fun p : List Triple × Cell => plausible p.1 p.2) (encPair Ts P) B := by
  let c := snd Ts P
  let vars := privateNames_poly.comp c
  let ports := names_poly.comp c.fst'
  let safe := bool_and' (nodupTest_poly.comp vars) (avoids_poly.comp (vars.prod ports))
  exact bool_and' safe (subsetRows_poly.comp ((rows_poly.comp c).prod (fst Ts P)))

theorem collect_poly : ComputableInPolyTime collect Ts Ps := by
  let proposed := mapWithInput (f := fun (ts : List Triple) t => propose ts t) (id' (encIn := Ts)) propose_poly
  exact filterWithInput (test := plausible) proposed plausible_poly

theorem verified_poly :
    ComputableInPolyTime (fun p : List Triple × List Cell => verified p.1 p.2) (encPair Ts Ps) B := by
  let cs := snd Ts Ps
  let ts := fst Ts Ps
  let hidden := (flatten N).comp ((map privateNames_poly).comp cs)
  let visible := (flatten N).comp ((map (names_poly.comp (fst T (encPair T (encPair T T))))).comp cs)
  let all := (flatten T).comp ((map rows_poly).comp cs)
  exact bool_and' (bool_and' (nodupTest_poly.comp hidden) (avoids_poly.comp (hidden.prod visible)))
    (bool_and' (subsetRows_poly.comp (ts.prod all)) (subsetRows_poly.comp (all.prod ts)))

theorem refold_poly : ComputableInPolyTime refold Ts (encOption Ts) := by
  let packed := (id' (encIn := Ts)).prod collect_poly
  let answer := (optionSome Ts).comp ((map (fst T (encPair T (encPair T T)))).comp (snd Ts Ps))
  exact (verified_poly.ite' answer (const (encOut := encOption Ts) none)).comp packed

theorem rawFold_poly : ComputableInPolyTime rawFold C (encOption C) := by
  let f := fst C Ts
  let ts := snd C Ts
  let rendered := Barrier.render_poly.comp ts
  let q := encPair C Ts
  let includes := allWith (contains (rendered.comp (fst q BatchBinary.encRow)) (snd q BatchBinary.encRow)) id' f
  let answer := optionMapWithInput (f := fun (_ : CNF Nat × List Triple) t => render t)
    (refold_poly.comp ts) (Barrier.render_poly.comp (snd q Ts))
  exact (includes.ite' answer (const (encOut := encOption C) none)).comp ((id' (encIn := C)).prod recover_poly)

theorem finish_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => finish k cap p.1 p.2) (encPair C C) O := by
  let direct := (Differences.ZeroSums.decideCNF_poly k cap).comp (fst C C)
  let changed := (Differences.ZeroSums.decideCNF_poly k cap).comp (snd C C)
  let same := (optionSome B).comp (snd (encPair C C) B)
  refine (optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b) changed direct same).of_enc_eq ?_
  rintro ⟨f,g⟩
  unfold finish
  simp only [Function.comp_apply]
  cases Differences.ZeroSums.decideCNF k cap g <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C O :=
  optionElimWithInput (body := finish k cap) rawFold_poly (Differences.ZeroSums.decideCNF_poly k cap) (finish_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold
