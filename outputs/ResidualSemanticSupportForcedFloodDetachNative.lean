import ResidualSemanticSupportForcedFloodDetach

namespace CanonicalResidual.SemanticSupport.ForcedFlood.Detach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Ends)

set_option maxHeartbeats 1400000
attribute [local irreducible] ForcedFlood.offer ForcedFlood.finish

private abbrev C := encCNF
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev P := encPair (encList N) C
private abbrev Ps := encList P

theorem learned_poly (k : Nat) : ComputableInPolyTime (learned k) C C :=
  guards_poly.comp (plans_poly k)

theorem squeeze_poly (k : Nat) : ComputableInPolyTime (squeeze k) C C :=
  Probe.unit_poly.comp (listAppend' id' (learned_poly k))

private theorem atPort_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => atPort k p.1 p.2) (encPair C N) Ps := by
  let given := fst (encPair C N) N
  let seed := snd (encPair C N) N
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst C N)
  exact mapWithInput (f := fun (p : CNF Nat × Nat) seed => offer k p.1 (p.2,seed)) names
    ((offer_poly k).comp (given.fst'.prod (given.snd'.prod seed)))

theorem peel_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => peel k p.1 p.2) (encPair C N) C :=
  finish_poly.comp ((fst C N).prod (atPort_poly k))

private theorem finishSqueeze_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => finishSqueeze k p.1 p.2) (encPair C C) C := by
  let known := CNF.computableInPolyTime_distinctVars N |>.comp (fst C C)
  have port := findWithInput (test := fun (_ : CNF Nat × CNF Nat) (_ : Nat) => true) known (const true)
  let arg := fst (encPair C C) N
  have run := (peel_poly k).comp (arg.snd'.prod (snd (encPair C C) N))
  exact optionElimWithInput (body := fun (p : CNF Nat × CNF Nat) v => peel k p.2 v) port (snd C C) run

attribute [local irreducible] learned finishSqueeze CNF.unitPropagate in
theorem normalize_poly (k : Nat) : ComputableInPolyTime (normalize k) C C := by
  unfold normalize squeeze
  let before := fst C C
  let state := snd C C
  have run : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      finishSqueeze k p.2 (p.1 ++ p.2).unitPropagate) (encPair C C) C :=
    (finishSqueeze_poly k).comp (state.prod (Probe.unit_poly.comp (listAppend' before state)))
  exact run.comp (id'.prod (learned_poly k))

end CanonicalResidual.SemanticSupport.ForcedFlood.Detach
