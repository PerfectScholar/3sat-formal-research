import ResidualAffineSignalExteriorSupportCliqueCoreStall

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Lower (rail)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_poly)

set_option maxRecDepth 8100
set_option maxHeartbeats 5500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev D := encList V
private abbrev S := encPair C D

theorem real_poly : ComputableInPolyTime real N N := binary_mul' (const 2) id'

theorem rail_poly : ComputableInPolyTime (fun p : Nat × Bool => rail p.1 p.2) L N :=
  binary_add' (binary_mul' (const 2) (fst N B)) ((snd N B).ite (const 1) (const 0))

theorem keys_poly (cap : Nat) : ComputableInPolyTime (keys cap) C V := by
  let observed := (AutarkyProfile.dedup_poly N).comp SAT.computableInPolyTime_vars
  exact listAppend' ((ComputableInPolyTime.map real_poly).comp observed) (const ((List.range (cap+3)).map pad))

private theorem falseRail_poly : ComputableInPolyTime (fun i => rail i false) N N := rail_poly.comp (id'.prod (const false))
private theorem trueRail_poly : ComputableInPolyTime (fun i => rail i true) N N := rail_poly.comp (id'.prod (const true))

theorem denial_poly : ComputableInPolyTime denial N R :=
  cons' (falseRail_poly.prod (const false)) (cons' (trueRail_poly.prod (const false)) (const []))

theorem chooseEither_poly : ComputableInPolyTime chooseEither N V :=
  cons' falseRail_poly (cons' trueRail_poly (cons' trueRail_poly (const [])))

theorem demandOf_poly : ComputableInPolyTime demandOf L N :=
  rail_poly.comp ((real_poly.comp (fst N B)).prod (snd N B))

theorem widen_poly : ComputableInPolyTime widen V V := by
  let first := listHeadDWithInput id' (const (encOut := N) 0)
  let tail := listTail N
  let second := listHeadDWithInput tail first
  let third := listHeadDWithInput (tail.comp tail) second
  exact cons' first (cons' second (cons' third (const [])))

theorem prepare_poly (cap : Nat) : ComputableInPolyTime (prepare cap) C S := by
  let f := fst C V
  let ns := snd C V
  let guards := (ComputableInPolyTime.map denial_poly).comp ns
  let bands := (ComputableInPolyTime.map chooseEither_poly).comp ns
  let widened := widen_poly.comp (ComputableInPolyTime.map demandOf_poly)
  let body := (ComputableInPolyTime.map widened).comp f
  exact (guards.prod (listAppend' bands body)).comp (id'.prod (keys_poly cap))

theorem render_poly : ComputableInPolyTime render S C := by
  let positive := ComputableInPolyTime.map ((id' (encIn := N)).prod (const (encOut := B) true))
  let clauses := (ComputableInPolyTime.map positive).comp (snd C D)
  exact listAppend' (fst C D) clauses

theorem encode_poly (cap : Nat) : ComputableInPolyTime (encode cap) C C :=
  render_poly.comp ((prepare_poly cap).comp legalize_poly)

abbrev Remainder (cap : Nat) := {f : CNF Nat // solveCNF cap f = none}

def encRemainder (cap : Nat) : Remainder cap ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def remainderSAT (cap : Nat) : Set (Remainder cap) := {f | f.val.Satisfiable}

def toRemainder (cap : Nat) (f : CNF Nat) : Remainder cap := ⟨encode cap f,encode_undecided cap f⟩

theorem toRemainder_poly (cap : Nat) : ComputableInPolyTime (toRemainder cap) encCNF (encRemainder cap) :=
  (encode_poly cap).of_enc_eq (fun _ => rfl)

theorem remainder_reduction (cap : Nat) : PolyTimeReducible encCNF (encRemainder cap) ThreeSAT (remainderSAT cap) :=
  ⟨toRemainder cap,toRemainder_poly cap,fun f => (encode_exact cap f).symm⟩

theorem remainder_complete (cap : Nat) : NPComplete (encRemainder cap) (remainderSAT cap) := by
  have read : ComputableInPolyTime (fun s : Remainder cap => s.val) (encRemainder cap) encCNF := by
    obtain ⟨d,b,program⟩ := (id' (encIn := encCNF)).exists_degree
    exact (program.restrict _).computableInPolyTime
  have back : PolyTimeReducible (encRemainder cap) encCNF (remainderSAT cap) SAT :=
    ⟨Subtype.val,read,fun _ => Iff.rfl⟩
  exact ⟨back.mem_NP CookLevin.SAT_npComplete.1,ThreeSAT_npComplete.2.trans (remainder_reduction cap)⟩

theorem P_eq_NP_of_remainder_solver (cap : Nat) (decideRemainder : Remainder cap → Bool)
    (time : ComputableInPolyTime decideRemainder (encRemainder cap) encBool)
    (correct : ∀ f,decideRemainder f = true ↔ f.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (decideRemainder ∘ toRemainder cap)
    (time.comp (toRemainder_poly cap)) (fun f => (correct (toRemainder cap f)).trans (encode_exact cap f)) enc

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding
