import ResidualImplicationSyndromeScaffoldPeriodBarrier
import PvsNPNativeBridge

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)

set_option maxRecDepth 14500
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] triple edges binaryPart parityPart render

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair N (encPair N N)
private abbrev Ts := encList T
private abbrev Q := encPair XORSAT.encoding C

private theorem triple_poly : ComputableInPolyTime triple R T := by
  have getLit (j : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD j (0,false)) R L := by
    rw [show (fun r : Clause Nat => r.getD j (0,false)) = fun r => r[j]?.getD (0,false)
      from funext fun _ => List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const j) (0,false)
  unfold triple
  exact (getLit 0).fst'.prod ((getLit 1).fst'.prod (getLit 2).fst')

private theorem edges_poly : ComputableInPolyTime edges T C := by
  let x := fst N (encPair N N)
  let y := (snd N (encPair N N)).fst'
  let z := (snd N (encPair N N)).snd'
  let negative {m : Triple → Nat} (p : ComputableInPolyTime m T N) :=
    p.prod (const (encOut := B) false)
  let pair {a b : Triple → Nat} (p : ComputableInPolyTime a T N) (q : ComputableInPolyTime b T N) :=
    cons' (negative p) (cons' (negative q) (const (encOut := R) []))
  unfold edges edge
  exact cons' (pair x y) (cons' (pair x z) (cons' (pair y z) (const [])))

private theorem oddRows_poly :
    ComputableInPolyTime (fun t : Triple => AffineCertificate.rows (gate t)) T C := by
  let x := fst N (encPair N N)
  let y := (snd N (encPair N N)).fst'
  let z := (snd N (encPair N N)).snd'
  let emit (a b c : Bool) :=
    cons' (x.prod (const (encOut := B) a))
      (cons' (y.prod (const (encOut := B) b))
        (cons' (z.prod (const (encOut := B) c)) (const (encOut := R) [])))
  exact cons' (emit true true true) (cons' (emit true false false)
    (cons' (emit false true false) (cons' (emit false false true) (const []))))

theorem render_poly : ComputableInPolyTime render Ts C := by
  have a : ComputableInPolyTime parityPart Ts C := by
    unfold parityPart
    exact (flatten R).comp (map oddRows_poly)
  have b : ComputableInPolyTime binaryPart Ts C := by
    unfold binaryPart
    exact (flatten R).comp (map edges_poly)
  unfold render
  exact listAppend' a b

theorem raw_poly : ComputableInPolyTime raw C C :=
  render_poly.comp (map triple_poly)

theorem image_poly : ComputableInPolyTime image C C :=
  raw_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree

def mixedImage (f : CNF Nat) : Query := Grounded.prepareCNF (image f)

theorem mixedImage_poly : ComputableInPolyTime mixedImage C Q :=
  Grounded.prepareCNF_poly.comp image_poly

theorem mixed_image_exact (f : CNF Nat) : Satisfiable (mixedImage f) ↔ f ∈ ThreeSAT := by
  rw [mixedImage,Grounded.prepareCNF_exact]
  exact ⟨fun sat => (image_exact f).mp ⟨render_width _,sat⟩,fun h => ((image_exact f).mpr h).2⟩

def StableMixedSAT : Set Query := {q | Fixed q ∧ Satisfiable q}

theorem stable_reduction : PolyTimeReducible C Q ThreeSAT StableMixedSAT :=
  ⟨mixedImage,mixedImage_poly,fun f => ⟨fun h => ⟨image_fixed f,(mixed_image_exact f).mpr h⟩,
    fun h => (mixed_image_exact f).mp h.2⟩⟩

theorem stable_npHard : NPHard Q StableMixedSAT := ThreeSAT_npHard.trans stable_reduction

def StableRawSAT : Set (CNF Nat) := {f | Fixed (Grounded.prepareCNF f) ∧ f ∈ ThreeSAT}

theorem stable_raw_reduction : PolyTimeReducible C C ThreeSAT StableRawSAT :=
  ⟨image,image_poly,fun f => ⟨fun h => ⟨image_fixed f,(image_exact f).mpr h⟩,
    fun h => (image_exact f).mp h.2⟩⟩

theorem stable_raw_npHard : NPHard C StableRawSAT := ThreeSAT_npHard.trans stable_raw_reduction

theorem P_eq_NP_of_fixed_solver (ask : Query → Bool)
    (bounded : ComputableInPolyTime ask Q B)
    (correct : ∀ q, Fixed q → (ask q = true ↔ Satisfiable q))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ mixedImage) (bounded.comp mixedImage_poly)
    (fun f => (correct _ (image_fixed f)).trans (mixed_image_exact f)) enc

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier
