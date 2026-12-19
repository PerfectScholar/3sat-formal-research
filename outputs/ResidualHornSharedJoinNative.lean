import ResidualHornSharedJoinFrames
import ResidualHornSharedBinaryNative
import ResidualHornSharedAffineNative
import ResidualAffineEmptyThreeEncodingNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open SharedClosure (Blocks encBlocks)

set_option maxHeartbeats 2100000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev I := encPair R U
private abbrev Q := encPair G C
private abbrev V := encBlocks

private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun i => slot i j) U N :=
  (binary_add' (binary_mul' (const (encOut := N) 6) unary_to_binary) (const (2*j+1))).of_enc_eq
    (fun i => congrArg N (by dsimp [slot]; omega))

private theorem visible_poly : ComputableInPolyTime visible L L :=
  (binary_mul' (const (encOut := N) 2) (fst N B)).prod (snd N B)

private theorem band_poly : ComputableInPolyTime band U (encList N) :=
  cons' (slot_poly 0) (cons' (slot_poly 1) (cons' (slot_poly 2) (const [])))

private theorem odd_poly : ComputableInPolyTime odd U Q :=
  (cons' (encAffineEquation_mk_polyTime N band_poly (const true)) (const (encOut := G) [])).prod
    (const (encOut := C) [])

private theorem tie_poly (j : Nat) :
    ComputableInPolyTime (fun p : Entry => link (slot p.2 j) (p.1.getD j (0,false))) I Q := by
  let src := visible_poly.comp ((EUThreeSAT.computableInPolyTime_literalAt j).comp (fst R U))
  let choice := ((slot_poly j).comp (snd R U)).prod (const (encOut := B) false)
  let clause := cons' choice (cons' src (const (encOut := R) []))
  exact (const (encOut := G) []).prod (cons' clause (const (encOut := C) []))

private theorem packet_poly : ComputableInPolyTime packet I V :=
  cons' (odd_poly.comp (snd R U))
    (cons' (tie_poly 0) (cons' (tie_poly 1) (cons' (tie_poly 2) (const []))))

theorem encode_poly : ComputableInPolyTime encode C V :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => packet p) (zipIdx R) (packet_poly.comp (snd C I))

abbrev Frames := CNF Nat × Equations
abbrev encFrames := encPair C G

def summarize (bs : Blocks) : Frames := (binary bs,affine bs)

theorem summarize_poly : ComputableInPolyTime summarize V encFrames := by
  let prepared := (id' (encIn := V)).prod SharedClosure.shared_poly
  exact ((SharedBinary.frame_poly 1).prod (SharedAffine.frame_poly 1)).comp prepared

def Joint (p : Frames) : Prop := ∃ a,p.1.eval a = true ∧ p.2.Holds a

theorem P_eq_NP_of_compiled_frame_solver (d : Frames → Bool)
    (runtime : ComputableInPolyTime d encFrames B)
    (correct : ∀ f : CNF Nat, f.IsExactThreeDistinct →
        (d (summarize (encode f)) = true ↔ Joint (summarize (encode f))))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  obtain ⟨normalize,cost,exactness⟩ := AffineEmptyThreeEncoding.threeSAT_promised_reduction
  have polynomial : ThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨d ∘ summarize ∘ encode ∘ normalize,
      runtime.comp (summarize_poly.comp (encode_poly.comp cost)),?_⟩
    intro f
    have data := exactness f
    have width : ∀ r ∈ normalize f,r.length = 3 := by
      intro r hr
      obtain ⟨a,b,c,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (data.1 r hr)
      rfl
    have answer := (correct (normalize f) data.1).trans ((encode_frames_exact width).trans data.2.2)
    exact answer.symm
  exact ThreeSAT_npComplete.P_eq_NP_of_mem_P polynomial enc

theorem P_eq_NP_of_separately_live_frame_solver (d : Frames → Bool)
    (runtime : ComputableInPolyTime d encFrames B)
    (correct : ∀ p : Frames, (∀ r ∈ p.1,r.length ≤ 2) → p.1.Satisfiable → XORSAT.Satisfiable p.2 →
      (d p = true ↔ Joint p)) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_compiled_frame_solver d runtime (fun f _ => correct (summarize (encode f))
    (SharedBinary.frame_binary 1 _) (binary_always_live f) (affine_always_live f)) enc

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness
