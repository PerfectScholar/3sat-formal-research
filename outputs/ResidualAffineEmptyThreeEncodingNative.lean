import ResidualAffineEmptyThreeEncoding
import ResidualAffineCertificateNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.AffineEmptyThreeEncoding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 780000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev I := encPair R encUnary

theorem visible_poly : ComputableInPolyTime visible L L :=
  (binary_mul' (const 2) (fst encNat encBool)).prod (snd encNat encBool)

theorem read_poly (k : Nat) : ComputableInPolyTime (fun r => read r k) R L :=
  visible_poly.comp (EUThreeSAT.computableInPolyTime_literalAt k)

private theorem packet_poly : ComputableInPolyTime packet I C := by
  let old := fst R encUnary
  let index := unary_to_binary.comp (snd R encUnary)
  let fresh := binary_mul' (const (encOut := encNat) 4) index
  let link_ := binary_add' fresh (const 1)
  let pad_ := binary_add' fresh (const 3)
  let top := cons' ((read_poly 0).comp old) (cons' ((read_poly 1).comp old)
    (cons' (link_.prod (const true)) (const ([] : Clause Nat))))
  let side (b : Bool) := cons' (link_.prod (const false)) (cons' ((read_poly 2).comp old)
    (cons' (pad_.prod (const b)) (const ([] : Clause Nat))))
  exact cons' top (cons' (side true) (cons' (side false) (const ([] : CNF Nat))))

theorem encode_poly : ComputableInPolyTime encode C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => packet p) (zipIdx R) (packet_poly.comp (snd C I))

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encode_poly (const (encode unsatTriple))

theorem reduction : PolyTimeReducible C C EUThreeSAT Language :=
  ⟨reduce,reduce_poly,fun f => (reduce_correct f).symm⟩

theorem threeSAT_promised_reduction :
    ∃ map : CNF Nat → CNF Nat, ComputableInPolyTime map C C ∧
      ∀ f, (map f).IsExactThreeDistinct ∧ AffineCertificate.extract (map f) = [] ∧
        ((map f).Satisfiable ↔ f ∈ ThreeSAT) := by
  obtain ⟨toExact,cost,correct⟩ := EUThreeSAT_npHard C ThreeSAT ThreeSAT_npComplete.1
  refine ⟨reduce ∘ toExact,reduce_poly.comp cost,fun f => ?_⟩
  have shape := reduce_shape (toExact f)
  refine ⟨shape.1,shape.2,?_⟩
  have yes : (reduce (toExact f)).Satisfiable ↔ reduce (toExact f) ∈ Language := by
    change (reduce (toExact f)).Satisfiable ↔
      (reduce (toExact f)).IsExactThreeDistinct ∧ AffineCertificate.extract (reduce (toExact f)) = [] ∧
        (reduce (toExact f)).Satisfiable
    simp [shape.1,shape.2]
  exact yes.trans ((reduce_correct _).trans (correct f).symm)

theorem language_npComplete : NPComplete C Language := by
  have getBoard : ComputableInPolyTime AffineCertificate.extract C (encList (encAffineEquation encNat)) :=
    AffineCertificate.extract_poly
  have empty_poly : ComputableInPolyTime (fun f => (AffineCertificate.extract f).isEmpty) C encBool :=
    (listIsEmpty (encA := encAffineEquation encNat)).comp getBoard
  have upper : PolyTimeReducible C C Language EUThreeSAT := by
    refine ⟨fun f => if (AffineCertificate.extract f).isEmpty then f else [[]],
      empty_poly.ite id' (const [[]]),?_⟩
    intro f
    change (f.IsExactThreeDistinct ∧ AffineCertificate.extract f = [] ∧ f.Satisfiable) ↔
      (if (AffineCertificate.extract f).isEmpty then f else [[]]) ∈ EUThreeSAT
    cases board : AffineCertificate.extract f with
    | nil => simp [EUThreeSAT]
    | cons e es =>
      have notShape : ¬ CNF.IsExactThreeDistinct ([[]] : CNF Nat) := by
        intro shape
        simpa [Clause.IsExactThreeDistinct] using shape [] (by simp)
      simp [EUThreeSAT,notShape]
  exact ⟨upper.mem_NP EUThreeSAT.mem_NP,EUThreeSAT_npHard.trans reduction⟩

theorem P_eq_NP_of_promised_solver (ask : CNF Nat → Bool) (fast : ComputableInPolyTime ask C encBool)
    (exactOn : ∀ f, f.IsExactThreeDistinct → AffineCertificate.extract f = [] →
      (ask f = true ↔ f.Satisfiable)) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have eu : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨ask ∘ reduce,fast.comp reduce_poly,?_⟩
    intro f
    have shape := reduce_shape f
    rw [← reduce_correct f]
    change ((reduce f).IsExactThreeDistinct ∧ AffineCertificate.extract (reduce f) = [] ∧
      (reduce f).Satisfiable) ↔ ask (reduce f) = true
    simp [shape.1,shape.2,exactOn _ shape.1 shape.2]
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P eu enc

end CanonicalResidual.AffineEmptyThreeEncoding
