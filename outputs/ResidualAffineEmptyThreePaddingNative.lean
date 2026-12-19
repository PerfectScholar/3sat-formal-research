import ResidualAffineEmptyThreePadding
import ResidualAffineEmptyThreeEncodingNative

namespace CanonicalResidual.AffineEmptyThreeEncoding.Padding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev I := encPair R encUnary

private theorem fill_poly : ComputableInPolyTime fill I C := by
  let source := fst R encUnary
  let len := (length_list L).comp source
  let widthOne := decide_eq' len (const (encOut := encUnary) 1)
  let widthTwo := decide_eq' len (const (encOut := encUnary) 2)
  let oddBase := binary_mul' (const (encOut := encNat) 4) (unary_to_binary.comp (snd R encUnary))
  let link_ := binary_add' oddBase (const 1)
  let pad_ := binary_add' oddBase (const 3)
  let leading := (read_poly 0).comp source
  let next := (read_poly 1).comp source
  let v1 := cons' leading (const ([] : Clause Nat))
  let v2 := cons' leading (cons' next (const ([] : Clause Nat)))
  let unitCase (b : Bool) := cons' (pad_.prod (const b)) v1
  let fork_ {body : Entry → Clause Nat} (h : ComputableInPolyTime body I R) :=
    cons' (cons' (link_.prod (const true)) h) (cons' (cons' (link_.prod (const false)) h) (const ([] : CNF Nat)))
  let unchanged := cons' ((map visible_poly).comp source) (const ([] : CNF Nat))
  let program := widthOne.ite (listAppend' (fork_ (unitCase true)) (fork_ (unitCase false)))
    (widthTwo.ite (fork_ v2) unchanged)
  apply program.of_enc_eq
  rintro ⟨r,i⟩
  apply congrArg C
  match r with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | _::_::_::_ => rfl

theorem padded_poly : ComputableInPolyTime padded C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => fill p) (zipIdx R) (fill_poly.comp (snd C I))

theorem build_poly : ComputableInPolyTime build C C := encode_poly.comp padded_poly

end CanonicalResidual.AffineEmptyThreeEncoding.Padding
