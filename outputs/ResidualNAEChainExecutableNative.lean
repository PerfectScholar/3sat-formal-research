import ResidualNAEChainExecutable
import ResidualBinaryPairScanNative

namespace CanonicalResidual.NAEChain.Executable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encInput := encPair BatchBinary.encRow encNat

private theorem negate_poly : ComputableInPolyTime negate BatchBinary.encLit BatchBinary.encLit :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem atIndex_poly : ComputableInPolyTime (fun p : Input × Nat => atIndex p.1 p.2)
    (encPair encInput encUnary) BatchBinary.encRow := by
  let data := fst encInput encUnary
  let pos := snd encInput encUnary
  let r := data.fst'
  let start := data.snd'
  have count : ComputableInPolyTime (fun p : Input × Nat => p.1.1.length) (encPair encInput encUnary) encUnary := by fun_prop
  let index := unary_to_binary.comp pos
  have first := listGetDWithInput r (const 0) fallback
  have prev := (binary_sub' (binary_add' start index) (const 1)).prod (const false (encOut := encBool))
  have head := ite_decide (decide_eq' pos (const 0)) first prev
  have mid := listGetDWithInput r (unary_add' pos (const 1)) fallback
  have last := listGetDWithInput r (unary_add' pos (const 2)) fallback
  have next := (binary_add' start index).prod (const true (encOut := encBool))
  have endRow := ite_decide (decide_eq' (unary_add' pos (const 3)) count) last next
  exact (cons' head (cons' mid (cons' endRow (const [])))).of_enc_eq (fun _ => rfl)

theorem print_poly : ComputableInPolyTime print encInput encCNF := by
  have count : ComputableInPolyTime (fun p : Input => p.1.length - 2) encInput encUnary := by fun_prop
  have rows := cons' atIndex_poly (cons' ((ComputableInPolyTime.map negate_poly).comp atIndex_poly) (const []))
  exact flatMapWithInput (unary_range' count) rows

end CanonicalResidual.NAEChain.Executable

#print axioms CanonicalResidual.NAEChain.Executable.print_poly
