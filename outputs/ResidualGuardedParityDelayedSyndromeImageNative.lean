import ResidualGuardedParityDelayedSyndromeImageBody
import ResidualPhaseAffineProjectionNative

/-! Binary polynomial-time certificate for the signature-image compilation. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames)

set_option maxHeartbeats 3000000

abbrev encFactor := encPair encNames (encList encSystem)
abbrev encBody := encList encFactor
abbrev encBlock := encPair encSystem encBody

private abbrev encIndex := encPair encEqn encUnary
private abbrev encLink := encPair (encPair encUnary encNames) encIndex
private abbrev Job := Equations × (Nat × Factor)
private abbrev encJob := encPair encSystem (encPair encUnary encFactor)
private abbrev encRequest := encPair encJob encSystem

private theorem original_poly : ComputableInPolyTime original encNat encNat := binary_mul' (const 2) id'

private theorem coordinate_poly : ComputableInPolyTime (fun p => coordinate p.1 p.2)
    (encPair encUnary encUnary) encNat := by
  let i := unary_to_binary.comp (fst encUnary encUnary)
  let j := unary_to_binary.comp (snd encUnary encUnary)
  have paired := (binary_lt' i j).ite (binary_add' (binary_mul' j j) i)
    (binary_add' (binary_add' (binary_mul' i i) i) j)
  have out := binary_add' (binary_mul' (const 2) paired) (const 1)
  exact out.of_enc_eq fun _ => congrArg encNat (by simp only [coordinate,Nat.pair,decide_eq_true_eq,Function.comp_apply])

private theorem names_poly : ComputableInPolyTime (fun p => names p.1 p.2)
    (encPair encSystem encUnary) encNames := by
  let idx := encPair encSystem encUnary
  let row := unary_range' ((length_list encEqn).comp (fst encSystem encUnary))
  exact mapWithInput (f := fun (p : Equations × Nat) j => coordinate p.2 j) row
    (coordinate_poly.comp ((fst idx encUnary).snd'.prod (snd idx encUnary)))

private theorem rename_poly : ComputableInPolyTime rename encEqn encEqn := by
  let vars := encAffineEquation_vars_polyTime encNat (id' (encIn := encEqn))
  let rhs := encAffineEquation_rhs_polyTime encNat (id' (encIn := encEqn))
  exact encAffineEquation_mk_polyTime encNat ((map original_poly).comp vars) rhs

private theorem link_poly : ComputableInPolyTime
    (fun p : (Nat × List Nat) × (Eqn × Nat) => link (p.1.2,[]) p.1.1 p.2) encLink encEqn := by
  let ctx := fst (encPair encUnary encNames) encIndex
  let q := snd (encPair encUnary encNames) encIndex
  let vars := encAffineEquation_vars_polyTime encNat q.fst'
  have allowed := contains ((fst encLink encNat).fst'.snd') (snd encLink encNat)
  have rest := (map original_poly).comp (filterWithInput
    (test := fun (p : (Nat × List Nat) × (Eqn × Nat)) v => p.1.2.contains v) vars allowed)
  have name := coordinate_poly.comp (ctx.fst'.prod q.snd')
  exact encAffineEquation_mk_polyTime encNat (cons' name rest) (const false)

private theorem graph_poly : ComputableInPolyTime (fun p : Job × Equations => graph p.1.1 p.1.2.1 p.1.2.2 p.2)
    encRequest encSystem := by
  let p := fst encJob encSystem
  let f := fst encRequest encIndex
  have rows := (zipIdx encEqn).comp p.fst'
  have opts := (map rename_poly).comp (snd encJob encSystem)
  have tail := mapWithInput (f := fun (p : Job × Equations) q => link p.1.2.2 p.1.2.1 q) rows
    (link_poly.comp ((f.fst'.snd'.fst'.prod f.fst'.snd'.snd'.fst').prod (snd encRequest encIndex)))
  exact listAppend' opts tail

theorem image_poly : ComputableInPolyTime (fun p : Job × Equations => image p.1.1 p.1.2.1 p.1.2.2 p.2)
    encRequest encSystem := by
  let context := fst encJob encSystem
  have names := names_poly.comp (context.fst'.prod context.snd'.fst')
  have labels := AffineRows.labels_poly.comp graph_poly
  have live := contains (names.comp (fst encRequest encNat)) (snd encRequest encNat)
  have keep := filterWithInput (test := fun (p : Job × Equations) v => !(SignatureImage.names p.1.1 p.1.2.1).contains v)
    labels (bool_not.comp live)
  exact AffineRows.project_poly.comp (graph_poly.prod keep)

private theorem factor_poly : ComputableInPolyTime (fun p : Job => factor p.1 p.2.1 p.2.2) encJob encFactor := by
  let p := (id' (encIn := encJob))
  have names := names_poly.comp (p.fst'.prod p.snd'.fst')
  have choices := mapWithInput (f := fun (p : Job) F => image p.1 p.2.1 p.2.2 F) p.snd'.snd'.snd' image_poly
  exact names.prod choices

private theorem product_poly : ComputableInPolyTime (fun p : Equations × Body => product p.1 p.2) encBlock encBody := by
  let entry := encPair encFactor encUnary
  let rows := (zipIdx encFactor).comp (snd encSystem encBody)
  let ctx := fst encBlock entry
  let part := snd encBlock entry
  exact mapWithInput (f := fun (p : Equations × Body) (i : Factor × Nat) => factor p.1 i.2 i.1) rows
    (factor_poly.comp (ctx.fst'.prod (part.snd'.prod part.fst')))

private def guardRow (p : Body × (Eqn × Nat)) : Eqn :=
  ⟨p.1.zipIdx.map (fun f => coordinate f.2 p.2.2),p.2.1.rhs⟩

private theorem guardRow_poly : ComputableInPolyTime guardRow (encPair encBody encIndex) encEqn := by
  let arg := encPair encBody encIndex
  let part := encPair encFactor encUnary
  have factors := (zipIdx encFactor).comp (fst encBody encIndex)
  have key := (snd arg part).snd'.prod (fst arg part).snd'.snd'
  have vars := mapWithInput (f := fun (p : Body × (Eqn × Nat)) (f : Factor × Nat) => coordinate f.2 p.2.2)
    factors (coordinate_poly.comp key)
  have rhs := encAffineEquation_rhs_polyTime encNat (snd encBody encIndex).fst'
  exact encAffineEquation_mk_polyTime encNat vars rhs

private theorem guard_poly : ComputableInPolyTime (fun p : Equations × Body => guard p.1 p.2) encBlock encSystem := by
  have rows := (zipIdx encEqn).comp (fst encSystem encBody)
  exact mapWithInput (f := fun (p : Equations × Body) (q : Eqn × Nat) => guardRow (p.2,q)) rows
    (guardRow_poly.comp ((fst encBlock encIndex).snd'.prod (snd encBlock encIndex)))

private theorem support_poly : ComputableInPolyTime support encBody encNames := by
  unfold support
  exact flatMapWithInput (f := fun (_ : Body) (p : Factor) => p.1) (id' (encIn := encBody)) (snd encBody encFactor).fst'

private theorem complete_poly : ComputableInPolyTime (fun p : Equations × Body => complete p.1 p.2) encBlock encBody := by
  let part := snd encSystem encBody
  let labels := AffineRows.labels_poly.comp (fst encSystem encBody)
  let used := support_poly.comp part
  have inside := contains (used.comp (fst encBlock encNat)) (snd encBlock encNat)
  have keep := filterWithInput (test := fun (p : Equations × Body) v => !(support p.2).contains v)
    labels (bool_not.comp inside)
  have extra := keep.prod (const (encOut := encList encSystem) ([[]] : List Equations))
  exact listAppend' part (cons' extra (const ([] : Body)))

theorem compile_poly : ComputableInPolyTime (fun p : Equations × Body => compile p.1 p.2) encBlock encBlock :=
  (guard_poly.prod product_poly).comp ((fst encSystem encBody).prod complete_poly)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.compile_poly
