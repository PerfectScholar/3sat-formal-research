import ResidualCNFParityEliminationWidthTwoImage
import ResidualCNFParityEliminationWidthTwoNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! The actual raw-CNF compiler image remains NP-hard when every residual row is short. -/
namespace CanonicalResidual.ParityElimination.WidthTwo

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)

private theorem freeName_poly : ComputableInPolyTime freeName encNat encNat :=
  binary_add' (binary_mul' (const 2) id') (const 6)

private theorem pairBinding_poly : ComputableInPolyTime (fun p : Nat × Nat => pairBinding p.1 p.2)
    (encPair encNat encNat) encBinding := by
  let u := fst encNat encNat
  let v := snd encNat encNat
  have ordered := binary_le' u v
  have lo : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) (encPair encNat encNat) encNat := by
    simpa only [min_def] using ite_decide ordered u v
  have hi : ComputableInPolyTime (fun p : Nat × Nat => max p.1 p.2) (encPair encNat encNat) encNat := by
    simpa only [max_def] using ite_decide ordered v u
  let key := binary_add' (binary_mul' (const 2) (binary_pair' lo hi)) (const 7)
  exact key.prod ((freeName_poly.comp lo).prod (freeName_poly.comp hi))

private theorem nameAt_poly (i : Nat) :
    ComputableInPolyTime (fun names : List Nat => names[i]?.getD 0) encSupportNames encNat := by
  simpa only [List.getD_eq_getElem?_getD] using
    listGetDWithInput (id' (encIn := encSupportNames)) (const (encOut := encUnary) i) (0 : Nat)

attribute [local irreducible] pairBinding

set_option maxHeartbeats 1200000 in
private theorem bindingAt_poly :
    ComputableInPolyTime (fun names : List Nat => pairBinding (names[0]?.getD 0) (names[1]?.getD 0))
      encSupportNames encBinding := by
  have reads := (nameAt_poly 0).prod (nameAt_poly 1)
  have computed := pairBinding_poly.comp reads
  exact computed.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 1200000 in
private theorem extraBinding_poly : ComputableInPolyTime extraBinding encParityLiteral encDefinitions := by
  let names := fst encSupportNames encBool
  let two := decide_eq' ((length_list encNat).comp names) (const 2)
  have emit := cons' (bindingAt_poly.comp names) (const ([] : List Binding))
  apply (two.ite emit (const ([] : List Binding))).of_enc_eq
  rintro ⟨names,bit⟩
  match names with
  | [] | [_] | [_,_] | _::_::_::_ => rfl

private theorem imageDefinitions_poly : ComputableInPolyTime imageDefinitions encParityCNF encDefinitions := by
  have names := flatten encParityLiteral
  have defs := flatMapWithInput (f := fun (_ : ParityCNF) l => extraBinding l) names
    (extraBinding_poly.comp (snd encParityCNF encParityLiteral))
  exact listAppend' (const (cancelDefinitions 1)) defs

set_option maxHeartbeats 1200000 in
private theorem materialName_poly : ComputableInPolyTime materialName encSupportNames encNat := by
  let count := length_list encNat
  let one := decide_eq' count (const 1)
  let two := decide_eq' count (const 2)
  let existing := freeName_poly.comp (nameAt_poly 0)
  let gate := (fst encNat (encPair encNat encNat)).comp bindingAt_poly
  apply (one.ite existing (two.ite gate (const (cancelOutput 0)))).of_enc_eq
  intro names
  match names with
  | [] | [_] | [_,_] | _::_::_::_ => rfl

private theorem materialLiteral_poly :
    ComputableInPolyTime materialLiteral encParityLiteral BatchBinary.encLit :=
  (materialName_poly.comp (fst encSupportNames encBool)).prod (snd encSupportNames encBool)

theorem materialize_poly : ComputableInPolyTime materialize encParityCNF encCNF :=
  listAppend' (header_poly.comp imageDefinitions_poly) (map (map materialLiteral_poly))

def recompile (f : ParityCNF) : ParityCNF := (compileVisible (materialize f)).getD []

theorem recompile_poly : ComputableInPolyTime recompile encParityCNF encParityCNF := by
  have emit := compileVisible_poly.comp materialize_poly
  have get := optionElimWithInput (body := fun (_ : ParityCNF) (g : ParityCNF) => g)
    emit (const ([] : ParityCNF)) (snd encParityCNF encParityCNF)
  exact get.of_enc_eq (fun f => by
    simp only [recompile,Function.comp_apply]
    cases compileVisible (materialize f) <;> rfl)

theorem recompile_eq {f : ParityCNF} (shape : Shape f) :
    recompile f = compileBody (imageDefinitions f) (materialize f) := by
  simp [recompile,materialize_compile shape]

theorem recompile_reached {f : ParityCNF} (shape : Shape f) :
    compileVisible (materialize f) = some (recompile f) := by
  rw [recompile_eq shape,materialize_compile shape]

theorem recompile_sat {f : ParityCNF} (shape : Shape f) :
    (∃ a : Assignment, parityEval (recompile f) a = true) ↔ ∃ a : Assignment, parityEval f a = true := by
  rw [recompile_eq shape]
  exact materialize_compiled_sat shape

def reduceToImage (f : CNF Nat) : ParityCNF := recompile (reduceThree f)

theorem reduceToImage_poly : ComputableInPolyTime reduceToImage encCNF encParityCNF :=
  recompile_poly.comp reduceThree_poly

theorem reduceToImage_reached (f : CNF Nat) :
    compileVisible (materialize (reduceThree f)) = some (reduceToImage f) :=
  recompile_reached (reduceThree_shape f)

theorem reduceToImage_shape (f : CNF Nat) : Shape (reduceToImage f) := by
  rw [reduceToImage,recompile_eq (reduceThree_shape f)]
  exact materialize_compiled_shape (reduceThree_shape f)

theorem reduceToImage_sat (f : CNF Nat) :
    (∃ a : Assignment, parityEval (reduceToImage f) a = true) ↔ f ∈ ThreeSAT :=
  (recompile_sat (reduceThree_shape f)).trans (reduceThree_sat f)

def ReachedShort (g : ParityCNF) : Prop :=
  Shape g ∧ ∃ raw : CNF Nat, (∀ row ∈ raw, row.length ≤ 3) ∧ compileVisible raw = some g

theorem recompile_short {f : ParityCNF} (shape : Shape f) : ReachedShort (recompile f) := by
  refine ⟨?_,materialize f,materialize_width shape,recompile_reached shape⟩
  rw [recompile_eq shape]
  exact materialize_compiled_shape shape

theorem reduceToImage_short (f : CNF Nat) : ReachedShort (reduceToImage f) := recompile_short (reduceThree_shape f)

def CompiledShortSAT : Set ParityCNF := {g | ReachedShort g ∧ ∃ a : Assignment, parityEval g a = true}

theorem compiledShortSAT_hard : NPHard encParityCNF CompiledShortSAT :=
  ThreeSAT_npHard.trans ⟨reduceToImage,reduceToImage_poly,fun f =>
    ⟨fun sat => ⟨reduceToImage_short f,(reduceToImage_sat f).mpr sat⟩,
      fun sat => (reduceToImage_sat f).mp sat.2⟩⟩

theorem P_eq_NP_of_reachedShort_decider (ask : ParityCNF → Bool)
    (native : ComputableInPolyTime ask encParityCNF encBool)
    (exactOnImage : ∀ f, ReachedShort f → (ask f = true ↔ ∃ a : Assignment, parityEval f a = true))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToImage) (native.comp reduceToImage_poly)
    (fun f => (exactOnImage _ (reduceToImage_short f)).trans (reduceToImage_sat f)) enc

end CanonicalResidual.ParityElimination.WidthTwo

#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.recompile_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.reduceToImage_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.compiledShortSAT_hard
#print axioms CanonicalResidual.ParityElimination.WidthTwo.P_eq_NP_of_reachedShort_decider
