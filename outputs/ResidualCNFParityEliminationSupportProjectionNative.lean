import ResidualCNFParityEliminationSupportNative
import ResidualCNFParityEliminationSupportProjection

/-! Compile validated raw CNF to disjunctions of parity tests, charging the binary input. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)

abbrev encParityLiteral := encPair encSupportNames encBool
abbrev encParityRow := encList encParityLiteral
abbrev encParityCNF := encList encParityRow
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private theorem translateLit_poly :
    ComputableInPolyTime (fun p : SupportTable × Literal Nat => (supportAt p.1 p.2.1,p.2.2))
      (encPair encSupportTable encLit) encParityLiteral := by
  let lit := snd encSupportTable encLit
  exact (supportAt_poly.comp ((fst encSupportTable encLit).prod lit.fst')).prod lit.snd'

private theorem translateRow_poly :
    ComputableInPolyTime (fun p : SupportTable × Clause Nat => p.2.map fun l => (supportAt p.1 l.1,l.2))
      (encPair encSupportTable encRow) encParityRow :=
  mapWith (encP := encSupportTable) (encA := encLit) (encB := encParityLiteral) translateLit_poly
    (fst encSupportTable encRow) (snd encSupportTable encRow)

theorem translateBody_poly :
    ComputableInPolyTime (fun p : SupportTable × CNF Nat => translateBody p.1 p.2)
      (encPair encSupportTable encCNF) encParityCNF :=
  mapWith (encP := encSupportTable) (encA := encRow) (encB := encParityRow) translateRow_poly
    (fst encSupportTable encCNF) (snd encSupportTable encCNF)

set_option maxHeartbeats 850000 in
theorem compileBody_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => compileBody p.1 p.2) encProject encParityCNF := by
  have table := compileSupports_poly.comp (fst encDefinitions encCNF)
  exact (translateBody_poly.comp (table.prod strip_poly)).of_enc_eq (fun _ => rfl)

theorem discovered_present (f : CNF Nat) : header (discover f) ⊆ f := by
  intro r used
  obtain ⟨d,had,row⟩ := List.mem_flatMap.mp used
  exact (bindingPresent_iff ..).mp (List.mem_filter.mp had).2
    (List.mem_flatMap.mpr ⟨d,List.mem_singleton_self _,row⟩)

def compileVisible (f : CNF Nat) : Option ParityCNF :=
  let defs := discover f
  if checkAcyclic defs then some (compileBody defs f) else none

theorem compileVisible_exact (f : CNF Nat) {body : ParityCNF} (found : compileVisible f = some body)
    (a : Assignment) :
    parityEval body a = true ↔
      ∃ model : Assignment, f.eval model = true ∧ ∀ v, lookup (discover f) v = none → model v = a v := by
  unfold compileVisible at found
  dsimp only at found
  split at found
  · rename_i checked
    obtain rfl := Option.some.inj found
    obtain ⟨ports,key⟩ := (checkAcyclic_exact ..).mp checked
    exact compileBody_exact ports key (discovered_present f) a
  · cases found

set_option maxHeartbeats 850000 in
theorem compileVisible_poly : ComputableInPolyTime compileVisible encCNF (encOption encParityCNF) := by
  let raw := id' (encIn := encCNF)
  have known := checkAcyclic_poly.comp discover_poly
  have compile := compileBody_poly.comp (discover_poly.prod raw)
  exact (known.ite ((optionSome encParityCNF).comp compile) (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.compileVisible_exact
#print axioms CanonicalResidual.ParityElimination.compileVisible_poly
