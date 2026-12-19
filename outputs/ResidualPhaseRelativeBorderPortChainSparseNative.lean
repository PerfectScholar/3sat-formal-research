import ResidualPhaseRelativeBorderPortChainSparse
import ResidualPhaseRelativeBorderPortChainNative
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NeutralCycle (Gate)

private abbrev C := encCNF
private abbrev V := encNat
private abbrev G := encodeGate
private abbrev S := encodeRegion
private abbrev E := encodeNet

set_option maxHeartbeats 1200000

theorem merge_poly : ComputableInPolyTime merge E S := by
  let part := encPair S encUnary
  let tag := unary_to_binary.comp ((fst part G).snd')
  let gate := snd part G
  have tagged : ComputableInPolyTime (fun p : (List Gate × Nat) × Gate => tagPrivate p.1.2 p.2)
      (encPair part G) G :=
    (binary_pair' tag gate.fst').prod ((binary_pair' tag gate.snd'.fst').prod gate.snd'.snd')
  have copy := mapWithInput
    (f := fun (p : List Gate × Nat) g => tagPrivate p.2 g) (fst S encUnary) tagged
  exact (flatten G).comp ((map copy).comp (zipIdx S))

private theorem clauseCopies_poly : ComputableInPolyTime clauseCopies C C := by
  fun_prop [clauseCopies]

private theorem cycleCopies_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => cycleCopies p.1 p.2) (encPair C V) C := by
  fun_prop [cycleCopies,CNF.occurrenceCopies]

private theorem occurrenceCheck_poly : ComputableInPolyTime occurrenceCheck C encBool := by
  fun_prop [occurrenceCheck]

theorem raw_poly : ComputableInPolyTime raw C E := by
  have front := (map bundle_poly).comp clauseCopies_poly
  have cycle := merge_poly.comp ((map bundle_poly).comp cycleCopies_poly)
  have back := mapWithInput (f := cycleRegion) (CNF.computableInPolyTime_distinctVars V) cycle
  exact listAppend' front back

theorem compile_poly : ComputableInPolyTime compile C E :=
  (bool_and' (computableInPolyTime_all_length_le 3) occurrenceCheck_poly).ite raw_poly
    (const [bundle []])

theorem boundarySAT_npComplete : NPComplete encodeInput boundarySAT := by
  let target (f : CNF Nat) : Input := ⟨compile f,compile_valid f⟩
  have native : ComputableInPolyTime target C encodeInput := compile_poly.of_enc_eq (fun _ => rfl)
  have front : PolyTimeReducible C encodeInput ThreeSATThree boundarySAT :=
    ⟨target,native,fun f => (compile_exact f).symm⟩
  have project : ComputableInPolyTime (fun p : Input => p.val) encodeInput E := by
    obtain ⟨_,_,code⟩ := (id' : ComputableInPolyTime id E E).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encodeInput E boundarySAT rawBoundarySAT :=
    ⟨Subtype.val,project,fun _ => Iff.rfl⟩
  have inNP : rawBoundarySAT ∈ NP E := ⟨Polynomial.X,verify,verify_poly,isVerifier⟩
  exact ⟨PolyTimeReducible.mem_NP back inNP,ThreeSATThree_npComplete.2.trans front⟩

theorem P_eq_NP_of_boundary_solver (ask : Input → Bool)
    (native : ComputableInPolyTime ask encodeInput encBool)
    (correct : ∀ x, ask x=true ↔ Feasible x.val)
    {A : Type} (encoding : A ↪ List Bool) : P encoding=NP encoding :=
  boundarySAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun x => (correct x).symm⟩) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse
