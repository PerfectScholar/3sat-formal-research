import ResidualTernaryContextControlsBarrier
import ResidualTernarySharedControlsCNF

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffinePropagationBarrier (lifted pickLiteral selector original_poly selector_poly pickLiteral_poly)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_poly legalize_valid legalize_exact)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev T := encPair L (encPair L L)
private abbrev R := encPair T (encPair N B)
private abbrev I := encPair C encUnary

private theorem lifted_poly (k : Nat) : ComputableInPolyTime
    (fun p : Clause Nat × Nat => lifted (pickLiteral p.1 k)) I L := by
  let atPos := (pickLiteral_poly k).comp (fst C encUnary)
  exact ((original_poly.comp atPos.fst').prod atPos.snd')

private theorem front_poly : ComputableInPolyTime gateFront I R := by
  let i := unary_to_binary.comp (snd C encUnary)
  let label := (binary_add' (binary_mul' (const 2) i) (const 1)).prod (const (encOut := B) false)
  let lit := (selector_poly 0).prod (const (encOut := B) true)
  let triple := (const (encIn := I) (encOut := L) (0,false)).prod ((lifted_poly 0).prod lit)
  exact triple.prod label

private theorem back_poly : ComputableInPolyTime gateBack I R := by
  let i := unary_to_binary.comp (snd C encUnary)
  let label := (binary_add' (binary_mul' (const 2) i) (const 2)).prod (const (encOut := B) false)
  let lit := (selector_poly 0).prod (const (encOut := B) false)
  exact (lit.prod ((lifted_poly 1).prod (lifted_poly 2))).prod label

theorem encode_poly : ComputableInPolyTime encode F encInput := by
  have one : ComputableInPolyTime gate I encInput :=
    cons' front_poly (cons' back_poly (const ([] : Input)))
  have rows := flatMapWithInput (f := fun (_ : CNF Nat) p => gate p) (zipIdx C)
    (one.comp (snd F I))
  exact cons' (const probeZero) (cons' (const probeOne) rows)

def prepare (f : CNF Nat) : Input := encode (legalize f)

theorem prepare_poly : ComputableInPolyTime prepare F encInput := encode_poly.comp legalize_poly

theorem prepare_exact (f : CNF Nat) : PreservesAll (prepare f) ↔ f ∉ ThreeSAT :=
  (encode_exact (legalize f) (legalize_valid f)).trans (not_congr (legalize_exact f))

structure Shape (f : Input) : Prop where
  live : (source f).Satisfiable
  shared : ∃ r ∈ f, ∃ s ∈ f, r ≠ s ∧ r.2.1 = s.2.1 ∧
    ∀ u ∈ f, ∀ v ∈ f, u ≠ v → u.2.1 = v.2.1 →
      ((u = r ∧ v = s) ∨ (u = s ∧ v = r))

theorem prepare_shape (f : CNF Nat) : Shape (prepare f) := by
  refine ⟨encode_satisfiable (legalize f) (legalize_valid f),?_⟩
  refine ⟨probeZero,by simp [prepare,encode],probeOne,by simp [prepare,encode],by decide,rfl,?_⟩
  exact fun u hu v hv apart same => one_shared_pair (legalize f) hu hv apart same

abbrev HardInput := {f : Input // Shape f}

def encHard : HardInput ↪ List Bool := (Function.Embedding.subtype _).trans encInput

def recognition : Set HardInput := {f | PreservesAll f.1}

def reduce (f : CNF Nat) : HardInput := ⟨prepare f,prepare_shape f⟩

theorem reduce_poly : ComputableInPolyTime reduce F encHard := prepare_poly.of_enc_eq (fun _ => rfl)

theorem recognition_hard : coNPHard encHard recognition :=
  ThreeSAT_npHard.compl.trans ⟨reduce,reduce_poly,fun f => (prepare_exact f).symm⟩

theorem P_eq_NP_of_exact_sharing (check : HardInput → Bool)
    (time : ComputableInPolyTime check encHard encBool)
    (correct : ∀ f, check f = true ↔ f ∈ recognition)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !check (reduce f))
  · exact bool_not.comp (time.comp reduce_poly)
  · intro f
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr ((correct _).trans (prepare_exact f))).trans not_not

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier
