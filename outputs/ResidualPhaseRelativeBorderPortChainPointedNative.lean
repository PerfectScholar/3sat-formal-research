import ResidualPhaseRelativeBorderPortChainPointed
import ResidualPhaseRelativeBorderPortChainSparseNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Pointed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Names := List Nat
abbrev WithPorts := Network × Names

def encodeNames : Names ↪ List Bool := encList encNat

def encodeWithPorts : WithPorts ↪ List Bool := encPair encodeNet encodeNames

def compileWithPorts (p : CNF Nat × Names) : WithPorts :=
  (network p.1,p.2.map (port p.1))

private theorem rename_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => rename p.1 p.2)
    (encPair encCNF encNat) encNat := by
  let K := encPair encNat (encPair encUnary encUnary)
  have copies : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.occurrenceCopies p.2)
      (encPair encCNF encNat) (encList K) := by
    fun_prop [CNF.occurrenceCopies]
  have fallback : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.2,0,0))
      (encPair encCNF encNat) K :=
    (snd encCNF encNat).prod ((const 0).prod (const 0))
  exact ThreeSATThree.computableInPolyTime_numberCopy.comp (listHeadDWithInput copies fallback)

theorem network_poly : ComputableInPolyTime network encCNF encodeNet :=
  raw_poly.comp computableInPolyTime_toThreeSATThree

attribute [local irreducible] rename toThreeSATThree

theorem port_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => port p.1 p.2)
    (encPair encCNF encNat) encNat := by
  have split : ComputableInPolyTime (fun p : CNF Nat × Nat => toThreeSATThree p.1)
      (encPair encCNF encNat) encCNF :=
    computableInPolyTime_toThreeSATThree.comp (fst encCNF encNat)
  have input : ComputableInPolyTime (fun p : CNF Nat × Nat => (toThreeSATThree p.1,rename p.1 p.2))
      (encPair encCNF encNat) (encPair encCNF encNat) := split.prod rename_poly
  have result := rename_poly.comp input
  exact result.of_enc_eq fun _ => rfl

theorem compileWithPorts_poly :
    ComputableInPolyTime compileWithPorts (encPair encCNF encodeNames) encodeWithPorts := by
  let f := fst encCNF encodeNames
  exact (network_poly.comp f).prod (mapWith port_poly f (snd encCNF encodeNames))

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Pointed
