import ResidualWideRelativeColourTwinCore

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph Colourable)
open ColourApexFold.SquareParityPadding (fromStandard fromStandard_exact fromStandard_scoped fromStandard_poly)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es

set_option maxHeartbeats 1700000

theorem keep_core_poly : ComputableInPolyTime keepCore N encBool :=
  bool_and' (binary_le' (const 6) id') (binary_lt' (binary_mod' id' (const 6)) (const 3))

theorem core_name_poly : ComputableInPolyTime coreName N N :=
  binary_sub' (binary_div' id' (const 6)) (const 1)

theorem strip_private_poly : ComputableInPolyTime stripPrivate G G := by
  let endpoints := bool_and' (keep_core_poly.comp (fst N N)) (keep_core_poly.comp (snd N N))
  let decode := (core_name_poly.comp (fst N N)).prod (core_name_poly.comp (snd N N))
  exact ((AutarkyProfile.dedup_poly N).comp ((map core_name_poly).comp
    ((filter keep_core_poly).comp (fst V Es)))).prod
    ((AutarkyProfile.dedup_poly E).comp ((map decode).comp ((filter endpoints).comp (snd V Es))))

theorem recover_core_poly : ComputableInPolyTime recoverCore G G :=
  strip_private_poly.comp ColourApexFold.OpenTwinQuotient.collapse_poly

/-- The same core can be emitted before padding whenever the original CNF is available. -/
def compactAttack (f : CNF Nat) : Graph := fromStandard (SAT.toThreeColoring f)

theorem compact_attack_poly : ComputableInPolyTime compactAttack encCNF G :=
  fromStandard_poly.comp SAT.computableInPolyTime_toThreeColoring

theorem compact_attack_exact (f : CNF Nat) : Colourable (compactAttack f) 3 ↔ f.Satisfiable :=
  (fromStandard_exact _).trans (SAT.toThreeColoring_mem_iff f)

theorem compact_attack_vertices (f : CNF Nat) (v : Nat) :
    v ∈ (recoverCore (attackGraph f)).1 ↔ v ∈ (compactAttack f).1 :=
  recovered_core_vertices

theorem compact_attack_edges (f : CNF Nat) (e : Edge) :
    e ∈ (recoverCore (attackGraph f)).2 ↔ e ∈ (compactAttack f).2 :=
  recovered_core_edges (fromStandard_scoped _)

theorem recovered_attack_exact (f : CNF Nat) :
    Colourable (recoverCore (attackGraph f)) 3 ↔ f.Satisfiable :=
  (recovered_core_exact (fromStandard_scoped _) 3).trans (compact_attack_exact f)

def collapsedAttack (f : CNF Nat) : Graph := ColourApexFold.OpenTwinQuotient.collapse (compactAttack f)

theorem collapsed_attack_poly : ComputableInPolyTime collapsedAttack encCNF G :=
  ColourApexFold.OpenTwinQuotient.collapse_poly.comp compact_attack_poly

theorem collapsed_attack_exact (f : CNF Nat) : Colourable (collapsedAttack f) 3 ↔ f.Satisfiable :=
  (ColourApexFold.OpenTwinQuotient.collapse_exact (fromStandard_scoped _) 3).trans (compact_attack_exact f)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
