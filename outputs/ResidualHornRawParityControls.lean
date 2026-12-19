import ResidualHornRawParityNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity

open Cslib.Logic.PL Cslib.Complexity
open PositiveDefects.OrientedHorn (extract prepare)
open Cofactor.HornBlock.Orientation (Renamable)

set_option maxHeartbeats 2200000
set_option maxRecDepth 19500

theorem fromClique_entry (q : CliqueInstance) :
    ∃ b, runCNF q.m (fromClique q) = some b ∧ (b = true ↔ q ∈ Clique) := by
  let f := fromClique q
  let p := extract f
  have within : (prepare p).1.length ≤ q.m := fromClique_parameter q
  have horn : (prepare p).2.IsHorn := fromClique_horn q
  have renamable : Renamable (prepare p).2 := by
    refine ⟨fun _ => false,fun c hc => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have noFlip : PolarityChange.lit (fun _ => false) = id := by
      funext l
      cases l
      rfl
    simpa [PolarityChange.row,noFlip] using horn r hr
  have first : ∃ b, runMixed q.m p = some b := by
    by_cases live : XORSAT.solve p.1 = true
    · obtain ⟨b,hb⟩ := process_total within renamable
      exact ⟨b,by simpa [runMixed,live] using hb⟩
    · exact ⟨false,by simp [runMixed,live]⟩
  obtain ⟨b,hb⟩ := first
  have strict : runMixed q.m (extract (fromClique q)) = some b := hb
  have result : runCNF q.m (fromClique q) = some b := by simp [runCNF,strict]
  have sat : q ∈ Clique ↔ (fromClique q).Satisfiable :=
    (fromClique_exact q).trans (and_iff_right (fromClique_width q))
  exact ⟨b,result,(runCNF_exact result).trans sat.symm⟩

private def satisfiable : CliqueInstance := ⟨⟨[5,9],[]⟩,1⟩
private def unsatisfiable : CliqueInstance := ⟨⟨[5],[]⟩,2⟩

theorem raw_controls :
    rawParameter (fromClique satisfiable) = 1 ∧
    rawParameter (fromClique unsatisfiable) = 2 ∧
    runCNF 1 (fromClique satisfiable) = some true ∧
    runCNF 2 (fromClique unsatisfiable) = some false := by
  decide +kernel

private def emptyOdd : Mixed := ([⟨[],true⟩],[])

theorem empty_odd_controls :
    rawParameter (raw emptyOdd) = 0 ∧ runCNF 0 (raw emptyOdd) = some false := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity
