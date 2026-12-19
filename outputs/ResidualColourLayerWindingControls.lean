import ResidualColourLayerWindingNative
import ResidualColourApexFoldControls

namespace CanonicalResidual.ColourApexFold.LayerWinding.Controls

open Cslib.Logic.PL PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

def cylinder (n h : Nat) : Graph :=
  PairQuotient.normalize (List.range (position n (h+1) 0 + 1),required n h)

def seven : Graph := cylinder 7 2
def five : Graph := cylinder 5 4

def opened (g : Graph) (e : Edge) : Graph := (g.1,g.2.filter (· != e))

def sevenOpen : Graph := opened seven (14,21)
def fiveOpen : Graph := opened five (20,25)

def sevenRaw : CNF Nat := ColourApexFold.Controls.graphRaw seven
def fiveRaw : CNF Nat := ColourApexFold.Controls.graphRaw five

private theorem rejects_of_shape {g : Graph} {n h : Nat} (w : n < g.1.length) (d : h < g.1.length)
    (certificate : shape g n h = true) : rejects g = true :=
  List.any_eq_true.mpr ⟨n,List.mem_range.mpr w,List.any_eq_true.mpr ⟨h,List.mem_range.mpr d,certificate⟩⟩

theorem seven_shape : shape seven 7 2 = true := by decide +kernel
theorem five_shape : shape five 5 4 = true := by decide +kernel

theorem seven_rejects : rejects seven = true := rejects_of_shape (by decide +kernel) (by decide +kernel) seven_shape

theorem five_rejects : rejects five = true := rejects_of_shape (by decide +kernel) (by decide +kernel) five_shape

private theorem read_seven : readGraph (Raw.decode sevenRaw) = some seven := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem read_five : readGraph (Raw.decode fiveRaw) = some five := by
  apply beq_iff_eq.mp
  decide +kernel

theorem seven_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width sevenRaw = some false := by
  simp only [solveCNF,attempt,read_seven,seven_rejects,ite_true,Option.orElse_some]

theorem five_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width fiveRaw = some false := by
  simp only [solveCNF,attempt,read_five,five_rejects,ite_true,Option.orElse_some]

def tableColour (cs : List (Fin 3)) (v : Nat) : Fin 3 := cs[v]?.getD 0

private theorem table_proper {g : Graph} {cs : List (Fin 3)}
    (good : g.2.all (fun e => tableColour cs e.1 != tableColour cs e.2) = true) : Colourable g 3 := by
  have edge (e : Edge) (occurs : e ∈ g.2) : tableColour cs e.1 ≠ tableColour cs e.2 :=
    bne_iff_ne.mp (List.all_eq_true.mp good e occurs)
  refine ⟨tableColour cs,fun u _ v _ joined => ?_⟩
  rcases adjacent_iff.mp joined with e | e
  · exact edge (u,v) e
  · exact (edge (v,u) e).symm

theorem seven_open_colourable : Colourable sevenOpen 3 :=
  table_proper (cs := [0,1,0,1,0,1,2,0,1,0,1,0,1,2,0,1,2,1,2,1,2,0]) (by decide +kernel)

theorem five_open_colourable : Colourable fiveOpen 3 :=
  table_proper (cs := [0,1,0,1,2,0,1,0,1,2,0,1,0,1,2,0,1,0,1,2,0,1,2,1,2,0]) (by decide +kernel)

theorem seven_open_passes : rejects sevenOpen = false :=
  Bool.eq_false_iff.mpr (fun hit => rejects_sound hit seven_open_colourable)

theorem five_open_passes : rejects fiveOpen = false :=
  Bool.eq_false_iff.mpr (fun hit => rejects_sound hit five_open_colourable)

end CanonicalResidual.ColourApexFold.LayerWinding.Controls
