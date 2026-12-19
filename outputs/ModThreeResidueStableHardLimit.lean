import ModThreeResidueStableHard

/-! The binary endpoint abstains on every nonempty member of this
family. One independent gate makes even the empty graph image nonempty. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard

open Cslib.Logic.PL Cslib.Complexity
open DenseCode (Supported width)

set_option maxHeartbeats 3900000
set_option maxRecDepth 21100

def proper (c : Cell) : Prop := c.x ≠ c.y ∧ c.x ≠ c.z ∧ c.y ≠ c.z

def filler (n : Nat) : Cell := ⟨n,n+1,n+2,0⟩

def paddedCells (q : ResidueReadouts.Input) : List Cell := cells q ++ [filler (width q)]

def paddedGraph (g : Graph) : List Cell := paddedCells (Hard.encode g)

def Stalls (cs : List Cell) : Prop :=
  cs ≠ [] ∧ (cs.map Alias.key).Nodup ∧ (∀ c ∈ cs,proper c) ∧
    Alias.Fixed.saturate cs = cs ∧ Alias.Fixed.finish cs = none

private theorem nonempty_source : ∀ p : F,(source p).isEmpty = false := by decide +kernel

theorem wide_emit {c : Cell} (good : proper c) : ∃ r ∈ Alias.emit c,r.length = 3 := by
  obtain ⟨xy,xz,yz⟩ := good
  have ready : Alias.emit c = Alias.ordinary c := by simp [Alias.emit,xy,xz,yz]
  rw [ready]
  have present : ∃ r,r ∈ source c.pole := by
    cases h : source c.pole with
    | nil => simpa [h] using nonempty_source c.pole
    | cons s ss => exact ⟨s,by simp⟩
  obtain ⟨s,hs⟩ := present
  have used : s.relabel (Alias.pickPort c) ∈ Alias.ordinary c := List.mem_map_of_mem hs
  refine ⟨_,used,?_⟩
  rw [Clause.length_relabel]
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
  rfl

theorem finish_stalled {cs : List Cell} (distinct : (cs.map Alias.key).Nodup)
    {c : Cell} (used : c ∈ cs) (good : proper c) : Alias.Fixed.finish cs = none := by
  obtain ⟨r,hr,len⟩ := wide_emit good
  cases result : Alias.Fixed.finish cs with
  | none => rfl
  | some b =>
    have yes : (Alias.Fixed.finish cs).isSome = true := by simp [result]
    have thin := (Alias.Fixed.finish_available cs).mp yes
    have before := List.mem_flatMap.mpr ⟨c,used,hr⟩
    rw [saturation_of_stable (stable_of_distinct distinct)] at thin
    have no := thin r before
    omega

theorem cells_finish_none {q : ResidueReadouts.Input} (good : Supported q) (nonempty : cells q ≠ []) :
    Alias.Fixed.finish (cells q) = none := by
  cases h : cells q with
  | nil => exact (nonempty h).elim
  | cons c tail =>
    have used : c ∈ cells q := by rw [h]; simp
    have result := finish_stalled (distinct_supports good) used (cells_scoped good c used).2.2.2
    simpa only [h] using result

private theorem filler_scoped (n : Nat) : Scoped (n+3) (filler n) := by
  unfold Scoped filler
  dsimp only
  omega

theorem padded_scoped {q : ResidueReadouts.Input} (good : Supported q) :
    ∀ c ∈ paddedCells q,Scoped (width q+3) c := by
  intro c used
  rcases List.mem_append.mp used with old | fresh
  · obtain ⟨x,y,z,eqs⟩ := cells_scoped good c old
    exact ⟨by omega,by omega,by omega,eqs⟩
  · obtain rfl := List.mem_singleton.mp fresh
    exact filler_scoped _

theorem padded_valid {q : ResidueReadouts.Input} (good : Supported q) :
    Valid (width q+3) (paddedCells q) := by
  intro k fit
  apply padded_scoped good
  unfold readCell
  rw [List.getD_eq_getElem _ _ fit]
  exact List.getElem_mem _

theorem padded_distinct {q : ResidueReadouts.Input} (good : Supported q) :
    ((paddedCells q).map Alias.key).Nodup := by
  rw [paddedCells,List.map_append,List.map_singleton]
  apply List.nodup_append.mpr
  refine ⟨distinct_supports good,by simp,?_⟩
  intro k used other hother same
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  obtain rfl := List.mem_singleton.mp hother
  have perm := (Alias.key_exact _ _).mp same
  have hit : width q ∈ Alias.ports c :=
    perm.mem_iff.mpr (by simp [Alias.ports,filler])
  obtain ⟨x,y,z,_⟩ := cells_scoped good c hc
  simp only [Alias.ports,List.mem_cons,List.not_mem_nil,or_false] at hit
  omega

theorem padded_satisfies {q : ResidueReadouts.Input} (good : Supported q) :
    (∃ a : Nat → Bool,Alias.Models (paddedCells q) a) ↔ ∃ a : Nat → Bool,Alias.Models (cells q) a := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a,fun c hc => model c (List.mem_append_left _ hc)⟩
  · rintro ⟨a,model⟩
    let n := width q
    let b (i : Nat) := if i < n then a i else i == n+2
    refine ⟨b,fun c used => ?_⟩
    rcases List.mem_append.mp used with old | fresh
    · obtain ⟨x,y,z,_⟩ := cells_scoped good c old
      change c.x < n at x
      change c.y < n at y
      change c.z < n at z
      simpa [Alias.Holds,b,x,y,z] using model c old
    · obtain rfl := List.mem_singleton.mp fresh
      change Allowed 0 (b n) (b (n+1)) (b (n+2))
      have low : b n = false := by simp [b]
      have middle : b (n+1) = false := by simp [b,show ¬n+1<n by omega]
      have top : b (n+2) = true := by simp [b,show ¬n+2<n by omega]
      rw [low,middle,top]
      decide +kernel

theorem padded_stalls {q : ResidueReadouts.Input} (good : Supported q) : Stalls (paddedCells q) := by
  have nd := padded_distinct good
  have used : filler (width q) ∈ paddedCells q := List.mem_append_right _ (by simp)
  refine ⟨by simp [paddedCells],nd,fun c h => (padded_scoped good c h).2.2.2,
    saturation_of_stable (stable_of_distinct nd),?_⟩
  exact finish_stalled nd used (filler_scoped (width q)).2.2.2

theorem padded_graph_exact (g : Graph) :
    (∃ a : Nat → Bool,Alias.Models (paddedGraph g) a) ↔ g ∈ ThreeColoring :=
  (padded_satisfies (DenseCode.graph_supported g)).trans (graph_exact g)

theorem padded_graph_assembled (g : Graph) :
    (assemble (width (Hard.encode g)+3) (paddedGraph g)).OneSatisfiable ↔ g ∈ ThreeColoring := by
  have valid := padded_valid (DenseCode.graph_supported g)
  exact (assembled_exact valid).trans
    ((exists_congr (Alias.models_accepts (paddedGraph g))).symm.trans (padded_graph_exact g))

theorem padded_graph_stalls (g : Graph) : Stalls (paddedGraph g) :=
  padded_stalls (DenseCode.graph_supported g)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard
