import ResidualSeedAutarkyCompactBoundaryPair

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut.Controls

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open TwoTerminal (Names mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem discover_nodup seed_hit)
open CanonicalResidual.BinaryTorsoPath

set_option maxRecDepth 24500
set_option maxHeartbeats 7500000

/-- Two surviving choices of universal vertex rule out any single articulation. -/
theorem no_single_cut_of_linked {f : CNF Nat} (x y : Nat) (different : x ≠ y)
    (linked : ∀ v ∈ f.distinctVars,∃ r ∈ f,
      (x,true) ∈ r ∧ (y,true) ∈ r ∧ ∃ b : Bool,(v,b) ∈ r) :
    SeparatorProjection.attempt f = none := by
  unfold SeparatorProjection.attempt
  apply List.findSome?_eq_none_iff.mpr
  intro u _
  let k := if u = x then y else x
  have off : k ≠ u := by
    by_cases same : u = x
    · simp [k,same,different.symm]
    · simpa only [k,ite_eq_right same] using Ne.symm same
  let q := (f,u)
  have common (s : Names) (hs : s ∈ Articulation.regions q) : k ∈ s := by
    obtain ⟨v,onList,eq⟩ := Blocks.block_cases (discover_mem.mp hs)
    have touch : v ∈ s := eq ▸ seed_hit onList
    have used := ((Articulation.active_iff q v).mp onList).1
    obtain ⟨r,hr,mx,my,b,seen⟩ := linked v used
    have holds : (k,true) ∈ r := by by_cases h : u = x <;> simp [k,h,mx,my]
    exact Articulation.region_closed hs (mem_local.mpr ⟨hr,(v,b),seen,touch⟩) holds off
  have small : (Articulation.regions q).length ≤ 1 := by
    cases known : Articulation.regions q with
    | nil => decide
    | cons first rest =>
      have firstIn : first ∈ Articulation.regions q := by rw [known]; exact List.mem_cons_self
      have nodup : (Articulation.regions q).Nodup := discover_nodup (Articulation.query q)
      have bounded : (Articulation.regions q).length ≤ ([first] : List Names).length := by
        apply nodup.length_le_of_subset
        intro s hs
        exact List.mem_singleton.mpr (Articulation.regions_agree hs firstIn (common s hs) (common first firstIn))
      rwa [known] at bounded
  have no : ¬ 2 ≤ (SeparatorProjection.layout q).2.2.length := by
    change ¬ 2 ≤ ((Articulation.regions q).map _).length
    rw [List.length_map]
    omega
  unfold SeparatorProjection.both
  exact ite_eq_right no

private def connector (v : Nat) : Clause Nat := [(0,true),(11,true),(v,false)]

def parallelArms : CNF Nat :=
  (List.range' 1 10).map connector ++
  [[(4,true),(2,false)],[(4,false),(3,false)],[(1,false),(5,true)],
    [(9,true),(7,false)],[(9,false),(8,false)],[(6,false),(10,true)],
    [(1,false),(2,true),(3,true)],[(6,false),(7,true),(8,true)]]

theorem prior_misses : SeparatorProjection.attempt parallelArms = none := by
  apply no_single_cut_of_linked 0 11 (by decide)
  intro v hv
  have names : parallelArms.distinctVars = [0,11,1,2,3,4,5,6,7,8,9,10] := rfl
  rw [names] at hv
  have inF {j : Nat} (hj : j ∈ List.range' 1 10) : connector j ∈ parallelArms :=
    List.mem_append_left _ (List.mem_map_of_mem hj)
  rcases List.mem_cons.mp hv with rfl | other
  · exact ⟨connector 1,inF (by decide),by decide,by decide,true,by decide⟩
  · rcases List.mem_cons.mp other with rfl | core
    · exact ⟨connector 1,inF (by decide),by decide,by decide,true,by decide⟩
    · exact ⟨connector v,inF core,by simp [connector],by simp [connector],false,by simp [connector]⟩

theorem shares_three_phases :
    let plan := scheduled (layout (parallelArms,0,11))
    (plan.map fun s => s.2.length).sum = 8 ∧ (requests plan).length = 4 := by
  decide +kernel

theorem active_together :
    ∃ a : Nat → Bool,parallelArms.eval a = true ∧ a 1 = true ∧ a 6 = true := by
  exact ⟨fun v => ([0,1,3,5,6,8,10] : List Nat).contains v,by decide +kernel,rfl,rfl⟩

#print axioms no_single_cut_of_linked
#print axioms prior_misses
#print axioms shares_three_phases
#print axioms active_together

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut.Controls
