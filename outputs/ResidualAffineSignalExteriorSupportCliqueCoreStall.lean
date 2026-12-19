import ResidualAffineSignalExteriorSupportCliqueCoreEncoding
import ResidualAffineSignalExteriorSupportCliquePeelSchedule

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding

open Cslib Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open Lower (rail rail_coordinate rail_distinct)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_valid)

set_option maxRecDepth 7800
set_option maxHeartbeats 5400000

theorem padding_port {cap i : Nat} {f : CNF Nat} (legal : Legal f) (bounded : i < cap+3) (b : Bool) :
    rail (pad i) b ∈ viable (prepare cap f) :=
  (viable_port legal).mpr ⟨pad i,pad_key bounded,b,rfl⟩

private theorem two_keys_away (cap : Nat) (f : CNF Nat) (coordinate : Nat) :
    ∃ i ∈ keys cap f,∃ j ∈ keys cap f,i ≠ j ∧ coordinate ≠ i ∧ coordinate ≠ j := by
  have one : 1 ∈ keys cap f := pad_key (j := 0) (by omega)
  have three : 3 ∈ keys cap f := pad_key (j := 1) (by omega)
  have five : 5 ∈ keys cap f := pad_key (j := 2) (by omega)
  by_cases isOne : coordinate = 1
  · exact ⟨3,three,5,five,by decide,by omega,by omega⟩
  · by_cases isThree : coordinate = 3
    · exact ⟨1,one,5,five,by decide,isOne,by omega⟩
    · exact ⟨1,one,3,three,by decide,isOne,isThree⟩

theorem no_pivot {cap : Nat} {f : CNF Nat} (legal : Legal f) {v : Nat} (used : v ∈ viable (prepare cap f)) :
    ¬ Eligible (graph (prepare cap f)).1 (viable (prepare cap f)) v := by
  let ns := viable (prepare cap f)
  let es := (graph (prepare cap f)).1
  let near := neighbors ((es,ns),v)
  obtain ⟨i,hi,j,hj,different,farI,farJ⟩ := two_keys_away cap f (v/2)
  have live (i : Nat) (key : i ∈ keys cap f) (b : Bool) : rail i b ∈ ns := (viable_port legal).mpr ⟨i,key,b,rfl⟩
  have nearBoth (i : Nat) (key : i ∈ keys cap f) (off : v/2 ≠ i) (b : Bool) : rail i b ∈ near := by
    apply List.mem_filter.mpr
    refine ⟨live i key b,(adjacent_iff_owner legal used (live i key b)).mpr ?_⟩
    rwa [rail_coordinate]
  have refuse (i : Nat) (key : i ∈ keys cap f) : ¬ (CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.adjacent es (rail i false) (rail i true) = true) := by
    intro answer
    have differs := (adjacent_iff_owner legal (live i key false) (live i key true)).mp answer
    simp [rail_coordinate] at differs
  have refuseCut (i : Nat) (key : i ∈ keys cap f) (off : v/2 ≠ i) {u : Nat} (spare : u/2 ≠ i) :
      ¬ IsClique es (without (near,u)) := by
    intro valid
    have keep (b : Bool) : rail i b ∈ without (near,u) := mem_without.mpr ⟨nearBoth i key off b,fun equal =>
      spare ((congrArg (· / 2) equal.symm).trans (rail_coordinate i b))⟩
    exact refuse i key (valid _ (keep false) _ (keep true) (rail_distinct i))
  intro yes
  change IsClique es near ∨ ∃ u ∈ near,IsClique es (without (near,u)) at yes
  rcases yes with valid | ⟨u,_,cut⟩
  · exact refuse i hi (valid _ (nearBoth i hi farI false) _ (nearBoth i hi farI true) (rail_distinct i))
  · by_cases equal : u/2 = i
    · exact refuseCut j hj farJ (fun same => different (equal.symm.trans same)) cut
    · exact refuseCut i hi farI equal cut

theorem no_pick {cap : Nat} {f : CNF Nat} (legal : Legal f) :
    pick ((graph (prepare cap f)).1,viable (prepare cap f)) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro v used
  have impossible := no_pivot legal used
  cases found : options (((graph (prepare cap f)).1,viable (prepare cap f)),v) with
  | none => simp [atPivot,found]
  | some xs => exact (impossible ((options_iff _ _ _).mp (by simp [found]))).elim

theorem close_unchanged {cap : Nat} {f : CNF Nat} (legal : Legal f) :
    close (graph (prepare cap f),viable (prepare cap f)) = (viable (prepare cap f),false) := by
  unfold close
  refine Function.iterate_fixed ?_ _
  simp [step,no_pick legal]

theorem any_cover_large {cap : Nat} {f : CNF Nat} {xs : Names} (all : Hits (demands cap f) xs) : cap+3 ≤ xs.length := by
  let prefixKeys := (List.range (cap+3)).map pad
  have unique : prefixKeys.Nodup := List.nodup_range.map (fun x y h => by simp [pad] at h; omega)
  have represented : prefixKeys ⊆ xs.map (· / 2) := by
    intro j seen
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp seen
    have within : i < cap+3 := List.mem_range.mp h
    have band : chooseEither (pad i) ∈ demands cap f := band_present (pad_key within)
    obtain ⟨x,part,selected⟩ := all _ band
    obtain ⟨b,rfl⟩ := band_mem part
    exact List.mem_map.mpr ⟨rail (pad i) b,selected,rail_coordinate _ _⟩
  simpa [prefixKeys] using unique.length_le_of_subset represented

theorem no_small_hit {cap : Nat} {f : CNF Nat} : hit cap (graph (prepare cap f),viable (prepare cap f)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨xs,_,_,small,_,_,covers⟩ := (hit_exact _ _).mp yes
  have lower : cap+3 ≤ xs.length := any_cover_large covers
  omega

theorem has_next_clique {cap : Nat} {f : CNF Nat} (legal : Legal f) :
    large cap ((graph (prepare cap f)).1,viable (prepare cap f)) = true := by
  let choices := (List.range (cap+1)).map (fun i => rail (pad i) false)
  have inj (x y : Nat) (same : rail (pad x) false = rail (pad y) false) : x = y := by
    have eq := congrArg (· / 2) same
    rw [rail_coordinate,rail_coordinate] at eq
    unfold pad at eq
    omega
  have inside : choices ⊆ viable (prepare cap f) := by
    intro x seen
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp seen
    have size := List.mem_range.mp h
    exact padding_port legal (by omega) false
  refine (large_exact _ _).mpr ⟨choices,by simp [choices],inside,List.nodup_range.map inj,?_⟩
  intro x hx y hy distinct
  have eligible := (adjacent_iff_owner legal (inside hx) (inside hy)).mpr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  apply eligible
  rw [rail_coordinate,rail_coordinate]
  exact fun eq => distinct (congrArg (fun i => rail i false) eq)

theorem source_undecided {cap : Nat} {f : CNF Nat} (legal : Legal f) : solve cap (prepare cap f) = none := by
  have fit : fits (prepare cap f).1 = true := List.all_eq_true.mpr (fun r listed => decide_eq_true (board_binary _ r listed))
  have base : TwoSAT.solve (prepare cap f).1 = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨board_binary _,board_live _⟩
  have hasDemand : (prepare cap f).2.isEmpty = false := by
    have band : chooseEither (pad 0) ∈ (prepare cap f).2 := band_present (pad_key (by omega))
    cases h : (prepare cap f).2 with
    | nil => exact (List.not_mem_nil (h ▸ band)).elim
    | cons r rs => rfl
  have hasPort : (viable (prepare cap f)).isEmpty = false := by
    have port := padding_port (cap := cap) (i := 0) legal (by omega) false
    cases h : viable (prepare cap f) with
    | nil => exact (List.not_mem_nil (h ▸ port)).elim
    | cons r rs => rfl
  simp only [solve,fit,base,hasDemand,ite_true,Bool.false_eq_true,ite_false]
  change decideGraph cap (graph (prepare cap f),viable (prepare cap f)) = none
  rw [decideGraph,close_unchanged legal]
  simp [finishCore,CliquePeel.finish,hasPort,small,no_small_hit,has_next_clique legal]

theorem encode_undecided (cap : Nat) (f : CNF Nat) : solveCNF cap (encode cap f) = none := by
  rw [solveCNF,encode,rendered_recognizes,Option.bind_some]
  exact source_undecided (legalize_valid f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding
