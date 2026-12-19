import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathArity
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Comb

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph adjacent)
open ColourApexFold.DegreeAttachment (attach old_adjacent_exact source_vertex)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def spine (n : Nat) : List Nat := (List.range n).map stem

def held (n : Nat) (p : List Pin) : Request :=
  (attach 4 (graph n),p,spine n)

private theorem stem_listed {n i : Nat} (small : i < n) : stem i ∈ (graph n).1 := by
  change stem i ∈ List.range (3*n)
  apply List.mem_range.mpr
  unfold stem
  omega

private theorem stays_adjacent {n u v : Nat} (hu : u ∈ (graph n).1) (hv : v ∈ (graph n).1) :
    adjacent (attach 4 (graph n)) u v = adjacent (graph n) u v :=
  Bool.eq_iff_iff.mpr (old_adjacent_exact
    (ColourApexFold.ApexLift.below_bound hu) (ColourApexFold.ApexLift.below_bound hv))

theorem spine_topology (n : Nat) : topology (attach 4 (graph n)) (spine n) = true := by
  apply (topology_exact _ _).mpr
  constructor
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact source_vertex (stem_listed (List.mem_range.mp hi))
  · intro i hi j hj
    have ni : i < n := by simpa [spine] using hi
    have nj : j < n := by simpa [spine] using hj
    have left : (spine n)[i] = stem i := by simp [spine]
    have right : (spine n)[j] = stem j := by simp [spine]
    rw [left,right,stays_adjacent (stem_listed ni) (stem_listed nj),stem_adjacent_exact]
    refine ⟨?_,?_⟩
    · by_cases same : i = j
      · exact Or.inl same
      · right
        unfold stem
        omega
    · omega

theorem spine_external {n : Nat} (positive : 0 < n) {p : List Pin} (sub : p ⊆ pins n) :
    external (attach 4 (graph n)) (spine n) p = true := by
  apply (external_exact _ _ _).mpr
  intro x hx
  obtain ⟨old,notStem⟩ := pin_listed positive (sub hx)
  refine ⟨source_vertex old,?_⟩
  intro h
  obtain ⟨i,_,same⟩ := List.mem_map.mp h
  rw [← same,stem] at notStem
  exact notStem (by omega)

theorem padded_path_exact {n : Nat} (positive : 0 < n) {p : List Pin} (sub : p ⊆ pins n) :
    CompatibleWalk (held n p) ↔ Extends (attach 4 (graph n)) p := by
  rw [padding_exact positive sub,path_masks_exact positive sub]
  have unaffected (i : Nat) (hi : i < n) (c : Color) :
      openAt (attach 4 (graph n)) p (stem i) c = openAt (graph n) p (stem i) c := by
    apply Bool.eq_iff_iff.mpr
    simp only [open_iff]
    constructor <;> intro agree x hx
    · simpa only [stays_adjacent (stem_listed hi) (pin_listed positive (sub hx)).1] using agree x hx
    · simpa only [stays_adjacent (stem_listed hi) (pin_listed positive (sub hx)).1] using agree x hx
  simp only [CompatibleWalk,held,spine,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  constructor
  · rintro ⟨f,allowed,walk⟩
    exact ⟨f,fun i hi => by simpa only [unaffected i hi] using allowed i hi,walk⟩
  · rintro ⟨f,allowed,walk⟩
    exact ⟨f,fun i hi => by rw [unaffected i hi]; exact allowed i hi,walk⟩

theorem audited_full_declines_extension {n : Nat} (large : 2 ≤ n) (even : n % 2 = 0) :
    audited (held n (pins n)) = some false := by
  have pos : 0 < n := by omega
  have sub : pins n ⊆ pins n := fun _ h => h
  apply (audited_exact _ _).mpr
  refine ⟨spine_topology n,spine_external pos sub,?_⟩
  have no : ¬ CompatibleWalk (held n (pins n)) :=
    fun h => all_pins_fail large even ((padding_exact pos sub).mp ((padded_path_exact pos sub).mp h))
  simp [no]

theorem audited_smaller_extends {n : Nat} (large : 2 ≤ n) (even : n % 2 = 0)
    {p : List Pin} (sub : p ⊆ pins n) (small : p.length < n+2) :
    audited (held n p) = some true := by
  have pos : 0 < n := by omega
  have good := (padding_exact pos sub).mpr (small_subpins_extend large even sub small)
  apply (audited_exact _ _).mpr
  exact ⟨spine_topology n,spine_external pos sub,by simp [(padded_path_exact pos sub).mpr good]⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Comb
