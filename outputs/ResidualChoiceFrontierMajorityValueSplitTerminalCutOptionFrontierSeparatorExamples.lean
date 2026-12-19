import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierComponentsGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Examples

open Frontier.Components (part_tag_constant)
open IncidentEquality.Batch (lookup renameQuery)
open SignedSharing (Triple)

set_option maxHeartbeats 1200000

private abbrev pins : Ports.Ends := (0,1)

private def arm (center i : Nat) : Triple := (center,2*i+3,2*i+4)

private def arms (center n : Nat) : Query := ((List.range n).map (arm center),pins)

def hub (n : Nat) : Query := arms 2 n

private def tag (x : Nat) : Nat := (x-3)/2

private theorem tag_left (i : Nat) : tag (2*i+3) = i := by unfold tag; omega
private theorem tag_right (i : Nat) : tag (2*i+4) = i := by unfold tag; omega

private theorem side_of_name {center i x : Nat} (other : x ≠ center)
    (present : x ∈ Pivot.rowNames (arm center i)) : x = 2*i+3 ∨ x = 2*i+4 := by
  simp only [arm,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at present
  exact present.resolve_left other

private theorem tag_of_name {center i x : Nat} (other : x ≠ center)
    (present : x ∈ Pivot.rowNames (arm center i)) : tag x = i := by
  rcases side_of_name other present with h | h
  · rw [h,tag_left]
  · rw [h,tag_right]

theorem hub_one_whole_region {n : Nat} (nonempty : 0 < n) :
    ∃ region ∈ Ports.parts (hub n).1 (hub n).2, Ports.body (hub n).1 region = (hub n).1 := by
  have used : arm 2 0 ∈ (hub n).1 := List.mem_map_of_mem (List.mem_range.mpr nonempty)
  have node : 2 ∈ Pivot.names (hub n).1 := List.mem_flatMap.mpr ⟨_,used,by simp [arm,Pivot.rowNames]⟩
  have seed : 2 ∈ Ports.interiorNames (hub n).1 (hub n).2 :=
    Ports.mem_interiorNames.mpr ⟨node,show (2 : Nat) ≠ 0 by decide,show (2 : Nat) ≠ 1 by decide⟩
  obtain ⟨region,part,includes⟩ := Ports.part_of_name seed
  refine ⟨region,part,List.filter_eq_self.mpr ?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact (Ports.touches_exact ..).mpr ⟨2,by simp [arm,Pivot.rowNames],includes⟩

theorem pinned_arms_local_bound {center n : Nat} (portCenter : center = 0 ∨ center = 1)
    {region : List Nat} (inParts : region ∈ Ports.parts (arms center n).1 (arms center n).2) :
    (Ports.body (arms center n).1 region).length ≤ 1 := by
  have other {x : Nat} (p : x ≠ 0) (q : x ≠ 1) : x ≠ center := by
    rcases portCenter with rfl | rfl
    · exact p
    · exact q
  have same (r : Triple) (seen : r ∈ (arms center n).1)
      (x : Nat) (hx : x ∈ Pivot.rowNames r) (y : Nat) (hy : y ∈ Pivot.rowNames r)
      (x0 : x ≠ 0) (x1 : x ≠ 1) (y0 : y ≠ 0) (y1 : y ≠ 1) : tag x = tag y := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    exact (tag_of_name (other x0 x1) hx).trans (tag_of_name (other y0 y1) hy).symm
  obtain ⟨seed,_,constant⟩ := part_tag_constant (arms center n) tag same inParts
  have sub : Ports.body (arms center n).1 region ⊆ [arm center (tag seed)] := by
    intro r used
    obtain ⟨under,near⟩ := List.mem_filter.mp used
    obtain ⟨x,hx,inRegion⟩ := (Ports.touches_exact ..).mp near
    obtain ⟨_,ne0,ne1⟩ := Ports.parts_interior inParts inRegion
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp under
    have idEq : i = tag seed := (tag_of_name (other ne0 ne1) hx).symm.trans (constant x inRegion)
    rw [idEq]
    exact List.mem_cons_self
  have injective : Function.Injective (arm center) := by
    intro i j equal
    have eq := congrArg (fun r : Triple => r.2.1) equal
    change 2*i+3 = 2*j+3 at eq
    omega
  have distinct : (arms center n).1.Nodup := List.nodup_range.map injective
  exact (distinct.filter _).length_le_of_subset sub

private theorem rename_hub_arm (b : Bool) (i : Nat) :
    Pivot.rename (lookup [(2,port pins b)]) (arm 2 i) = arm (port pins b) i := by
  simp [Pivot.rename,arm,lookup]

theorem hub_conditioned (n : Nat) (b : Bool) :
    conditioned (hub n) [2] [b] = arms (port pins b) n := by
  unfold conditioned labels renameQuery
  change (((List.range n).map (arm 2)).map (Pivot.rename (lookup [(2,port pins b)])),
    lookup [(2,port pins b)] 0,lookup [(2,port pins b)] 1) = arms (port pins b) n
  simp [arms,List.map_map,Function.comp_apply,rename_hub_arm,lookup]

theorem hub_slice_part_size (n : Nat) (b : Bool) {region : List Nat}
    (inParts : region ∈ Ports.parts (conditioned (hub n) [2] [b]).1 (conditioned (hub n) [2] [b]).2) :
    (Ports.body (conditioned (hub n) [2] [b]).1 region).length ≤ 1 := by
  rw [hub_conditioned] at inParts ⊢
  apply pinned_arms_local_bound _ inParts
  cases b <;> simp [port]

theorem hub_pinned (n : Nat) : Pinned (hub n) := by
  refine ⟨fun x => x != 1,?_,rfl,rfl⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact Or.inl (by simp [arm])

theorem hub_decided (n : Nat) : solve 2 1 (hub n) [2] = some true := by
  have namesEq : boundaryNames (hub n) [2] = [2] := rfl
  have room : (boundaryNames (hub n) [2]).length ≤ 1 := by rw [namesEq]; decide
  have size : ∀ w ∈ casesAt 1 (boundaryNames (hub n) [2]), let q := conditioned (hub n) (boundaryNames (hub n) [2]) w;
      ∀ region ∈ Ports.parts q.1 q.2,(Ports.body q.1 region).length ≤ 1 := by
    rw [namesEq]
    intro w used
    change w ∈ [[false],[true]] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact fun _ h => hub_slice_part_size n false h
    · exact fun _ h => hub_slice_part_size n true h
  obtain ⟨answer,ok⟩ := solve_total_at_part_size room (by decide : 2^1 ≤ 2) size
  rwa [(solve_sound ok).mpr (hub_pinned n)] at ok

theorem hub_auto_decided {n : Nat} (nonempty : 0 < n) : autoSolve 2 (hub n) = some true := by
  have row : arm 2 0 ∈ (hub n).1 := List.mem_map_of_mem (List.mem_range.mpr nonempty)
  have used : 2 ∈ Pivot.names (hub n).1 := List.mem_flatMap.mpr ⟨_,row,by simp [arm,Pivot.rowNames]⟩
  obtain ⟨answer,hit⟩ := autoSolve_total_at_name used ⟨true,hub_decided n⟩
  rwa [(autoSolve_sound hit).mpr (hub_pinned n)] at hit

def conflict : Query := ([(2,0,0),(2,1,1)],0,1)

private theorem conflict_local (i : Bool) : Pinned ([(2,port pins i,port pins i)],pins) := by
  cases i
  · refine ⟨fun x => x == 0,?_,rfl,rfl⟩
    intro r hr
    have same : r = (2,1,1) := by simpa [port] using hr
    exact same.symm ▸ Or.inl rfl
  · refine ⟨fun x => x != 1,?_,rfl,rfl⟩
    intro r hr
    have same : r = (2,0,0) := by simpa [port] using hr
    exact same.symm ▸ Or.inl rfl

theorem conflict_is_genuine :
    (∀ i : Bool,Pinned ([(2,port pins i,port pins i)],pins)) ∧ ¬ Pinned conflict := by
  refine ⟨conflict_local,?_⟩
  rintro ⟨a,model,yes,no⟩
  have hi : a 2 = a 0 := (model (2,0,0) (by simp [conflict])).elim id id
  have lo : a 2 = a 1 := (model (2,1,1) (by simp [conflict])).elim id id
  exact Bool.noConfusion (yes.symm.trans (hi.symm.trans (lo.trans no)))

theorem conflict_decided : solve 4 1 conflict [2] = some false := by
  have small : (boundaryNames conflict [2]).length ≤ 1 := by decide +kernel
  have all : ∀ w ∈ casesAt 1 (boundaryNames conflict [2]),
      ∃ value, Components.solve 4 (conditioned conflict (boundaryNames conflict [2]) w) = some value := by
    intro word _
    apply Components.solve_total_at_part_size (k := 2) (by decide)
    intro region _
    apply (List.length_filter_le ..).trans
    unfold conditioned renameQuery conflict
    rw [List.length_map]
    decide
  obtain ⟨answer,hit⟩ := solve_total small all
  cases answer
  · exact hit
  · exact (conflict_is_genuine.2 ((solve_sound hit).mp rfl)).elim

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Examples
