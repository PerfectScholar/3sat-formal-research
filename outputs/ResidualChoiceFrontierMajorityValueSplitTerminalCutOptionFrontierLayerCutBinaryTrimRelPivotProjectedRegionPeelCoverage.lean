import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRegionPeel

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL
open Ports (Ends Names)

private theorem body_subset_of_rows {f g : Form} {inside : Names} (rows : f ⊆ g) :
    Ports.body f inside ⊆ Ports.body g inside := by
  intro r used
  obtain ⟨old,h⟩ := List.mem_filter.mp used
  exact List.mem_filter.mpr ⟨rows old,h⟩

theorem pick_of_region {limit : Nat} {j : Job} {p : Ends} {owned : Names}
    (offered : p ∈ portPairs j.2) (first : p.1 ∉ owned) (second : p.2 ∉ owned)
    (offBoard : ∀ x ∈ j.1.1.vars,x ∉ owned) (closed : Ports.Closed j.1.2 p owned)
    (small : owned.length ≤ limit)
    (free : p.1 = p.2 ∨ Pinned (Ports.body j.1.2 owned,p))
    {r : Triple} (used : r ∈ Ports.body j.1.2 owned) : (pick limit j).isSome = true := by
  obtain ⟨inRaw,marked⟩ := List.mem_filter.mp used
  obtain ⟨x,hx,xOwned⟩ := (Ports.touches_exact ..).mp marked
  have active : x ∈ Pivot.names j.1.2 := List.mem_flatMap.mpr ⟨r,inRaw,hx⟩
  have available : x ∈ Ports.interiorNames j.1.2 p :=
    Ports.mem_interiorNames.mpr ⟨active,fun e => first (e ▸ xOwned),fun e => second (e ▸ xOwned)⟩
  let inside := Ports.flood (Ports.interiorGraph j.1.2 p) (Ports.interiorNames j.1.2 p) x
  have member : inside ∈ Ports.parts j.1.2 p := Ports.parts_exact.mpr ⟨x,available,rfl⟩
  have region : IncidentEquality.LinearImage.IsolatedNames (j.1.2,p) p (· ∈ owned) := by
    have apart (v : Nat) (hv : v ∈ owned) : v ≠ p.1 ∧ v ≠ p.2 :=
      ⟨fun e => first (e ▸ hv),fun e => second (e ▸ hv)⟩
    refine ⟨apart,apart,fun row inF a ha privateA b hb => ?_⟩
    exact closed row (List.mem_filter.mpr ⟨inF,(Ports.touches_exact ..).mpr ⟨a,ha,privateA⟩⟩) b hb
  have within : inside ⊆ owned := region.flood_subset xOwned
  have live : r ∈ Ports.body j.1.2 inside :=
    List.mem_filter.mpr ⟨inRaw,(Ports.touches_exact ..).mpr
      ⟨x,hx,Ports.flood_exact.mpr ⟨available,.refl⟩⟩⟩
  have short : inside.dedup.length ≤ limit :=
    ((List.nodup_dedup _).length_le_of_subset (fun _ h => within (List.mem_dedup.mp h))).trans small
  have sub : Ports.body j.1.2 inside ⊆ Ports.body j.1.2 owned := Ports.Bundle.body_mono within
  have hasAll : p.1 = p.2 ∨ Pinned (Ports.body j.1.2 inside,p) := free.imp id (fun ⟨a,works,l,h⟩ =>
    ⟨a,fun row part => works row (sub part),l,h⟩)
  have hit := Ports.BoundedPhase.inspect_positive_of_model (q := (j.1.2,p))
    (fun empty => List.not_mem_nil (empty ▸ live)) short (Ports.parts_closed member) hasAll
  exact pick_possible offered member (Bool.and_eq_true_iff.mpr
    ⟨(boardClear_exact ..).mpr (fun v hv insideV => offBoard v hv (within insideV)),beq_iff_eq.mpr hit⟩)

theorem core_clears_region {limit : Nat} {s : State} {p : Ends} {owned : Names}
    (offered : p ∈ portPairs (Projected.keys s)) (first : p.1 ∉ owned) (second : p.2 ∉ owned)
    (offBoard : ∀ x ∈ s.1.vars,x ∉ owned) (closed : Ports.Closed s.2 p owned)
    (small : owned.length ≤ limit)
    (free : p.1 = p.2 ∨ Pinned (Ports.body s.2 owned,p)) :
    Ports.body (core limit s).2 owned = [] := by
  let j : Job := (s,Projected.keys s)
  let out := coreJob limit j
  have done : pick limit out = none := stop_after (by rfl)
  have invariant := iterate_invariant limit j s.2.length
  have keep : out.1.2.Sublist s.2 := invariant.2.1
  have book : out.2 = j.2 := invariant.2.2.1
  have base : out.1.1 = s.1 := invariant.1
  have subset := body_subset_of_rows (inside := owned) keep.subset
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r alive
  have live : r ∈ Ports.body out.1.2 owned := alive
  have found := pick_of_region (j := out) (p := p) (owned := owned)
    (by rw [book]; exact offered) first second
    (fun v hv => offBoard v (base ▸ hv))
    (fun row used v hx => closed row (subset used) v hx) small
    (free.imp id (fun ⟨a,models,h,l⟩ => ⟨a,fun row used => models row (subset used),h,l⟩))
    live
  simp [done] at found

theorem core_frame (limit : Nat) (s : State) : (core limit s).1 = s.1 :=
  (iterate_invariant limit (s,Projected.keys s) s.2.length).1

theorem core_rows (limit : Nat) (s : State) : (core limit s).2.Sublist s.2 :=
  (iterate_invariant limit (s,Projected.keys s) s.2.length).2.1

private theorem small_cycle_name {r : Triple} (used : r ∈ Pivot.cycle) {x : Nat}
    (name : x ∈ Pivot.rowNames r) : x < 7 := by
  have check : (Pivot.names Pivot.cycle).all (fun x => Decidable.decide (x < 7)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check x (List.mem_flatMap.mpr ⟨r,used,name⟩))

def cycleInterior (g : Nat → Nat) : Names := [2,3,4,5,6].map g

private theorem out_left {g : Nat → Nat} (injective : Function.Injective g) :
    g 0 ∉ cycleInterior g := by
  intro yes
  obtain ⟨x,listed,same⟩ := List.mem_map.mp yes
  rw [injective same] at listed
  contradiction

private theorem out_right {g : Nat → Nat} (injective : Function.Injective g) :
    g 1 ∉ cycleInterior g := by
  intro yes
  obtain ⟨x,listed,same⟩ := List.mem_map.mp yes
  rw [injective same] at listed
  contradiction

theorem renamed_cycle_erased (s : State) {g : Nat → Nat} (injective : Function.Injective g)
    (left : g 0 ∈ Projected.keys s) (right : g 1 ∈ Projected.keys s)
    (offBoard : ∀ x ∈ s.1.vars,x ∉ cycleInterior g)
    (shape : Ports.body s.2 (cycleInterior g) ⊆ Pivot.cycle.map (Pivot.rename g)) :
    Ports.body (core 5 s).2 (cycleInterior g) = [] := by
  have closed : Ports.Closed s.2 (g 0,g 1) (cycleInterior g) := by
    intro r used v listed
    obtain ⟨t,inCycle,rfl⟩ := List.mem_map.mp (shape used)
    change v ∈ (Pivot.rowNames t).map g at listed
    obtain ⟨k,inRow,rfl⟩ := List.mem_map.mp listed
    have small := small_cycle_name inCycle inRow
    by_cases at0 : k = 0
    · exact Or.inr (Or.inl (by simp [at0]))
    by_cases at1 : k = 1
    · exact Or.inr (Or.inr (by simp [at1]))
    apply Or.inl
    refine List.mem_map.mpr ⟨k,?_,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have model : Pinned (Ports.body s.2 (cycleInterior g),(g 0,g 1)) := by
    obtain ⟨lo,hi,source⟩ := AdjacentCycle.full_boundary true false
    let word := AdjacentCycle.extend true false
    let a := word ∘ Function.invFun g
    have reads (x : Nat) : a (g x) = word x := by
      simp [a,Function.leftInverse_invFun injective x]
    refine ⟨a,fun r used => ?_,(reads 0).trans lo,(reads 1).trans hi⟩
    obtain ⟨t,inCycle,rfl⟩ := List.mem_map.mp (shape used)
    simpa only [SignedSharing.rowHolds,Pivot.rename,Prod.fst,Prod.snd,reads] using source t inCycle
  exact core_clears_region (portPairs_exact.mpr ⟨left,right⟩)
    (out_left injective) (out_right injective) offBoard closed (by simp [cycleInterior]) (.inr model)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel
