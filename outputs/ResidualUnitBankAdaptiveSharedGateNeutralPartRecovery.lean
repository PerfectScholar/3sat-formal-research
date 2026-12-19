import ResidualUnitBankAdaptiveSharedGateNeutralPart
import ResidualUnitBankAdaptiveSharedGateTripartiteLeaf

/-! The graph-derived witnesses remove the private tripartite attachments.
The search is performed on the formula it receives, without a placement map. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart.Recovery

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local touches)
open BinaryTorsoPath.Articulation (regions region_closed region_excludes active_iff)
open Tripartite (address home gadget pad row sign InBlock)

set_option maxHeartbeats 2300000

def slots (v : Nat) : Names := (List.range 26).map fun k => address v (k+1)

theorem mem_slots {v x : Nat} : x ∈ slots v ↔ ∃ k,0 < k ∧ k < 27 ∧ x = address v k := by
  constructor
  · intro used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    exact ⟨j+1,by omega,by have := List.mem_range.mp hj; omega,rfl⟩
  · rintro ⟨k,positive,small,rfl⟩
    exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by congr 1; omega⟩

private theorem slot_off {v x : Nat} (used : x ∈ slots v) : x ≠ home v := by
  obtain ⟨k,pos,_,rfl⟩ := mem_slots.mp used
  unfold address
  omega

private theorem slot_block {v x : Nat} (used : x ∈ slots v) : InBlock v x := by
  obtain ⟨k,_,bound,eq⟩ := mem_slots.mp used
  exact ⟨k,bound,eq⟩

private theorem block_to_slot {v x : Nat} (owns : InBlock v x) (off : x ≠ home v) : x ∈ slots v := by
  obtain ⟨k,bound,eq⟩ := owns
  have nz : k ≠ 0 := fun zero => off (by simpa [zero,address] using eq)
  exact mem_slots.mpr ⟨k,Nat.pos_of_ne_zero nz,bound,eq⟩

private theorem touched {f : CNF Nat} {v : Nat} {r : Clause Nat} (used : r ∈ localRows (pad f) (slots v)) :
    r ∈ gadget v := by
  obtain ⟨listed,l,hl,near⟩ := mem_local.mp used
  rcases List.mem_append.mp listed with main | extra
  · obtain ⟨u,_,eq⟩ := Tripartite.main_lits main hl
    have own : InBlock v (home u) := eq ▸ slot_block near
    exact (slot_off near (eq.trans (congrArg home (Tripartite.block_root own)))).elim
  · obtain ⟨u,_,block⟩ := List.mem_flatMap.mp extra
    have eq := Tripartite.blocks_disjoint (Tripartite.gadget_lits block hl) (slot_block near)
    exact eq ▸ block

private theorem belongs_to_pad {f : CNF Nat} {v i j : Nat} (root : v ∈ f.distinctVars) (hi : i < 9) (hj : j < 9) :
    (row i j).relabel (address v) ∈ pad f :=
  Tripartite.gadget_in_pad root (List.mem_map_of_mem (Tripartite.mem_table.mpr ⟨i,hi,j,hj,rfl⟩))

private theorem in_row_A (v i j : Nat) :
    (address v (9+i),sign i j) ∈ (row i j).relabel (address v) := by simp [row,Clause.relabel]

private theorem in_row_B (v i j : Nat) :
    (address v (18+j),sign i j) ∈ (row i j).relabel (address v) := by simp [row,Clause.relabel]

private theorem in_row_C (v i j : Nat) :
    (address v ((i+j)%9),sign i j) ∈ (row i j).relabel (address v) := by simp [row,Clause.relabel]

private theorem root_live {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) : home v ∈ (pad f).distinctVars := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp root)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨r.relabel home,List.mem_append_left _ (List.mem_map_of_mem hr),b,List.mem_map_of_mem hb⟩)

def region (f : CNF Nat) (v : Nat) : Names :=
  TwoTerminal.SignedIncidence.Components.atSeed
    (BinaryTorsoPath.Articulation.query (pad f,home v)) (address v 9)

theorem recovers_region {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) :
    region f v ∈ regions (pad f,home v) ∧ region f v ⊆ slots v ∧ slots v ⊆ region f v := by
  let q : BinaryTorsoPath.Articulation.Query := (pad f,home v)
  let seed := address v 9
  let inner := region f v
  have seedSlot : seed ∈ slots v := mem_slots.mpr ⟨9,by decide,by decide,rfl⟩
  have seedLive : seed ∈ (pad f).distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨_,belongs_to_pad root (i := 0) (j := 0) (by decide) (by decide),sign 0 0,in_row_A v 0 0⟩)
  have active := (active_iff q seed).mpr ⟨seedLive,slot_off seedSlot⟩
  have listed : inner ∈ regions q := TwoTerminal.SignedIncidence.Components.discover_mem.mpr
    (TwoTerminal.SignedIncidence.Components.seed_catalogued active)
  have innerSeed : seed ∈ inner := TwoTerminal.SignedIncidence.Components.seed_hit active
  have stays {w : Nat} (walk : Relation.ReflTransGen
      (TwoTerminal.SignedIncidence.Components.hop (BinaryTorsoPath.Articulation.query q)) seed w) :
      w ∈ slots v := by
    induction walk with
    | refl => exact seedSlot
    | tail _ link earlier =>
      obtain ⟨live,r,hr,⟨b,hb⟩,⟨c,hc⟩⟩ := link
      have near : r ∈ localRows (pad f) (slots v) := mem_local.mpr ⟨hr,(_,b),hb,earlier⟩
      exact block_to_slot (Tripartite.gadget_lits (touched near) hc) ((active_iff q _).mp live).2
  have inside : inner ⊆ slots v := fun _ hw =>
    stays (TwoTerminal.SignedIncidence.Components.block_walk active (b := inner) rfl hw)
  have crosses {r : Clause Nat} {k l : Lit} (hr : r ∈ pad f) (hk : k ∈ r) (hl : l ∈ r)
      (atStart : k.1 ∈ inner) (atEnd : l.1 ∈ slots v) : l.1 ∈ inner :=
    region_closed listed (mem_local.mpr ⟨hr,k,hk,atStart⟩) hl (slot_off atEnd)
  have allB (j : Nat) (hj : j < 9) : address v (18+j) ∈ inner :=
    crosses (belongs_to_pad root (i := 0) (by decide) hj) (in_row_A v 0 j) (in_row_B v 0 j) innerSeed
      (mem_slots.mpr ⟨18+j,by omega,by omega,rfl⟩)
  have complete : slots v ⊆ inner := by
    intro w hw
    obtain ⟨k,pos,bound,rfl⟩ := mem_slots.mp hw
    by_cases inC : k < 9
    · have eq : (0+k)%9 = k := by omega
      have hl : (address v k,sign 0 k) ∈ (row 0 k).relabel (address v) := by
        have known := in_row_C v 0 k
        rwa [eq] at known
      exact crosses (belongs_to_pad root (i := 0) (by decide) inC) (in_row_A v 0 k) hl innerSeed hw
    · by_cases inA : k < 18
      · let i := k-9
        have hi : i < 9 := by dsimp [i]; omega
        have eq : 9+i = k := by dsimp [i]; omega
        have hl : (address v k,sign i 0) ∈ (row i 0).relabel (address v) := by
          have known := in_row_A v i 0
          rwa [eq] at known
        exact crosses (belongs_to_pad root hi (by decide)) (in_row_B v i 0) hl (allB 0 (by decide)) hw
      · have eq : 18+(k-18) = k := by omega
        rw [← eq]
        exact allB (k-18) (by omega)
  exact ⟨listed,inside,complete⟩

theorem region_size {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) : (region f v).length = 26 := by
  obtain ⟨listed,inside,every⟩ := recovers_region root
  have innerUnique := PhaseJoin.Cofactor.Blocks.block_unique
    (TwoTerminal.SignedIncidence.Components.discover_mem.mp listed)
  have outerUnique : (slots v).Nodup := by
    apply List.nodup_range.map
    intro k j eq
    have same := Tripartite.address_injective v eq
    omega
  have count : (slots v).length = 26 := by simp [slots]
  have eq := Nat.le_antisymm (innerUnique.length_le_of_subset inside) (outerUnique.length_le_of_subset every)
  exact eq.trans count

theorem full_region_exceeds_cap {cap : Nat} {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars)
    (small : cap < 26) : OneTerminalBatch.layout cap (pad f) (home v,region f v) = false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  have bound := ((OneTerminalBatch.layout_iff ..).mp passed).2.1
  rw [region_size root] at bound
  exact (Nat.not_le_of_gt small) bound

theorem recovered_rows {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) {r : Clause Nat} :
    r ∈ localRows (pad f) (region f v) ↔ r ∈ gadget v := by
  obtain ⟨_,inside,every⟩ := recovers_region root
  constructor
  · intro used
    obtain ⟨listed,l,hl,near⟩ := mem_local.mp used
    exact touched (mem_local.mpr ⟨listed,l,hl,inside near⟩)
  · intro used
    obtain ⟨source,hs,rfl⟩ := List.mem_map.mp used
    obtain ⟨i,hi,j,hj,rfl⟩ := Tripartite.mem_table.mp hs
    exact mem_local.mpr ⟨belongs_to_pad root hi hj,_,in_row_A v i j,
      every (mem_slots.mpr ⟨9+i,by omega,by omega,rfl⟩)⟩

private theorem only_A {v i j k : Nat} (lower : 9 ≤ k) (upper : k < 18)
    {b : Bool} (used : (address v k,b) ∈ (row i j).relabel (address v)) : k = 9+i := by
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp used
  have same : l.1 = k := Tripartite.address_injective v (congrArg Prod.fst eq)
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> omega

private theorem recovered_bit_A {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) {i : Nat} (hi : i < 9) :
    privateBit (neighbors (localRows (pad f) (region f v)) (address v 9)) (address v 9) (address v (9+i)) = true := by
  by_cases eq : i = 0
  · simp [privateBit,eq]
  have off : address v (9+i) ∉ neighbors (localRows (pad f) (region f v)) (address v 9) := by
    intro joined
    obtain ⟨r,hr,a,b,first,last⟩ := mem_neighbors.mp joined
    have inGadget := (recovered_rows root).mp hr
    obtain ⟨q,used,rfl⟩ := List.mem_map.mp inGadget
    obtain ⟨u,_,w,_,rfl⟩ := Tripartite.mem_table.mp used
    have firstA := only_A (k := 9) (by decide) (by decide) first
    have lastA := only_A (k := 9+i) (by omega) (by omega) last
    exact eq (by omega)
  simp [privateBit,off]

private theorem recovered_bit_B {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) {j : Nat} (hj : j < 9) :
    privateBit (neighbors (localRows (pad f) (region f v)) (address v 9)) (address v 9) (address v (18+j)) = false := by
  have inGadget : (row 0 j).relabel (address v) ∈ gadget v :=
    List.mem_map_of_mem (Tripartite.mem_table.mpr ⟨0,by decide,j,hj,rfl⟩)
  have joined : address v (18+j) ∈ neighbors (localRows (pad f) (region f v)) (address v 9) :=
    mem_neighbors.mpr ⟨_,(recovered_rows root).mpr inGadget,sign 0 j,sign 0 j,in_row_A v 0 j,in_row_B v 0 j⟩
  have noEq : address v (18+j) ≠ address v 9 := fun eq => by
    have := Tripartite.address_injective v eq
    omega
  simp [privateBit,joined,noEq]

theorem accepted_region {f : CNF Nat} {v : Nat} (root : v ∈ f.distinctVars) : region f v ∈ areas (pad f) := by
  obtain ⟨listed,_,all⟩ := recovers_region root
  have seed : address v 9 ∈ region f v := all (mem_slots.mpr ⟨9,by decide,by decide,rfl⟩)
  have yes : check (localRows (pad f) (region f v)) (home v) (address v 9) = true := by
    apply (check_exact ..).mpr
    intro b
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((recovered_rows root).mp hr)
    obtain ⟨i,hi,j,hj,rfl⟩ := Tripartite.mem_table.mp hq
    cases color : sign i j
    · refine (Clause.eval_eq_true_iff ..).mpr ⟨_,in_row_B v i j,?_⟩
      have off : address v (18+j) ≠ home v := slot_off (mem_slots.mpr ⟨18+j,by omega,by omega,rfl⟩)
      simpa [model,off,color] using recovered_bit_B root hj
    · refine (Clause.eval_eq_true_iff ..).mpr ⟨_,in_row_A v i j,?_⟩
      have off : address v (9+i) ≠ home v := slot_off (mem_slots.mpr ⟨9+i,by omega,by omega,rfl⟩)
      simpa [model,off,color] using recovered_bit_A root hi
  exact List.mem_flatMap.mpr ⟨home v,root_live root,List.mem_filter.mpr ⟨listed,List.any_eq_true.mpr ⟨_,seed,yes⟩⟩⟩

theorem contract_pad_sublist (f : CNF Nat) : (contract (pad f)).Sublist (f.relabel home) := by
  let removed := (areas (pad f)).flatten
  have absorbed : (f.distinctVars.flatMap gadget).filter (fun r => !touches removed r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,hv,inGadget⟩ := List.mem_flatMap.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inGadget
    obtain ⟨i,hi,j,hj,rfl⟩ := Tripartite.mem_table.mp hq
    have atRegion := (recovers_region hv).2.2 (mem_slots.mpr ⟨9+i,by omega,by omega,rfl⟩)
    have erased : address v (9+i) ∈ removed := List.mem_flatten.mpr ⟨_,accepted_region hv,atRegion⟩
    have hit := (TwoTerminal.touches_iff ..).mpr ⟨_,in_row_A v i j,erased⟩
    simp [hit]
  change (((f.relabel home) ++ f.distinctVars.flatMap gadget).filter (fun r => !touches removed r)).Sublist _
  rw [List.filter_append,absorbed,List.append_nil]
  exact List.filter_sublist

theorem contract_pad_saves (f : CNF Nat) :
    (contract (pad f)).length + 81 * f.numVars ≤ (pad f).length := by
  rw [Tripartite.pad_rows]
  exact Nat.add_le_add_right (by simpa [CNF.relabel] using (contract_pad_sublist f).length_le) _

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart.Recovery
