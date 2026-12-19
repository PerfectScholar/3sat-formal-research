import ResidualTwoAnchorCube
import ResidualJointBoundaryUnateFourJointClosureHard

namespace CanonicalResidual.ThreeAnchorCube

open Cslib.Logic.PL Finset DistinctSupports
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18500

def ports : Finset Nat := {0,5,7}

def place (i k : Nat) : Nat := if k ∈ ports then k else 32*(i+1)+k

def copy (i : Nat) : CNF Nat := PortedCube.table.relabel (place i)

def table (n : Nat) : CNF Nat := (List.range n).flatMap copy

def stride (n : Nat) : Nat := 32*(n+1)

theorem port_range {v : Nat} (tag : v ∈ ports) : v < 27 := by
  simp [ports] at tag
  rcases tag with rfl | rfl | rfl <;> decide

theorem place_fixed (i : Nat) {k : Nat} (tag : k ∈ ports) : place i k = k :=
  ite_eq_left tag

theorem place_inj (i : Nat) : Function.Injective (place i) := by
  intro u v eq
  unfold place at eq
  split at eq <;> split at eq
  · exact eq
  · have lo := port_range (by assumption : u ∈ ports)
    omega
  · have lo := port_range (by assumption : v ∈ ports)
    omega
  · omega

theorem place_mod (i : Nat) {k : Nat} (small : k < 27) : place i k % 32 = k := by
  unfold place
  split <;> omega

theorem common_port {i j u v : Nat} (different : i ≠ j) (hu : u < 27) (hv : v < 27)
    (same : place i u = place j v) : place i u ∈ ports := by
  have sameLocal : u = v := by
    have eq := congrArg (· % 32) same
    simpa only [place_mod _ hu,place_mod _ hv] using eq
  subst v
  by_cases tag : u ∈ ports
  · rwa [place_fixed _ tag]
  · simp only [place,tag,ite_false] at same
    omega

theorem copy_row {n i : Nat} (hi : i < n) {r : Clause Nat} (hr : r ∈ PortedCube.table) :
    r.relabel (place i) ∈ table n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem hr⟩

theorem live {n i k : Nat} (hi : i < n) (hk : k < 27) : place i k ∈ (table n).vars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (PortedCube.table_live hk)
  exact CNF.mem_vars.mpr ⟨_,copy_row hi hr,b,List.mem_map_of_mem (f := Prod.map (place i) id) hl⟩

theorem var_origin {n v : Nat} (used : v ∈ (table n).vars) :
    ∃ i < n,∃ k < 27,v = place i k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inside
  obtain ⟨⟨k,c⟩,hs,same⟩ := List.mem_map.mp hl
  have bounds := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,c,hs⟩)
  exact ⟨i,List.mem_range.mp hi,k,bounds,(congrArg (fun l : Literal Nat => l.1) same).symm⟩

private theorem scope_bound {r : Clause Nat} (hr : r ∈ PortedCube.table) {v : Nat}
    (on : v ∈ support r) : v < 27 := by
  obtain ⟨⟨x,b⟩,hl,rfl⟩ := support_mem.mp on
  exact PortedCube.table_range (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

theorem row_has_at_most_one_port (r : Clause Nat) (hr : r ∈ PortedCube.table) :
    (support r ∩ ports).card ≤ 1 := by
  have all : PortedCube.table.all (fun r => decide ((support r ∩ ports).card ≤ 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r hr)

theorem linear (n : Nat) : HornPair.LinearThree (table n) := by
  let cp (i : Nat) := relabel_linear PortedCube.template.linear (place_inj i)
  constructor
  · intro r hr
    obtain ⟨i,_,found⟩ := List.mem_flatMap.mp hr
    exact (cp i).1 r found
  · intro r hr q hq ne
    obtain ⟨i,_,left⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,right⟩ := List.mem_flatMap.mp hq
    by_cases same : i = j
    · subst j
      exact (cp i).2 r left q right ne
    · obtain ⟨r,rLocal,rfl⟩ := List.mem_map.mp left
      obtain ⟨q,qLocal,rfl⟩ := List.mem_map.mp right
      rw [support_relabel,support_relabel]
      have sub : ((support r).image (place i) ∩ (support q).image (place j)) ⊆ support r ∩ ports := by
        intro x used
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp used).1
        obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp used).2
        have tag := common_port same (scope_bound rLocal ha) (scope_bound qLocal hb) eq.symm
        have aEq := place_inj i (place_fixed i tag)
        exact Finset.mem_inter.mpr ⟨aEq.symm ▸ ha,tag⟩
      exact (Finset.card_le_card sub).trans (row_has_at_most_one_port r rLocal)

theorem live_port {n : Nat} (positive : 0 < n) {k : Nat} (tag : k ∈ ports) : k ∈ (table n).vars := by
  rw [← place_fixed 0 tag]
  exact live positive (port_range tag)

theorem always_private_literal {r : Clause Nat} (hr : r ∈ PortedCube.table) :
    ∃ l ∈ r,l.1 ∉ ports ∧ PortedCube.model false l.1 = l.2 := by
  have all : PortedCube.table.all (fun r => r.any
      (fun l => decide (l.1 ∉ ports) && (PortedCube.model false l.1 == l.2))) = true := by decide +kernel
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r hr)
  exact ⟨l,hl,of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2⟩

def model (a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ ports then a v else PortedCube.model false (v % 32)

theorem model_fixed (a : Nat → Bool) {v : Nat} (tag : v ∈ ports) : model a v = a v := ite_eq_left tag

theorem all_ports_extend (n : Nat) (a : Nat → Bool) : (table n).eval (model a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp found
  obtain ⟨l,hl,off,hit⟩ := always_private_literal hq
  have small := PortedCube.table_range (CNF.mem_vars.mpr ⟨q,hq,l.2,hl⟩)
  have offImg : place i l.1 ∉ ports := by
    intro tag
    have eq := place_inj i (place_fixed i tag)
    exact off (eq ▸ tag)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(place i l.1,l.2),
    List.mem_map_of_mem (f := Prod.map (place i) id) hl,
    by simpa [Literal.eval,model,offImg,place_mod _ small] using hit⟩

theorem shape_template {n : Nat} (positive : 0 < n) : PortedLinearPadding.Template (stride n) (table n) := by
  refine ⟨by unfold stride; omega,linear n,live_port positive (k := 0) (by decide),?_,?_,?_⟩
  · intro v used
    obtain ⟨i,hi,k,hk,rfl⟩ := var_origin used
    unfold place stride
    split <;> omega
  · intro v used
    obtain ⟨i,hi,k,hk,rfl⟩ := var_origin used
    let incident := PortedCube.table.toFinset.filter (fun r => k ∈ support r)
    have inj : Function.Injective (Clause.relabel (place i)) := by
      apply List.map_injective_iff.mpr
      rintro ⟨x,a⟩ ⟨y,b⟩ eq
      change (place i x,a) = (place i y,b) at eq
      obtain ⟨names,signs⟩ := Prod.mk.inj eq
      exact Prod.ext (place_inj i names) signs
    have sub : incident.image (Clause.relabel (place i)) ⊆
        (table n).toFinset.filter (fun r => place i k ∈ support r) := by
      intro r hr
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨row,hit⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (copy_row hi (List.mem_toFinset.mp row)),
        by rw [support_relabel]; exact Finset.mem_image.mpr ⟨k,hit,rfl⟩⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj] at bound
    exact (PortedCube.template.dense k (PortedCube.table_live hk)).trans bound
  · intro v used b
    obtain ⟨i,hi,k,hk,rfl⟩ := var_origin used
    obtain ⟨r,hr,seen,all⟩ := PortedCube.template.signs k (PortedCube.table_live hk) b
    refine ⟨_,copy_row hi hr,List.mem_map_of_mem (f := Prod.map (place i) id) seen,?_⟩
    intro l used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    exact all q hq

theorem table_size (n : Nat) : (table n).length = 36*n := by
  simp [table,copy,CNF.relabel,List.length_flatMap,PortedCube.table_size,List.map_const',List.sum_replicate,Nat.mul_comm]

end CanonicalResidual.ThreeAnchorCube
