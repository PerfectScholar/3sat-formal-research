import ResidualSplitShape

/-! Fetch the six planted signed pairs from exact clause membership. -/
namespace CanonicalResidual.SplitSigns

open Finset Cslib.Logic.PL GridBarrier Phase

private theorem near_active (f : Key) {v : Nat} (near : v < 18) : v ∈ vars (split f) := by
  rw [same_names]
  exact Separator.range_in_base f (Finset.mem_range.mpr near)

private theorem probe_active (f : Key) (v : Nat) (near : 19 ≤ v) (far : v ≤ 21) :
    v ∈ vars (split f) := by
  rw [same_names]
  have root : 2 ∈ vars (Separator.seed f) :=
    Obligation.sourceRoots_seed f (Finset.mem_insert_self _ _)
  let i : Fin 9 := ⟨v-18,by omega⟩
  have eq : shift 2 i.val = v := by change 9*2+(v-18) = v; omega
  exact eq ▸ Obligation.cell_in_base f root i

private theorem read_link {f : Key} {a b v : Nat} {s : Bool} (order : a < b)
    (thirdB : v ≠ b) (far : 18 ≤ v) (seen : busRow a b v s ∈ links f) :
    ∃ i : Fin 3, (a,b) = (lo s i,hi s i) := by
  obtain ⟨t,i,w,_,_,_,eq⟩ := mem_links.mp seen
  have positive := lo_small t i
  have negative := hi_small t i
  have literal : (v,s) ∈ busRow (lo t i) (hi t i) w t := eq.symm ▸ (by simp [busRow])
  simp only [busRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at literal
  have matched : v = w ∧ s = t := by
    rcases literal with ⟨a,_⟩ | ⟨b,_⟩ | both
    · omega
    · omega
    · exact both
  obtain ⟨rfl,rfl⟩ := matched
  have left : (a,true) ∈ busRow (lo s i) (hi s i) v s := eq.symm ▸ (by simp [busRow])
  have right : (b,true) ∈ busRow (lo s i) (hi s i) v s := eq.symm ▸ (by simp [busRow])
  simp only [busRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at left right
  have ordered : lo s i < hi s i := by simp [hi]
  have x : a = lo s i := by omega
  have y : b = hi s i := by omega
  exact ⟨i,Prod.ext x y⟩

private theorem distant_pair_impossible {f : Key} {a b : Nat} {s : Bool}
    (wire : SignedBroadcast (split f) a b s) (left : 18 ≤ a) (right : 18 ≤ b) : False := by
  have xa : 1 ≠ a := by omega
  have xb : 1 ≠ b := by omega
  have row := wire.2.2.2 1 (near_active f (by decide)) xa xb
  have literal : (1,s) ∈ busRow a b 1 s := by simp [busRow]
  rcases classify row with source | ⟨r,tile⟩ | link | guard
  · obtain ⟨v,e⟩ := Grids.source_literal source literal
    change 1 = 9*(v+2) at e
    omega
  · have near := ((grid_row_info tile).2 (1,s) literal).1
    have far := ((grid_row_info tile).2 (a,true) (by simp [busRow])).2
    change 9*r ≤ 1 at near
    change a < 9*r+9 at far
    omega
  · obtain ⟨t,i,v,_,_,_,eq⟩ := mem_links.mp link
    have one : (lo t i,true) ∈ busRow a b 1 s := eq ▸ (by simp [busRow])
    have two : (hi t i,true) ∈ busRow a b 1 s := eq ▸ (by simp [busRow])
    simp only [busRow,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at one two
    have order : lo t i < hi t i := by simp [hi]
    have near := lo_small t i
    have high := hi_small t i
    omega
  · obtain ⟨v,used,r,root,eq⟩ := mem_guards.mp guard
    have one : (1,s) ∈ Obligation.guard v r := eq.symm ▸ literal
    simp only [Obligation.guard,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at one
    have high := Obligation.sourceRoots_ge root
    have forbidden : 1 ∉ endpoints := by decide
    rcases one with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · exact forbidden (e.symm ▸ used)
    · change 1 = 9*r+4 at e
      omega
    · change 1 = 9*r+5 at e
      omega

theorem signed_edges (f : Key) (s : Bool) :
    SignedPlan.edges (split f) s = (Finset.univ : Finset (Fin 3)).image (fun i => (lo s i,hi s i)) := by
  ext ⟨a,b⟩
  constructor
  · intro seen
    obtain ⟨order,wire⟩ := SignedPlan.edge_spec.mp seen
    have outside : ∃ v : Nat, 19 ≤ v ∧ v ≤ 21 ∧ v ≠ a ∧ v ≠ b := by
      by_contra missing
      have e19 : 19 = a ∨ 19 = b := by by_contra h; exact missing ⟨19,by omega⟩
      have e20 : 20 = a ∨ 20 = b := by by_contra h; exact missing ⟨20,by omega⟩
      have e21 : 21 = a ∨ 21 = b := by by_contra h; exact missing ⟨21,by omega⟩
      omega
    obtain ⟨v,near,far,va,vb⟩ := outside
    have row := wire.2.2.2 v (probe_active f v near far) va vb
    have literal : (v,s) ∈ busRow a b v s := by simp [busRow]
    rcases classify row with source | ⟨r,tile⟩ | link | guard
    · obtain ⟨w,eq⟩ := Grids.source_literal source literal
      change v = 9*(w+2) at eq
      omega
    · have inBlock := (grid_row_info tile).2 (v,s) literal
      have index : r = 2 := by change 9*r ≤ v ∧ v < 9*r+9 at inBlock; omega
      have left := ((grid_row_info tile).2 (a,true) (by simp [busRow])).1
      have right := ((grid_row_info tile).2 (b,true) (by simp [busRow])).1
      exact (distant_pair_impossible wire (by omega) (by omega)).elim
    · obtain ⟨i,eq⟩ := read_link order vb (by omega) link
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩
    · obtain ⟨a,anchor,r,root,eq⟩ := mem_guards.mp guard
      rw [← eq] at literal
      simp only [Obligation.guard,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at literal
      have small := end_small a anchor
      have large := Obligation.sourceRoots_ge root
      rcases literal with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩
      · omega
      · change v = 9*r+4 at eq
        omega
      · change v = 9*r+5 at eq
        omega
  · intro seen
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp seen
    cases eq
    exact SignedPlan.edge_spec.mpr ⟨by simp [hi],has_broadcast f s i⟩

def phase : Row := endpoints.image fun v => (v,true)

theorem plan_split (f : Key) : SignedPlan.plan (split f) = phase := by
  rw [SignedPlan.plan,signed_edges,signed_edges]
  decide

end CanonicalResidual.SplitSigns

#print axioms CanonicalResidual.SplitSigns.signed_edges
#print axioms CanonicalResidual.SplitSigns.plan_split
