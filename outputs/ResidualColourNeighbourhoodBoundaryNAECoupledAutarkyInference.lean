import ResidualColourNeighbourhoodBoundaryNAECoupledAutarky

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky

open Cslib.Logic.PL Cslib.Complexity CappedCut
open GuidedAutarky (Names)
open TwoTerminal (mem_local outsideRows)

set_option maxRecDepth 21700
set_option maxHeartbeats 8500000

def overlap (f : Formula) (x y : Nat) : Formula := f.filter (fun r => carries x r && carries y r)

def rich (f : Formula) (x y : Nat) : Bool := decide (x < y) && decide (3 < (overlap f x y).distinctVars.length)

def propose (f : Formula) : Names := f.distinctVars.filter (fun x => f.distinctVars.any (rich f x))

def inferredReduce (f : Formula) : Formula := GuidedAutarky.reduce f (propose f)

private theorem mem_overlap {f : Formula} {x y : Nat} {r : Row} :
    r ∈ overlap f x y ↔ r ∈ f ∧ x ∈ r.map Prod.fst ∧ y ∈ r.map Prod.fst := by
  simp [overlap,carries,List.mem_filter,Bool.and_eq_true]

private theorem mem_vars_at {f : Formula} {r : Row} {x : Nat} (row : r ∈ f)
    (listed : x ∈ r.map Prod.fst) : x ∈ f.vars := by
  obtain ⟨l,member,coord⟩ := List.mem_map.mp listed
  exact CNF.mem_vars.mpr ⟨r,row,l.2,coord ▸ (l.eta ▸ member)⟩

theorem hub_live {pins cap : Nat} {f : Formula} {v : Nat} (near : v < hubCount pins) :
    v ∈ (coupled pins cap f).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  exact coupled_vars.mpr (ground_live pins cap f (by unfold offset; omega))

private theorem shifted_no_hub {pins cap : Nat} {f : Formula} {r : Row} (row : r ∈ shifted pins cap f)
    {v : Nat} (atRow : v ∈ r.map Prod.fst) : hubCount pins ≤ v :=
  worker_floor (List.mem_append_right _ (CNF.mem_distinctVars.mpr (mem_vars_at row atRow)))

private theorem odd_row {pins cap : Nat} {f : Formula} {r : Row} {i : Nat} (hi : i < pairCount pins)
    (row : r ∈ coupled pins cap f) (seen : 2*i+1 ∈ r.map Prod.fst) :
    ∃ w, r = spoke w i := by
  rcases List.mem_append.mp row with padRow | link
  · rcases List.mem_append.mp padRow with original | added
    · have no := shifted_no_hub original seen
      unfold hubCount at no
      omega
    · obtain ⟨x,used,spokes⟩ := List.mem_flatMap.mp added
      obtain ⟨j,index,rfl⟩ := List.mem_map.mp spokes
      have floor := worker_floor used
      unfold hubCount at floor
      simp only [spoke,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at seen
      have eq : j = i := by omega
      exact ⟨x,congrArg (spoke x) eq⟩
  · obtain ⟨j,_,k,_,_,rfl⟩ := mem_links.mp link
    simp only [spoke,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at seen
    have eq : j = i := by omega
    exact ⟨2*k,congrArg (spoke _) eq⟩

private theorem odd_rich_false (pins cap : Nat) (f : Formula) {i y : Nat} (hi : i < pairCount pins) :
    rich (coupled pins cap f) (2*i+1) y = false := by
  by_contra! passed
  have both := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false passed)
  have top : 2*i+1 < y := of_decide_eq_true both.1
  have many : 3 < (overlap (coupled pins cap f) (2*i+1) y).distinctVars.length := of_decide_eq_true both.2
  have cover : (overlap (coupled pins cap f) (2*i+1) y).distinctVars ⊆ [y,2*i,2*i+1] := by
    intro x member
    obtain ⟨r,listed,b,hasLit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp member)
    obtain ⟨raw,oddAt,otherAt⟩ := mem_overlap.mp listed
    obtain ⟨w,rfl⟩ := odd_row hi raw oddAt
    simp only [spoke,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at otherAt
    have eq : y = w := by omega
    subst w
    exact List.mem_map_of_mem (f := Prod.fst) hasLit
  have bound := (CNF.nodup_distinctVars _).length_le_of_subset cover
  simp at bound
  omega

theorem odd_guide_off (pins cap : Nat) (f : Formula) {i : Nat} (hi : i < pairCount pins) :
    GuidedAutarky.read (propose (coupled pins cap f)) (2*i+1) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨_,offer⟩ := List.mem_filter.mp (List.contains_iff_mem.mp yes)
  obtain ⟨y,_,good⟩ := List.any_eq_true.mp offer
  rw [odd_rich_false pins cap f hi] at good
  contradiction

private theorem rich_pair {pins cap : Nat} {f : Formula} {i : Nat} (enough : 1 ≤ pins)
    (hi : i < pairCount pins) :
    rich (coupled pins cap f) (2*i) (2*i+1) = true := by
  let u := hubCount pins
  let four := [u,u+1,2*i,2*i+1]
  have span : 1 < reserveCount pins cap := (show 1 < pins+1 by omega).trans_le (Nat.le_max_left ..)
  have u₀ : u ∈ reserves pins cap := mem_reserves.mpr ⟨le_rfl,by unfold u offset; omega⟩
  have u₁ : u+1 ∈ reserves pins cap := mem_reserves.mpr ⟨Nat.le_succ _,by unfold u offset; omega⟩
  have rows (x : Nat) (worker : x ∈ reserves pins cap) :
      spoke x i ∈ overlap (coupled pins cap f) (2*i) (2*i+1) := by
    apply mem_overlap.mpr
    exact ⟨pad_sub (mem_spoke (List.mem_append_left _ worker) hi),by simp [spoke],by simp [spoke]⟩
  have cover : four ⊆ (overlap (coupled pins cap f) (2*i) (2*i+1)).distinctVars := by
    intro x seen
    apply CNF.mem_distinctVars.mpr
    simp only [four,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact mem_vars_at (rows u u₀) (by simp [spoke])
    · exact mem_vars_at (rows (u+1) u₁) (by simp [spoke])
    · exact mem_vars_at (rows u u₀) (by simp [spoke])
    · exact mem_vars_at (rows u u₀) (by simp [spoke])
  have near : 2*i+1 < u := by unfold u hubCount; omega
  have fourUnique : four.Nodup := by
    have e₂ : u ≠ 2*i := by omega
    have e₃ : u ≠ 2*i+1 := by omega
    have e₄ : u+1 ≠ 2*i := by omega
    simp [four,e₂,e₃,e₄]
  have length := fourUnique.length_le_of_subset cover
  change 4 ≤ _ at length
  exact Bool.and_eq_true_iff.mpr ⟨by simp,by exact decide_eq_true (by omega)⟩

theorem even_guide_on (pins cap : Nat) (f : Formula) {i : Nat}
    (enough : 1 ≤ pins) (hi : i < pairCount pins) :
    GuidedAutarky.read (propose (coupled pins cap f)) (2*i) = true := by
  apply List.contains_iff_mem.mpr
  apply List.mem_filter.mpr
  have near (t : Nat) (le : t ≤ 2*i+1) : t < hubCount pins := by unfold hubCount; omega
  exact ⟨hub_live (near _ (by omega)),
    List.any_eq_true.mpr ⟨2*i+1,hub_live (near _ le_rfl),rich_pair enough hi⟩⟩

def hubScope (pins : Nat) : Names := List.range (hubCount pins)

theorem hub_safe (pins cap : Nat) (f : Formula) (enough : 1 ≤ pins) :
    GuidedAutarky.Safe (coupled pins cap f) (propose (coupled pins cap f)) (hubScope pins) := by
  intro r listed
  obtain ⟨used,l,live,inside⟩ := mem_local.mp listed
  have spokeRow : ∃ x i, i < pairCount pins ∧ r = spoke x i := by
    rcases List.mem_append.mp used with old | link
    · rcases List.mem_append.mp old with source | padding
      · have floor := shifted_no_hub source (List.mem_map_of_mem (f := Prod.fst) live)
        exact (Nat.not_lt_of_ge floor (List.mem_range.mp inside)).elim
      · obtain ⟨x,_,spokes⟩ := List.mem_flatMap.mp padding
        obtain ⟨i,index,rfl⟩ := List.mem_map.mp spokes
        exact ⟨x,i,List.mem_range.mp index,rfl⟩
    · obtain ⟨i,hi,j,_,_,rfl⟩ := mem_links.mp link
      exact ⟨2*j,i,hi,rfl⟩
  obtain ⟨x,i,hi,rfl⟩ := spokeRow
  have near (v : Nat) (le : v ≤ 2*i+1) : v ∈ hubScope pins := List.mem_range.mpr (by unfold hubCount; omega)
  have first : (2*i,true) ∈ GuidedAutarky.project (hubScope pins) (spoke x i) :=
    GuidedAutarky.mem_project.mpr ⟨by simp [spoke],near _ (by omega)⟩
  have second : (2*i+1,true) ∈ GuidedAutarky.project (hubScope pins) (spoke x i) :=
    GuidedAutarky.mem_project.mpr ⟨by simp [spoke],near _ le_rfl⟩
  exact (AffineSubsumption.mix_literals ..).mpr
    ⟨⟨_,first,by simpa [Literal.eval] using even_guide_on pins cap f enough hi⟩,
      ⟨_,second,by simpa [Literal.eval] using odd_guide_off pins cap f hi⟩⟩

theorem hubs_retained (pins cap : Nat) (f : Formula) (enough : 1 ≤ pins) :
    hubScope pins ⊆ GuidedAutarky.mask (coupled pins cap f) (propose (coupled pins cap f)) :=
  GuidedAutarky.mask_largest (hub_safe pins cap f enough) (fun _ listed => hub_live (List.mem_range.mp listed))

private theorem all_added_touch {pins cap : Nat} {f : Formula} {r : Row}
    (listed : r ∈ padding pins cap f ++ links pins) : ∃ l ∈ r, l.1 ∈ hubScope pins := by
  have row : ∃ x i, i < pairCount pins ∧ r = spoke x i := by
    rcases List.mem_append.mp listed with old | extra
    · obtain ⟨x,_,listed⟩ := List.mem_flatMap.mp old
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp listed
      exact ⟨x,i,List.mem_range.mp hi,rfl⟩
    · obtain ⟨i,hi,j,_,_,rfl⟩ := mem_links.mp extra
      exact ⟨2*j,i,hi,rfl⟩
  obtain ⟨x,i,hi,rfl⟩ := row
  exact ⟨(2*i,true),by simp [spoke], List.mem_range.mpr (by unfold hubCount; omega)⟩

theorem inferred_eliminates_added (pins cap : Nat) (f : Formula) (enough : 1 ≤ pins) :
    (inferredReduce (coupled pins cap f)).Sublist (shifted pins cap f) := by
  let g := coupled pins cap f
  let h := GuidedAutarky.mask g (propose g)
  change (((shifted pins cap f ++ padding pins cap f) ++ links pins).filter
    (fun r => !TwoTerminal.touches h r)).Sublist (shifted pins cap f)
  rw [List.append_assoc,List.filter_append]
  have none : ((padding pins cap f ++ links pins).filter (fun r => !TwoTerminal.touches h r)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r seen
    obtain ⟨listed,off⟩ := List.mem_filter.mp seen
    obtain ⟨l,live,hub⟩ := all_added_touch listed
    have touch : TwoTerminal.touches h r = true :=
      PrefixAutarky.touches_iff.mpr ⟨l,live,hubs_retained pins cap f enough hub⟩
    simp [touch] at off
  rw [none,List.append_nil]
  exact List.filter_sublist

theorem inferred_sat (f : Formula) : (inferredReduce f).NAESatisfiable ↔ f.NAESatisfiable :=
  GuidedAutarky.reduce_sat f (propose f)

#print axioms even_guide_on
#print axioms odd_guide_off
#print axioms hubs_retained
#print axioms inferred_eliminates_added
#print axioms inferred_sat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky
