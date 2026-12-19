import ResidualOneTerminalBatchNative
import ResidualFourLiteralCollapseBalancedNative

/-! The one-boundary batch contracts the balanced blocks using incidence, with no supplied partition. -/
namespace CanonicalResidual.OneTerminalBatch.BalancedRecovery

open Cslib.Logic.PL
open DenseLinearPadding (home localName)
open CanonicalResidual.FourLiteralCollapse
open TwoTerminal (Names localRows outsideRows touches)
open DistinctSupports (support_mem)

set_option maxHeartbeats 1350000

theorem discovery_bound (cap : Nat) (f : CNF Nat) :
    (discover cap f).Nodup ∧ (discover cap f).length ≤ f.numVars ^ 2 := by
  refine ⟨List.nodup_dedup _,?_⟩
  unfold discover
  apply (List.dedup_sublist _).length_le.trans
  simp [seeds,List.length_flatMap,List.map_const',CNF.length_distinctVars,pow_two]

def slots (v : Nat) : Names := (List.range 8).map fun k => localName v (k+1)

theorem mem_slots {v w : Nat} : w ∈ slots v ↔ ∃ k,0 < k ∧ k < 9 ∧ localName v k = w := by
  constructor
  · intro found
    obtain ⟨k,hk,same⟩ := List.mem_map.mp found
    exact ⟨k+1,by omega,by have := List.mem_range.mp hk; omega,same⟩
  · rintro ⟨k,positive,small,rfl⟩
    exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by congr 1; omega⟩

private theorem slots_away (v : Nat) : home v ∉ slots v := by
  intro hit
  obtain ⟨k,positive,_,same⟩ := mem_slots.mp hit
  unfold localName at same
  omega

private theorem vars_mono {f g : CNF Nat} (sub : f ⊆ g) : f.vars ⊆ g.vars := by
  intro x hx
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hx
  exact CNF.mem_vars.mpr ⟨r,sub hr,b,hl⟩

private theorem root_active {f : CNF Nat} {v : Nat} (used : v ∈ f.distinctVars) :
    home v ∈ (Balanced.pad f).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  apply vars_mono (f := f.relabel home) (fun _ h => List.mem_append_left _ h)
  rw [CNF.vars_relabel]
  exact List.mem_map_of_mem (CNF.mem_distinctVars.mp used)

private theorem slots_active {f : CNF Nat} {v : Nat} (used : v ∈ f.distinctVars) :
    slots v ⊆ (Balanced.pad f).distinctVars := by
  intro x hx
  obtain ⟨k,_,hk,rfl⟩ := mem_slots.mp hx
  have live : k ∈ BalancedTable.table.vars := by
    have checked : (List.range 9).all (fun w => BalancedTable.table.vars.contains w) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
  apply CNF.mem_distinctVars.mpr
  apply vars_mono (TemplatePadding.own Balanced.template used)
  change localName v k ∈ (BalancedTable.table.relabel (localName v)).vars
  rw [CNF.vars_relabel]
  exact List.mem_map_of_mem live

private theorem touched_in_block {f : CNF Nat} {v : Nat} {inside : Names} (subset : inside ⊆ slots v) :
    localRows (Balanced.pad f) inside ⊆ Balanced.gadget v := by
  intro r used
  obtain ⟨listed,l,hl,near⟩ := TwoTerminal.mem_local.mp used
  obtain ⟨k,positive,small,eq⟩ := mem_slots.mp (subset near)
  rcases List.mem_append.mp listed with source | extra
  · obtain ⟨root,_,atRoot⟩ := TemplatePadding.root_support source (support_mem.mpr ⟨l,hl,rfl⟩)
    have impossible := eq.trans atRoot
    unfold localName home at impossible
    omega
  · obtain ⟨u,_,insideU⟩ := List.mem_flatMap.mp extra
    by_cases same : u = v
    · exact same ▸ insideU
    · have otherName : l.1 ∈ TemplatePadding.names u := TemplatePadding.gadget_scoped Balanced.template u r insideU l hl
      have hereName : l.1 ∈ TemplatePadding.names v := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr small,eq⟩
      exact (TemplatePadding.different_blocks same otherName hereName).elim

private theorem slots_closed (f : CNF Nat) (v : Nat) :
    TwoTerminal.Closed (Balanced.pad f) (home v,home v) (slots v) := by
  intro r hr l hl
  have block := touched_in_block (fun _ h => h) hr
  obtain ⟨k,hk,same⟩ := Finset.mem_image.mp (TemplatePadding.gadget_scoped Balanced.template v r block l hl)
  by_cases zero : k = 0
  · exact .inr (.inl (by simpa [zero,localName] using same.symm))
  · exact .inl (mem_slots.mpr ⟨k,Nat.pos_of_ne_zero zero,Finset.mem_range.mp hk,same⟩)

private theorem free_inside {f : CNF Nat} {v : Nat} {inside : Names} (subset : inside ⊆ slots v)
    (closed : TwoTerminal.Closed (Balanced.pad f) (home v,home v) inside) : Free (Balanced.pad f) inside := by
  intro a
  let u := TemplatePadding.lift Balanced.template (fun _ => a (home v))
  let b (x : Nat) := if x ∈ inside then u x else a x
  have root : u (home v) = a (home v) := by
    have modZero : home v % 16 = 0 := by unfold home; omega
    simp [u,TemplatePadding.lift,modZero]
  have model : (Balanced.gadget v).eval u = true := by
    change (BalancedTable.table.relabel (localName v)).eval u = true
    rw [CNF.eval_relabel]
    let named (k : Nat) := if k = 0 then a (home v) else (k != 1) && (k != 2)
    have localModel : BalancedTable.table.eval named = true := BalancedTable.root_extends (a (home v))
    have agree (k : Nat) (used : k ∈ BalancedTable.table.vars) : u (localName v k) = named k := by
      obtain ⟨r,hr,bit,literal⟩ := CNF.mem_vars.mp used
      have small := BalancedTable.range hr literal
      have residue : localName v k % 16 = k := by unfold localName home; omega
      by_cases zero : k = 0
      · simpa [zero,localName,named] using root
      · simp [u,TemplatePadding.lift,residue,named,zero,Balanced.template]
    exact (CNF.eval_congr agree).trans localModel
  refine ⟨b,fun x outside => by simp [b,outside],?_⟩
  have agreement (x : Nat) (used : x ∈ (localRows (Balanced.pad f) inside).vars) : b x = u x := by
    obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp used
    rcases closed r hr (x,bit) lit with within | eq | eq
    · simp [b,within]
    · change x = home v at eq
      subst x
      simp only [b,root,ite_self]
    · change x = home v at eq
      subst x
      simp only [b,root,ite_self]
  apply (CNF.eval_congr agreement).trans
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (touched_in_block subset hr)

theorem every_private_selected {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) {x : Nat}
    (hx : x ∈ slots v) : x ∈ ((selected 8 (Balanced.pad f)).map Prod.snd).flatten := by
  let g := Balanced.pad f
  let inside := TwoTerminal.flood 8 g (home v,home v) x
  let q : Region := (home v,inside)
  have active := slots_active hv
  have impossible : x ≠ home v := fun h => slots_away v (h ▸ hx)
  obtain ⟨still,_,off,unique⟩ := TwoTerminal.flood_spec (k := 8) (border := (home v,home v))
    (active hx) ⟨impossible,impossible⟩
  have closed := slots_closed f v
  have within : inside ⊆ slots v := TwoTerminal.flood_least closed hx
  have len : inside.length ≤ 8 := by
    simpa [slots] using unique.length_le_of_subset within
  have enough : (slots v).toFinset.card ≤ 8 + ([x] : Names).toFinset.card := by
    calc
      (slots v).toFinset.card ≤ (slots v).length := List.toFinset_card_le _
      _ = 8 := by simp [slots]
      _ ≤ _ := Nat.le_add_right ..
  have finalClosed : TwoTerminal.Closed g (home v,home v) inside :=
    TwoTerminal.grow_enough closed 8 [x] (by simpa using hx) (by simpa using active hx) enough
  have form : layout 8 g q = true := (layout_iff ..).mpr ⟨fun h => (off _ h).1 rfl,len,finalClosed⟩
  have candidate : q ∈ discover 8 g := by
    apply List.mem_dedup.mpr
    apply List.mem_map.mpr
    refine ⟨(home v,x),?_ ,rfl⟩
    exact List.mem_flatMap.mpr ⟨home v,root_active hv,List.mem_map_of_mem (active hx)⟩
  have certified : q ∈ selected 8 g := List.mem_filter.mpr ⟨candidate,check_of_free form (free_inside within finalClosed)⟩
  exact List.mem_flatten.mpr ⟨inside,List.mem_map_of_mem certified,still⟩

theorem run_sublist (f : CNF Nat) : (run 8 (Balanced.pad f)).Sublist (f.relabel home) := by
  let allNames := ((selected 8 (Balanced.pad f)).map Prod.snd).flatten
  have gone : (f.distinctVars.flatMap Balanced.gadget).filter (fun r => !touches allNames r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
    have privateLiteral : ∃ l ∈ s,0 < l.1 ∧ l.1 < 9 := by
      have checked : BalancedTable.table.all (fun r => r.any (fun l => decide (0 < l.1 ∧ l.1 < 9))) = true := by
        decide +kernel
      obtain ⟨l,hl,sign⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked s hs)
      exact ⟨l,hl,of_decide_eq_true sign⟩
    obtain ⟨l,hl,pos,within⟩ := privateLiteral
    have selectedName := every_private_selected hv (mem_slots.mpr ⟨l.1,pos,within,rfl⟩)
    have hit := (TwoTerminal.touches_iff allNames (s.relabel (localName v))).mpr
      ⟨(localName v l.1,l.2),List.mem_map_of_mem (f := Prod.map (localName v) id) hl,selectedName⟩
    simp [hit]
  change (outsideRows ((f.relabel home) ++ f.distinctVars.flatMap Balanced.gadget) allNames).Sublist (f.relabel home)
  rw [outsideRows,List.filter_append,gone,List.append_nil]
  exact List.filter_sublist

theorem at_least_twelve_per_source (f : CNF Nat) :
    (run 8 (Balanced.pad f)).length + 12 * f.numVars ≤ (Balanced.pad f).length := by
  have block (v : Nat) : (Balanced.gadget v).length = 12 := by
    simp [TemplatePadding.gadget,Balanced.template,CNF.relabel,BalancedTable.table]
  have size : (f.distinctVars.flatMap Balanced.gadget).length = 12 * f.numVars := by
    simp [List.length_flatMap,block,List.map_const',CNF.length_distinctVars,Nat.mul_comm]
  change (run 8 (Balanced.pad f)).length + 12 * f.numVars ≤
    (f.relabel home ++ f.distinctVars.flatMap Balanced.gadget).length
  rw [List.length_append,size]
  exact Nat.add_le_add_right (run_sublist f).length_le _

private def control (blocked : Bool) : CNF Nat :=
  [[(0,true),(1,true)],[(0,blocked),(1,!blocked)],[(0,false)]]

theorem control_geometry : (control true).map (List.map Prod.fst) = (control false).map (List.map Prod.fst) := rfl

theorem control_check : check 1 (control false) (0,[1]) = true ∧ check 1 (control true) (0,[1]) = false := by
  decide +kernel

theorem control_answers : (run 1 (control false)).Satisfiable ∧ ¬ (run 1 (control true)).Satisfiable := by
  refine ⟨(run_sat ..).mpr ⟨fun v => v == 1,by decide +kernel⟩,?_⟩
  exact fun h => Probe.scan_sound (k := 2) (f := control true) (by decide +kernel) ((run_sat ..).mp h)

end CanonicalResidual.OneTerminalBatch.BalancedRecovery
