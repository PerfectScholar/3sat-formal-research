import ResidualTrailRestriction

/-! The actual prepared CNF is a sublist of the canonical activated body after replay. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity TrailRestriction

private theorem source_inj : Function.Injective sourceName := by
  intro x y eq
  unfold sourceName at eq
  omega

private theorem payload_relabel {f : CNF Nat} (noUnit : ∀ r ∈ f, r.length ≠ 1) :
    payload f = f.relabel sourceName := by
  unfold payload
  have row (r : Clause Nat) (hr : r ∈ f.relabel sourceName) : widen r = [r] := by
    have size : r.length ≠ 1 := by
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      simpa only [Clause.length_relabel] using noUnit s hs
    cases r with
    | nil => rfl
    | cons l ls => cases ls with
      | nil => simp at size
      | cons m ms => rfl
  exact (List.flatMap_congr row).trans (by simp)

private theorem no_old_control (f : CNF Nat) {v : Nat} (small : v < 4) :
    sourceName v ∉ ((PhaseHardness.body f).relabel sourceName).vars := by
  intro found
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp found
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨w,c⟩,inside,same⟩ := List.mem_map.mp used
  have eq : w = v := source_inj (congrArg Prod.fst same)
  have lower := PhaseHardness.body_name_lower hs inside
  change 4 ≤ w at lower
  omega

private theorem body_after_controls (f : CNF Nat) (noEmptySource : [] ∉ f) :
    (payload (PhaseHardness.body f)).restrictList controlBits = (activatedBody f).relabel sourceName := by
  have noUnit (r : Clause Nat) (hr : r ∈ PhaseHardness.body f) : r.length ≠ 1 := by
    have bound := PhaseHardness.body_min_width f noEmptySource r hr
    omega
  have away₀ : sourceName 0 ∉ ((PhaseHardness.body f).relabel sourceName).vars := no_old_control f (by decide)
  have away₁ : sourceName 1 ∉ ((PhaseHardness.body f).relabel sourceName).vars := no_old_control f (by decide)
  have awayHub : sourceName PhaseHardness.hub ∉ ((PhaseHardness.body f).relabel sourceName).vars :=
    no_old_control f (by decide)
  rw [payload_relabel noUnit]
  simp only [controlBits,CNF.restrictList_cons,CNF.restrictList_nil,
    CNF.restrict_eq_self_of_notMem_vars away₀,CNF.restrict_eq_self_of_notMem_vars away₁,
    CNF.restrict_eq_self_of_notMem_vars awayHub]
  exact restrict_relabel source_inj _ _ _

private theorem links_consumed (f : CNF Nat) :
    (payload ((PhaseHardness.body f).distinctVars.map PhaseHardness.link)).restrictList controlBits = [] := by
  have noUnit (r : Clause Nat) (hr : r ∈ (PhaseHardness.body f).distinctVars.map PhaseHardness.link) :
      r.length ≠ 1 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    simp [PhaseHardness.link]
  rw [payload_relabel noUnit]
  apply satisfied_rows_consumed _ (by decide)
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  exact ⟨(sourceName PhaseHardness.hub,true),by simp [PhaseHardness.link,Clause.relabel],by simp [controlBits]⟩

theorem withoutSpokes_after_controls (f : CNF Nat) (noEmptySource : [] ∉ f) :
    (withoutSpokes (PhaseHardness.compile f) false true).restrictList controlBits =
      (activatedBody f).relabel sourceName := by
  have payloadSplit : payload (PhaseHardness.compile f) =
      payload PhaseHardness.front ++ payload (PhaseHardness.body f) ++
        payload ((PhaseHardness.body f).distinctVars.map PhaseHardness.link) := by
    simp only [payload,PhaseHardness.compile,CNF.relabel,List.map_append,List.flatMap_append]
  have frontGone : (payload PhaseHardness.front).restrictList controlBits = [] := by decide
  have leftGone : (pinnedCopy (sourceName 0) false).restrictList controlBits = [] := by decide
  have rightGone : (pinnedCopy (sourceName 1) true).restrictList controlBits = [] := by decide
  simp [withoutSpokes,payloadSplit,list_distribute,frontGone,links_consumed, leftGone,rightGone,
    body_after_controls f noEmptySource]

private theorem empty_source_unit (f : CNF Nat) (h : [] ∈ f) :
    [(PhaseHardness.trigger,false)] ∈ PhaseHardness.body f := by
  have guarded : [(0,false)] ∈ PhaseHardness.guarded f := by
    exact List.mem_map_of_mem (f := fun r : Clause Nat => (0,false) :: r.relabel Nat.succ) h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem.mp guarded
  have enumerated : (([(0,false)] : Clause Nat),i) ∈ (PhaseHardness.guarded f).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [← hi.2]
  have cord : ([(Sum.inl 0,false)] : Clause (Nat ⊕ (Nat × Nat))) ∈ (PhaseHardness.guarded f).to3CNF := by
    exact List.mem_flatMap.mpr ⟨_,enumerated,List.mem_cons_self⟩
  have encoded := List.mem_map_of_mem (f := Clause.relabel splitVarToNat) cord
  exact List.mem_map_of_mem (f := Clause.relabel PhaseHardness.reserve) encoded

theorem empty_source_detected (f : CNF Nat) (h : [] ∈ f) : [] ∈ reveal f := by
  by_contra noEmptyResult
  have fromBody : [(PhaseHardness.trigger,false)] ∈ PhaseHardness.compile f := by
    simp only [PhaseHardness.compile,List.mem_append]
    exact .inl (.inr (empty_source_unit f h))
  have below : pinnedCopy (sourceName PhaseHardness.trigger) false ⊆
      withoutSpokes (PhaseHardness.compile f) false true := by
    intro r hr
    have inPayload : r ∈ payload (PhaseHardness.compile f) := by
      exact List.mem_flatMap.mpr ⟨[(sourceName PhaseHardness.trigger,false)],
        List.mem_map_of_mem (f := Clause.relabel sourceName) fromBody,hr⟩
    exact List.mem_append_left _ (List.mem_append_left _ inPayload)
  have west := PairedUnits.forced_in_trail (f := residual f) noEmptyResult (force_copy f (by decide) below)
  have east := controls_in_trail f noEmptyResult (sourceName PhaseHardness.trigger,true) (by simp [controlBits])
  have unique := CNF.unitTrail_nodup_vars (PairedUnits.augment (residual f))
  have a := CNF.applyAssignList_eq_of_nodup unique (fun _ => false) west
  have b := CNF.applyAssignList_eq_of_nodup unique (fun _ => false) east
  exact Bool.false_ne_true (a.symm.trans b)

theorem reveal_sublist_activated (f : CNF Nat) (noEmptyResult : [] ∉ reveal f) :
    ∃ extra : List (Literal Nat), (reveal f).Sublist (((activatedBody f).relabel sourceName).restrictList extra) := by
  have noEmptySource : [] ∉ f := fun h => noEmptyResult (empty_source_detected f h)
  let tr := (PairedUnits.augment (residual f)).unitTrail
  have unique : (tr.map Prod.fst).Nodup := CNF.unitTrail_nodup_vars _
  have forced := controls_in_trail f noEmptyResult
  obtain ⟨extra,order⟩ := prefix_perm (by decide : controlBits.Nodup) (xs := tr) forced
  have common : reveal f = (residual f).restrictList tr := by
    simp only [reveal,PairedUnits.reduce,Function.comp_apply,CNF.unitPropagate_eq_restrictList]
    change (PairedUnits.augment (residual f)).restrictList tr = _
    rw [PairedUnits.augment,list_distribute,satisfied_rows_consumed _ unique,List.nil_append]
    intro r hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    exact ⟨l,List.mem_cons_self,PairedUnits.forced_in_trail (f := residual f) noEmptyResult hl⟩
  have sub : (residual f).Sublist (withoutSpokes (PhaseHardness.compile f) false true) := by
    rw [residual_rows]
    exact List.filter_sublist
  refine ⟨extra,?_⟩
  rw [common]
  have narrowed := list_sublist sub tr
  rw [list_perm order unique (withoutSpokes (PhaseHardness.compile f) false true),
    list_append,withoutSpokes_after_controls f noEmptySource] at narrowed
  exact narrowed

theorem reveal_clause_bound (f : CNF Nat) (noEmptyResult : [] ∉ reveal f)
    (wide : ∀ r ∈ f, r.length ≤ 3) : (reveal f).length ≤ f.length + (f.filter fun r => r.length == 3).length := by
  obtain ⟨extra,sub⟩ := reveal_sublist_activated f noEmptyResult
  have bound := sub.length_le.trans (CNF.length_restrictList_le ((activatedBody f).relabel sourceName) extra)
  simpa only [CNF.relabel,List.length_map,activatedBody_clause_count f wide] using bound

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_sublist_activated
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_clause_bound
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.empty_source_detected
