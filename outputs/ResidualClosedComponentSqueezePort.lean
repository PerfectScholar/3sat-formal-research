import ResidualClosedComponentSqueeze

/-! Eliminating independent components preserves the two local tests at a live port. -/
namespace CanonicalResidual.ClosedComponentSqueeze

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows touches touches_iff mem_local mem_outside)
open SemanticSupport.NeutralFlood (Fits pinned)
open SemanticSupport.ForcedFlood (learns_unit_of_pocket)
open SemanticSupport.ForcedFlood.Detach (squeeze squeeze_origin learned learned_name_absent)

set_option maxHeartbeats 2100000

def remainingArea (cap : Nat) (f : CNF Nat) (area : Names) : Names :=
  area.filter (fun v => !(small cap f).flatten.contains v)

theorem remaining_area_exact {cap : Nat} {f : CNF Nat} {area : Names} {v : Nat} :
    v ∈ remainingArea cap f area ↔ v ∈ area ∧ v ∉ (small cap f).flatten := by
  simp [remainingArea]

private theorem nonrejecting_of_live {cap : Nat} {f : CNF Nat} {port : Nat} (seen : port ∈ (trim cap f).vars) :
    rejects cap (f,small cap f) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have empty : trim cap f = [[]] := by simp only [trim,trimWith,ite_eq_left bad]
  rw [empty] at seen
  simp [CNF.vars] at seen

private theorem part_free_of_live {cap : Nat} {f : CNF Nat} {port : Nat} (seen : port ∈ (trim cap f).vars)
    {part : Names} (selected : part ∈ small cap f) : OneTerminalBatch.Free f part := by
  have accepted : localAccepts cap (localRows f part,part) = true := by
    by_contra failure
    have no := Bool.eq_false_iff.mpr failure
    have bad : (!localAccepts cap (localRows f part,part)) = true := by simp [no]
    have rejected : rejects cap (f,small cap f) = true := List.any_eq_true.mpr ⟨part,selected,bad⟩
    rw [nonrejecting_of_live seen] at rejected
    contradiction
  exact component_free (small_exact.mp selected).1 (local_model_sound accepted)

private theorem local_after_trim {cap : Nat} {f : CNF Nat} {port : Nat} (seen : port ∈ (trim cap f).vars)
    (area : Names) :
    localRows (trim cap f) (remainingArea cap f area) =
      outsideRows (localRows f area) (small cap f).flatten := by
  rw [trim,trimWith,ite_eq_right (by simp [nonrejecting_of_live seen])]
  simp only [localRows,outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r used
  cases hit : touches (small cap f).flatten r
  · have equivalent : touches (remainingArea cap f area) r = touches area r := by
      apply Bool.eq_iff_iff.mpr
      rw [touches_iff,touches_iff]
      constructor
      · rintro ⟨l,hl,there⟩
        exact ⟨l,hl,(remaining_area_exact.mp there).1⟩
      · rintro ⟨l,hl,there⟩
        have off : l.1 ∉ (small cap f).flatten := by
          intro atPort
          have yes := (touches_iff ..).mpr ⟨l,hl,atPort⟩
          rw [hit] at yes
          contradiction
        exact ⟨l,hl,remaining_area_exact.mpr ⟨there,off⟩⟩
    simp [equivalent]
  · simp

theorem trim_preserves_port_phases {cap : Nat} {f : CNF Nat} {port : Nat}
    (seen : port ∈ (trim cap f).vars) (area : Names) (bit : Bool) :
    (pinned (trim cap f) port (remainingArea cap f area) bit).Satisfiable ↔
      (pinned f port area bit).Satisfiable := by
  let parts := small cap f
  have off : port ∉ parts.flatten := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
    exact (trim_origin hr (List.ne_nil_of_mem hl)).2 (port,b) hl
  have free (part : Names) (given : part ∈ parts) : OneTerminalBatch.Free (localRows f area) part :=
    OneTerminalBatch.free_mono (fun _ h => (mem_local.mp h).1) (part_free_of_live seen given)
  unfold pinned
  rw [local_after_trim seen area]
  constructor
  · rintro ⟨a,model⟩
    rw [CNF.eval_restrict] at model
    obtain ⟨b,agrees,good⟩ := (OneTerminalBatch.batch_exact free (Function.update a port bit)).mp model
    have value := (agrees port off).trans (Function.update_self port bit a)
    exact ⟨b,by rw [CNF.eval_restrict_of_eq value]; exact good⟩
  · rintro ⟨a,model⟩
    rw [CNF.eval_restrict] at model
    let b := Function.update a port bit
    have good := (OneTerminalBatch.batch_exact free b).mpr ⟨b,fun _ _ => rfl,model⟩
    exact ⟨b,by rw [CNF.eval_restrict_of_eq (Function.update_self port bit a)]; exact good⟩

private theorem row_outside_of_literal {cap : Nat} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) (outside : l.1 ∉ (small cap f).flatten) :
    r ∈ outsideRows f (small cap f).flatten := by
  apply mem_outside.mpr
  refine ⟨hr,?_⟩
  intro k hk boundary
  obtain ⟨part,selected,inPart⟩ := List.mem_flatten.mp boundary
  have row := mem_local.mpr ⟨hr,k,hk,inPart⟩
  exact outside (List.mem_flatten.mpr ⟨part,selected,components_closed (small_exact.mp selected).1 row hl⟩)

theorem learns_port_after_trim {cap : Nat} {f : CNF Nat} {port : Nat} {area : Names} {bit : Bool}
    (fit : Fits cap f port area) (active : area ⊆ f.distinctVars) (seen : port ∈ (trim cap f).vars)
    (yes : (pinned f port area bit).Satisfiable) (no : ¬ (pinned f port area (!bit)).Satisfiable) :
    [(port,bit)] ∈ learned cap (trim cap f) := by
  let area' := remainingArea cap f area
  have live := (trim_preserves_port_phases seen area bit).mpr yes
  have dead : ¬ (pinned (trim cap f) port area' (!bit)).Satisfiable :=
    fun bad => no ((trim_preserves_port_phases seen area (!bit)).mp bad)
  have cover : area' ⊆ (trim cap f).distinctVars := by
    intro v hv
    obtain ⟨ink,notRemoved⟩ := remaining_area_exact.mp hv
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (active ink))
    have keeps := row_outside_of_literal hr hl notRemoved
    have after : r ∈ trim cap f := by
      simpa only [trim,trimWith,nonrejecting_of_live seen,Bool.false_eq_true,ite_false] using keeps
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,after,s,hl⟩)
  have nonempty : area' ≠ [] := by
    intro nothing
    apply dead
    have noRows : localRows (trim cap f) [] = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun _ live => by
        obtain ⟨_,v,_,inside⟩ := mem_local.mp live
        exact List.not_mem_nil inside
    rw [pinned,nothing,noRows]
    exact ⟨fun _ => false,rfl⟩
  have clipped : Fits cap (trim cap f) port area' := by
    refine ⟨nonempty,fun h => fit.2.1 (remaining_area_exact.mp h).1,
      (List.length_filter_le ..).trans fit.2.2.1,?_⟩
    intro r hr l hl
    obtain ⟨kept,x,hx,liveX⟩ := mem_local.mp hr
    have prior := trim_origin kept (List.ne_nil_of_mem hx)
    have before := mem_local.mpr ⟨prior.1,x,hx,(remaining_area_exact.mp liveX).1⟩
    rcases fit.2.2.2 r before l hl with inside | edge
    · exact .inl (remaining_area_exact.mpr ⟨inside,prior.2 l hl⟩)
    · exact .inr edge
  exact learns_unit_of_pocket clipped cover (CNF.mem_distinctVars.mpr seen) bit live dead

theorem normalize_removes_forced_pocket {cap : Nat} {f : CNF Nat} {port : Nat} {area : Names} {bit : Bool}
    (fit : Fits cap f port area) (active : area ⊆ f.distinctVars)
    (yes : (pinned f port area bit).Satisfiable) (no : ¬ (pinned f port area (!bit)).Satisfiable) :
    port ∉ (normalize cap f).vars ∧ ∀ v ∈ area,v ∉ (normalize cap f).vars := by
  let cut := squeeze cap (trim cap f)
  have absent : port ∉ cut.vars := by
    by_cases seen : port ∈ (trim cap f).vars
    · exact learned_name_absent (CNF.mem_vars.mpr ⟨_,learns_port_after_trim fit active seen yes no,bit,List.mem_cons_self⟩)
    · rintro live
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
      obtain ⟨s,hs,sub⟩ := squeeze_origin hr (List.ne_nil_of_mem hl)
      exact seen (CNF.mem_vars.mpr ⟨s,hs,b,sub.subset hl⟩)
  constructor
  · intro live
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
    exact absent (CNF.mem_vars.mpr ⟨r,(trim_origin hr (List.ne_nil_of_mem hl)).1,b,hl⟩)
  · apply trim_removes_closed fit.2.2.1
    intro r hr l hl
    obtain ⟨inCut,u,hu,inside⟩ := mem_local.mp hr
    have nonempty := List.ne_nil_of_mem hu
    obtain ⟨s,inTrim,sub⟩ := squeeze_origin inCut nonempty
    have earlier := (trim_origin inTrim (List.ne_nil_of_mem (sub.subset hu))).1
    apply (fit.2.2.2 s (mem_local.mpr ⟨earlier,u,sub.subset hu,inside⟩) l (sub.subset hl)).resolve_right
    intro edge
    have eq : l.1 = port := edge.elim id id
    have live : l.1 ∈ cut.vars := CNF.mem_vars.mpr ⟨r,inCut,l.2,hl⟩
    exact absent (eq ▸ live)

end CanonicalResidual.ClosedComponentSqueeze
