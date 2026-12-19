import ResidualChainResourceLiveDemandSplitFixed
import ResidualSemanticSupportBinaryQuotient

/-! Contract signed equations in the complete binary part of the extracted ticket formula. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SignedSaturation (smallRows)
open SignedPropagationSubstitution (signedValue)
open LiveDemand
open Hardness (ticket conflict)

set_option maxHeartbeats 740000

def board (f : CNF Nat) : CNF Nat := project f (demands f)

def prepare (f : CNF Nat) : CNF Nat := BinaryQuotient.prepare (board f)

theorem prepare_project (f : CNF Nat) : (prepare f).Satisfiable ↔ (board f).Satisfiable := BinaryQuotient.prepare_sat _

theorem prepare_raw {f : CNF Nat} (ready : checked f = true) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (prepare_project f).trans (checked_sat ready)

def packed (r : Clause Nat) : Clause Nat := r.reverse.map fun l => (ticket l,true)

theorem packed_length (r : Clause Nat) : (packed r).length = r.length := by simp [packed]

theorem board_image (f : CNF Nat) : board (Split.encode f) = Hardness.conflicts (Split.split f) ++
    (Split.split f).map packed := by
  rw [board,project,Split.encode,Hardness.table_encode,Hardness.demands_encode]
  simp only [positiveRows,List.map_map,Function.comp_def,List.map_reverse]
  apply congrArg (fun tail => Hardness.conflicts (Split.split f) ++ tail)
  exact List.map_congr_left (fun r _ => by simp [packed,List.map_reverse])

abbrev image (f : CNF Nat) : CNF Nat := board (Split.encode f)

theorem image_eq (f : CNF Nat) : image f = Hardness.conflicts (Split.split f) ++ (Split.split f).map packed :=
  board_image f

abbrev core (f : CNF Nat) : CNF Nat := smallRows (image f)

theorem ticket_eval (a : Nat → Bool) (l : Literal Nat) : Hardness.ticketModel a (ticket l) = l.eval a := by
  have code : ticket l / 2 = Nat.pair l.1 (if l.2 then 1 else 0) := by unfold ticket; omega
  rcases l with ⟨x,b⟩
  cases b <;> simp [Hardness.ticketModel,code,Nat.unpair_pair,Literal.eval]

private theorem packed_eval (a : Nat → Bool) (r : Clause Nat) :
    (packed r).eval (Hardness.ticketModel a) = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨p,hp,on⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact ⟨l,List.mem_reverse.mp hl,by simpa [ticket_eval,Literal.eval] using on⟩
  · rintro ⟨l,hl,on⟩
    exact ⟨(ticket l,true),List.mem_map_of_mem (List.mem_reverse.mpr hl),by simp [ticket_eval,Literal.eval,on]⟩

theorem source_site {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) : ∃ i, (i,v) ∈ Split.sites f := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨i,Split.site_iff.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),
    List.mem_map_of_mem (f := Prod.fst) hl⟩⟩

theorem site_live {f : CNF Nat} {i v : Nat} (site : (i,v) ∈ Split.sites f) :
    Split.hub v ∈ (Split.split f).vars ∧ Split.copy i v ∈ (Split.split f).vars := by
  have row : Split.wire true (i,v) ∈ Split.split f := Split.split_row_iff.mpr (.inr ⟨_,site,true,rfl⟩)
  exact ⟨CNF.mem_vars.mpr ⟨_,row,false,by simp [Split.wire]⟩,
    CNF.mem_vars.mpr ⟨_,row,true,by simp [Split.wire]⟩⟩

theorem core_conflict {f : CNF Nat} {v : Nat} (used : v ∈ (Split.split f).vars) : conflict v ∈ core f := by
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true le_rfl⟩
  rw [image_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used))

theorem core_ticket {f : CNF Nat} {v : Nat} (used : v ∈ (Split.split f).vars) (b : Bool) :
    ticket (v,b) ∈ (core f).vars := by
  refine CNF.mem_vars.mpr ⟨conflict v,core_conflict used,false,?_⟩
  cases b <;> simp [conflict]

private theorem core_wire {f : CNF Nat} {p : Nat × Nat} (used : p ∈ Split.sites f) (b : Bool) :
    packed (Split.wire b p) ∈ core f := by
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · rw [image_eq]
    exact List.mem_append_right _ (List.mem_map_of_mem (Split.split_row_iff.mpr (.inr ⟨_,used,b,rfl⟩)))
  · rw [packed_length]
    exact decide_eq_true (by cases b <;> exact le_rfl)

def lifted (a : Nat → Bool) : Nat → Bool := Hardness.ticketModel (Split.lift a)

theorem core_model {f : CNF Nat} (shape : f.IsExactThreeDistinct) (a : Nat → Bool) : (core f).eval (lifted a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  have ⟨belongs,small⟩ := List.mem_filter.mp hc
  rw [image_eq] at belongs
  rcases List.mem_append.mp belongs with neg | pos
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp neg
    cases h : Split.lift a x <;> simp [conflict,lifted,Clause.eval_cons,Literal.eval,ticket_eval,h]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp pos
    rw [lifted,packed_eval]
    rcases Split.split_row_iff.mp hr with ⟨⟨c,i⟩,row,rfl⟩ | ⟨⟨i,v⟩,used,b,rfl⟩
    · have len : c.length = 3 := (shape c (List.fst_mem_of_mem_zipIdx row)).1
      simp [packed_length,Split.body,len] at small
    · rw [Split.wire_eval,Split.lift_hub,Split.lift_copy]
      cases b <;> cases a v <;> rfl

private theorem four_sides (up down right left : Bool) (h : (!down || !up) = true)
    (c : (!left || !right) = true) (go : (right || down) = true) (back : (up || left) = true) :
    down = !up ∧ right = up ∧ left = !up := by
  cases up <;> cases down <;> cases right <;> cases left <;> simp_all

theorem core_site_values {f : CNF Nat} {i v : Nat} (site : (i,v) ∈ Split.sites f)
    {a : Nat → Bool} (model : (core f).eval a = true) :
    a (ticket (Split.hub v,false)) = !a (ticket (Split.hub v,true)) ∧
    a (ticket (Split.copy i v,true)) = a (ticket (Split.hub v,true)) ∧
    a (ticket (Split.copy i v,false)) = !a (ticket (Split.hub v,true)) := by
  let up := a (ticket (Split.hub v,true))
  let down := a (ticket (Split.hub v,false))
  let right := a (ticket (Split.copy i v,true))
  let left := a (ticket (Split.copy i v,false))
  have vars := site_live site
  let all := (CNF.eval_eq_true_iff ..).mp model
  have h : (!down || !up) = true := by
    simpa [conflict,Clause.eval_cons,Literal.eval,up,down] using all _ (core_conflict vars.1)
  have c : (!left || !right) = true := by
    simpa [conflict,Clause.eval_cons,Literal.eval,left,right] using all _ (core_conflict vars.2)
  have go : (right || down) = true := by
    simpa [packed,Split.wire,Clause.eval_cons,Literal.eval,right,down] using all _ (core_wire site true)
  have back : (up || left) = true := by
    simpa [packed,Split.wire,Clause.eval_cons,Literal.eval,up,left] using all _ (core_wire site false)
  exact four_sides up down right left h c go back

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient
