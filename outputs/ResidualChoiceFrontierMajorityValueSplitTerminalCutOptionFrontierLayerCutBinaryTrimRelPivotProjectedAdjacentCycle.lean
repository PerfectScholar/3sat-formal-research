import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.AdjacentCycle

open SignedSharing (Source rowHolds)
open Cslib.Logic.PL

def word (mask : Nat) (x : Nat) : Bool := mask.testBit x

def witness (p : Fin 7) : Nat := ([1,1,9,37,37,17,17] : List Nat)[p.val]!

def legalPhase (p : Nat) (b : Bool) : Bool := (p != 0 || b) && (p != 1 || !b)

def rowOK (r : SignedSharing.Triple) (a : Nat → Bool) : Bool :=
  (a r.1 == a r.2.1) || (a r.1 == a r.2.2)

private theorem rowOK_exact (r : SignedSharing.Triple) (a : Nat → Bool) :
    rowOK r a = true ↔ rowHolds r a := by
  simp [rowOK,rowHolds]

private theorem witness_checked (p : Fin 7) :
    let a := word (witness p)
    a 0 = true ∧ a 1 = false ∧
      [false,true].all (fun b => !legalPhase p.val b ||
        (Pivot.incident Pivot.cycle p.val).any
          (fun r => !rowOK r (Pivot.setBit a p.val b))) = true := by
  fin_cases p <;> decide +kernel

theorem opposite_ports_block (p : Fin 7) :
    ∃ a : Nat → Bool, a 0 = true ∧ a 1 = false ∧
      ∀ b : Bool, (p.val = 0 → b = true) → (p.val = 1 → b = false) →
        ¬ Source (Pivot.incident Pivot.cycle p.val) (Pivot.setBit a p.val b) := by
  obtain ⟨first,second,checked⟩ := witness_checked p
  refine ⟨word (witness p),first,second,?_⟩
  intro b hi lo total
  have legal : legalPhase p.val b = true := by
    simp only [legalPhase,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true']
    exact ⟨or_iff_not_imp_left.mpr (by simpa using hi),or_iff_not_imp_left.mpr (by simpa using lo)⟩
  obtain ⟨r,listed,fails⟩ := List.any_eq_true.mp (show _ = true from by
    have used : b ∈ [false,true] := by cases b <;> simp
    have found := List.all_eq_true.mp checked b used
    simpa only [legal,Bool.not_true,Bool.false_or] using found)
  have held := (rowOK_exact r _).mpr (total r listed)
  simp [held] at fails

theorem equal_ports_allow_two (a : Nat → Bool) (equal : a 0 = a 1) :
    Source (Pivot.incident Pivot.cycle 2) (Pivot.setBit a 2 (a 3)) := by
  intro r listed
  change r ∈ [(1,0,2),(2,1,3),(3,2,4)] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact Or.inl equal.symm
  · exact Or.inr rfl
  · exact Or.inl rfl

def extend (a b : Bool) : Nat → Bool :=
  word (if a then (if b then 3 else 65) else if b then 6 else 0)

theorem full_boundary (a b : Bool) :
    extend a b 0 = a ∧ extend a b 1 = b ∧ Source Pivot.cycle (extend a b) := by
  cases a <;> cases b <;>
    simp [Source,Pivot.cycle,extend,word,rowHolds] <;> decide +kernel


private theorem full_opposite_block (p : Fin 7) (bit : Bool) :
    ∃ a : Nat → Bool, a 0 = bit ∧ a 1 = !bit ∧
      ∀ b : Bool, (p.val = 0 → b = bit) → (p.val = 1 → b = !bit) →
        ¬ Source (Pivot.incident Pivot.cycle p.val) (Pivot.setBit a p.val b) := by
  cases bit
  · obtain ⟨a,h,l,blocked⟩ := opposite_ports_block p
    refine ⟨fun x => !a x,by simp [h],by simp [l],?_⟩
    intro b at0 at1 same
    have switch : (fun x => !Pivot.setBit (fun y => !a y) p.val b x) =
        Pivot.setBit a p.val (!b) := by
      funext x
      by_cases hit : x = p.val <;> simp [Pivot.setBit,hit]
    apply blocked (!b) (fun eq => by simp [at0 eq]) (fun eq => by simp [at1 eq])
    rw [←switch]
    exact SignedSharing.complement_source same
  · exact opposite_ports_block p

def framed (a b : Bool) : State :=
  (Separator.PatternGuard.units [0,1] [a,b],Pivot.cycle)

theorem framed_width (a b : Bool) : Width (framed a b) :=
  Separator.PatternGuard.units_width _ _

theorem framed_eval (a b : Bool) (f : Nat → Bool) :
    (framed a b).1.eval f = true ↔ f 0 = a ∧ f 1 = b := by
  rw [framed,Separator.PatternGuard.units_exact f rfl]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  exact and_congr eq_comm eq_comm

theorem framed_sat (a b : Bool) : Sat (framed a b) := by
  obtain ⟨first,second,rows⟩ := full_boundary a b
  exact ⟨extend a b,(framed_eval a b _).mpr ⟨first,second⟩,rows⟩

theorem opposite_framed_check (bit : Bool) (p : Fin 7) :
    check (framed bit (!bit)) p.val = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,h,l,blocked⟩ := full_opposite_block p bit
  have base : (framed bit (!bit)).1.eval a = true := (framed_eval ..).mpr ⟨h,l⟩
  obtain ⟨v,frame,wide⟩ := ((check_exact (s := framed bit (!bit)) (framed_width bit (!bit)) _).mp yes) a
    ⟨a p.val,by rw [Function.update_eq_self]; exact base⟩
  obtain ⟨first,second⟩ := (framed_eval ..).mp frame
  change Source (Pivot.incident Pivot.cycle p.val) (Function.update a p.val v) at wide
  rw [update_eq_setBit] at wide
  exact blocked v (fun eq => by simpa [eq] using first) (fun eq => by simpa [eq] using second) wide

theorem equal_framed_check (bit : Bool) : check (framed bit bit) 2 = true := by
  apply (check_exact (s := framed bit bit) (framed_width bit bit) 2).mpr
  rintro a ⟨v,before⟩
  obtain ⟨first,second⟩ := (framed_eval ..).mp before
  have left : a 0 = bit := by simpa using first
  have right : a 1 = bit := by simpa using second
  refine ⟨a 3,(framed_eval ..).mpr ⟨by simpa using left,by simpa using right⟩,?_⟩
  change Source (Pivot.incident Pivot.cycle 2) (Function.update a 2 (a 3))
  rw [update_eq_setBit]
  exact equal_ports_allow_two a (left.trans right.symm)

def rowAt (i : Fin 7) : SignedSharing.Triple :=
  Pivot.cycle[i.val]'(by simp [Pivot.cycle])

private theorem neighbor_overlap (i : Fin 7) :
    i.val ∈ Pivot.rowNames (rowAt i) ∧ i.val ∈ Pivot.rowNames (rowAt (i+1)) ∧
      (i+1 : Fin 7).val ∈ Pivot.rowNames (rowAt i) ∧
      (i+1 : Fin 7).val ∈ Pivot.rowNames (rowAt (i+1)) ∧ i.val ≠ (i+1 : Fin 7).val := by
  fin_cases i <;> decide +kernel

theorem neighbor_link_after_one_removal (p : Nat) (i : Fin 7) :
    ∃ v, v ∈ Pivot.rowNames (rowAt i) ∧ v ∈ Pivot.rowNames (rowAt (i+1)) ∧ v ≠ p := by
  obtain ⟨uHere,uNext,vHere,vNext,apart⟩ := neighbor_overlap i
  by_cases hit : i.val = p
  · exact ⟨(i+1 : Fin 7).val,vHere,vNext,fun eq => apart (hit.trans eq.symm)⟩
  · exact ⟨i.val,uHere,uNext,hit⟩

private theorem cycle_name_lt {r : SignedSharing.Triple} (used : r ∈ Pivot.cycle)
    {v : Nat} (occurs : v ∈ Pivot.rowNames r) : v < 7 := by
  have finite : (Pivot.names Pivot.cycle).all (fun x => Decidable.decide (x < 7)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp finite v (List.mem_flatMap.mpr ⟨r,used,occurs⟩))

theorem private_cycle_exact {frame : CNF Nat} {out : SignedSharing.Form}
    (noBoard : ∀ v ∈ frame.vars,v < 2 ∨ 7 ≤ v)
    (noOuter : ∀ v ∈ Pivot.names out,v < 2 ∨ 7 ≤ v) (a : Nat → Bool) :
    Model (frame,out) a ↔
      ∃ b : Nat → Bool,(∀ v, v < 2 ∨ 7 ≤ v → b v = a v) ∧ Model (frame,out ++ Pivot.cycle) b := by
  constructor
  · rintro ⟨base,rest⟩
    let inner := extend (a 0) (a 1)
    let b (v : Nat) := if v < 2 ∨ 7 ≤ v then a v else inner v
    have agrees (v : Nat) (outside : v < 2 ∨ 7 ≤ v) : b v = a v := by
      simp only [b,ite_eq_left outside]
    obtain ⟨first,second,model⟩ := full_boundary (a 0) (a 1)
    refine ⟨b,agrees,(CNF.eval_congr (fun v hv => agrees v (noBoard v hv))).trans base,?_⟩
    intro r used
    rcases List.mem_append.mp used with inRest | inCycle
    · exact (Ports.row_congr (fun v hv => (agrees v (noOuter v
        (List.mem_flatMap.mpr ⟨r,inRest,hv⟩))).symm)).mp (rest r inRest)
    · apply (Ports.row_congr (a := inner) (b := b) ?_).mp (model r inCycle)
      intro v hv
      by_cases outside : v < 2 ∨ 7 ≤ v
      · rw [agrees v outside]
        have small := cycle_name_lt inCycle hv
        have atPort : v = 0 ∨ v = 1 := by omega
        rcases atPort with rfl | rfl
        · exact first
        · exact second
      · simp only [b,ite_eq_right outside]
  · rintro ⟨b,agrees,base,rest⟩
    refine ⟨(CNF.eval_congr (fun v hv => (agrees v (noBoard v hv)).symm)).trans base,?_⟩
    intro r used
    exact (Ports.row_congr (fun v hv => agrees v (noOuter v
      (List.mem_flatMap.mpr ⟨r,used,hv⟩)))).mp (rest r (List.mem_append_left _ used))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.AdjacentCycle
