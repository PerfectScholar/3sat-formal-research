import ResidualPhaseHullRegionRun
import ResidualPhaseHullSplitExamples
import ResidualBinaryInterface

namespace CanonicalResidual.ProjectionWidth.HullRegion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Region localRows outsideRows specification)

def ends : Nat × Nat := (0,1)
def arm (i : Nat) (b : Bool) : Clause Nat := [(2,b),(2*i+3,b),(2*i+4,b)]
def petals (n : Nat) : CNF Nat := (List.range n).flatMap fun i => [arm i true,arm i false]
def frame : CNF Nat := [[(0,true),(2,true)],[(1,true),(2,false)]]
def connected (n : Nat) : CNF Nat := frame ++ petals n
def interior (n : Nat) : List Nat := 2 :: (List.range n).flatMap fun i => [2*i+3,2*i+4]
def region (n : Nat) : Region := (ends,interior n)

private theorem petal_row {n : Nat} {r : Clause Nat} :
    r ∈ petals n ↔ ∃ i < n, ∃ b : Bool, r = arm i b := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl | rest
    · exact ⟨i,List.mem_range.mp hi,true,rfl⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact ⟨i,List.mem_range.mp hi,false,rfl⟩
  · rintro ⟨i,hi,b,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp⟩

private theorem interior_member {n v : Nat} :
    v ∈ interior n ↔ v = 2 ∨ ∃ i < n, v = 2*i+3 ∨ v = 2*i+4 := by
  simp [interior,List.mem_flatMap,List.mem_range]

theorem interior_length (n : Nat) : (interior n).length = 2*n+1 := by
  simp [interior,List.length_flatMap,List.map_const',Nat.mul_comm]

private theorem interior_exterior {n v : Nat} (h : v ∈ interior n) : 2 ≤ v := by
  rcases interior_member.mp h with rfl | ⟨_,_,rfl | rfl⟩ <;> omega

private theorem connected_row {n : Nat} {r : Clause Nat} (hr : r ∈ connected n) :
    r = [(0,true),(2,true)] ∨ r = [(1,true),(2,false)] ∨ ∃ i < n, ∃ b : Bool, r = arm i b := by
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_cons.mp h with rfl | rest
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (List.mem_singleton.mp rest))
  · exact Or.inr (Or.inr (petal_row.mp h))

private theorem connected_center {n : Nat} {r : Clause Nat} (hr : r ∈ connected n) :
    ∃ l ∈ r, l.1 = 2 := by
  rcases connected_row hr with rfl | rfl | ⟨i,hi,b,rfl⟩
  · exact ⟨(2,true),by simp,rfl⟩
  · exact ⟨(2,false),by simp,rfl⟩
  · exact ⟨(2,b),List.mem_cons_self,rfl⟩

private theorem connected_touches {n : Nat} {r : Clause Nat} (hr : r ∈ connected n) :
    TwoTerminal.touches (interior n) r = true := by
  obtain ⟨l,hl,eq⟩ := connected_center hr
  exact (TwoTerminal.touches_iff ..).mpr ⟨l,hl,eq.symm ▸ List.mem_cons_self⟩

private theorem local_connected (n : Nat) : localRows (connected n) (interior n) = connected n :=
  List.filter_eq_self.mpr fun _ h => connected_touches h

private theorem outside_connected (n : Nat) : outsideRows (connected n) (interior n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨src,absent⟩ := TwoTerminal.mem_outside.mp hr
  obtain ⟨l,hl,seen⟩ := (TwoTerminal.touches_iff ..).mp (connected_touches src)
  exact absent l hl seen

private theorem gate_vars (n : Nat) (v : Nat) (hv : v ∈ interior n) :
    v ∈ (connected n).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  rcases interior_member.mp hv with rfl | ⟨i,hi,rfl | rfl⟩
  · exact ⟨[(0,true),(2,true)],List.mem_append_left _ List.mem_cons_self,true,by simp⟩
  · exact ⟨arm i true,List.mem_append_right _ (petal_row.mpr ⟨i,hi,true,rfl⟩),true,by simp [arm]⟩
  · exact ⟨arm i true,List.mem_append_right _ (petal_row.mpr ⟨i,hi,true,rfl⟩),true,by simp [arm]⟩

theorem connected_eligible (n : Nat) : eligible (connected n) (region n) = true := by
  apply (eligible_iff _ _).mpr
  change TwoTerminal.Allowed (connected n) (interior n).length ends (interior n) ∧
    0 ∈ (connected n).distinctVars ∧ 1 ∈ (connected n).distinctVars
  refine ⟨⟨by decide,show 0 ∉ interior n from fun h => by have p := interior_exterior h; omega,
    show 1 ∉ interior n from fun h => by have p := interior_exterior h; omega,
    List.cons_ne_nil _ _,gate_vars n,le_rfl,?_⟩,?_ ,?_⟩
  · intro r hr l hl
    have used := (TwoTerminal.mem_local.mp hr).1
    rcases connected_row used with rfl | rfl | ⟨i,hi,b,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl List.mem_cons_self
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl List.mem_cons_self
    · simp only [arm,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl List.mem_cons_self
      · exact Or.inl (interior_member.mpr (Or.inr ⟨i,hi,Or.inl rfl⟩))
      · exact Or.inl (interior_member.mpr (Or.inr ⟨i,hi,Or.inr rfl⟩))
  · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨[(0,true),(2,true)],List.mem_append_left _ List.mem_cons_self,true,by simp⟩)
  · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨[(1,true),(2,false)],List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),true,by simp⟩)

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g : CNF Nat).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem petal_restrict (n v : Nat) (b : Bool) (small : v < 2) :
    (petals n).restrict v b = petals n := by
  have apart (r : Clause Nat) (hr : r ∈ petals n) (l : Literal Nat) (hl : l ∈ r) : l.1 ≠ v := by
    obtain ⟨i,_,s,rfl⟩ := petal_row.mp hr
    simp only [arm,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> intro h <;> omega
  have keep : (petals n).filter (fun r => decide ((v,b) ∉ r)) = petals n :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true fun seen => apart r hr (v,b) seen rfl
  unfold CNF.restrict
  rw [keep]
  calc
    (petals n).map (fun r => r.filter (fun l => decide (l ≠ (v,!b)))) =
        (petals n).map id := List.map_congr_left fun r hr =>
      List.filter_eq_self.mpr fun l hl => decide_eq_true (fun eq => apart r hr l hl (congrArg Prod.fst eq))
    _ = petals n := List.map_id _

def controls (a b : Bool) : CNF Nat :=
  (if a then [] else [[(2,true)]]) ++ (if b then [] else [[(2,false)]])

private theorem controls_row {a b : Bool} {r : Clause Nat} (hr : r ∈ controls a b) :
    r = [(2,true)] ∨ r = [(2,false)] := by
  cases a <;> cases b <;> simp_all [controls]

theorem connected_phase (n : Nat) (a b : Bool) :
    specification (connected n) ends (interior n) a b = controls a b ++ petals n := by
  unfold specification
  rw [local_connected]
  unfold connected ends
  rw [restrict_append,petal_restrict n 0 a (by decide),restrict_append,petal_restrict n 1 b (by decide)]
  congr 1
  cases a <;> cases b <;> decide

private theorem petals_model (n : Nat) (s : Bool) : (petals n).eval
    (fun x => if x = 2 then s else decide (x % 2 = 1)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,b,rfl⟩ := petal_row.mp hr
  cases b
  · have apart : 2*i+4 ≠ 2 := by omega
    have even : (2*i+4)%2 = 0 := by omega
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(2*i+4,false),by simp [arm],by simp [apart,even]⟩
  · have apart : 2*i+3 ≠ 2 := by omega
    have odd : (2*i+3)%2 = 1 := by omega
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(2*i+3,true),by simp [arm],by simp [apart,odd]⟩

theorem connected_phase_sat (n : Nat) (a b : Bool) :
    (specification (connected n) ends (interior n) a b).Satisfiable ↔ (a || b) = true := by
  rw [connected_phase]
  constructor
  · rintro ⟨x,yes⟩
    cases a <;> cases b <;> simp only [Bool.or_self,Bool.false_or,Bool.true_or]
    have frame := (Bool.and_eq_true_iff.mp (show ((controls false false).eval x && (petals n).eval x) = true by
      simpa only [CNF.eval_append] using yes)).1
    simp [controls,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at frame
  · intro yes
    refine ⟨fun x => if x = 2 then !a else decide (x % 2 = 1),?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨?_,petals_model n (!a)⟩
    cases a <;> cases b <;>
      simp_all [controls,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem connected_phase_decision (n : Nat) (a b : Bool) :
    HullSplit.solve (specification (connected n) ends (interior n) a b) = some (a || b) := by
  have ready : (HullSplit.solve (specification (connected n) ends (interior n) a b)).isSome = true := by
    rw [connected_phase]
    apply HullSplit.all_rows_share_total (v := 2)
    · intro r hr
      rcases List.mem_append.mp hr with tiny | petals
      · rcases controls_row tiny with rfl | rfl <;> decide
      · obtain ⟨i,_,s,rfl⟩ := petal_row.mp petals
        rfl
    · intro r hr
      rcases List.mem_append.mp hr with tiny | hp
      · rcases controls_row tiny with rfl | rfl <;> exact ⟨_,List.mem_cons_self,rfl⟩
      · obtain ⟨i,_,s,rfl⟩ := petal_row.mp hp
        exact ⟨(2,s),List.mem_cons_self,rfl⟩
  obtain ⟨actual,answer⟩ := Option.isSome_iff_exists.mp ready
  have spec := (HullSplit.solve_exact answer).trans (connected_phase_sat n a b)
  have correct : actual = (a || b) := Bool.eq_iff_iff.mpr spec
  exact correct ▸ answer

theorem connected_summary (n : Nat) : summarize (connected n) (region n) = some [[(0,true),(1,true)]] := by
  have table : phaseAnswers (connected n) (region n) =
      [((false,false),some false),((false,true),some true),((true,false),some true),((true,true),some true)] := by
    change (TwoTerminal.bits.map fun b =>
      (b,HullSplit.solve (specification (connected n) ends (interior n) b.1 b.2))) = _
    simp only [TwoTerminal.bits,List.map_cons,List.map_nil,connected_phase_decision,
      Bool.or_self,Bool.false_or,Bool.true_or]
  rw [summarize,table]
  rfl

theorem connected_attempt (n : Nat) : attempt (connected n) (region n) = some [[(0,true),(1,true)]] := by
  rw [attempt,ite_eq_left (connected_eligible n),connected_summary,Option.bind_some]
  apply cap_exact.mpr
  rw [show (region n).2 = interior n from rfl,outside_connected,List.nil_append]
  refine ⟨rfl,?_⟩
  have spent : (encCNF ([[(0,true),(1,true)]] : CNF Nat)).length ≤ (encCNF frame).length := by decide
  have kept : frame.Sublist (connected n) := List.sublist_append_left ..
  exact spent.trans (length_encList_sublist BatchBinary.encRow kept)

theorem connected_old_width_rejects {n : Nat} (large : 0 < n) :
    BinaryInterface.binaryPhases (connected n) (region n) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro small
  have first : arm 0 true ∈ specification (connected n) ends (interior n) true true := by
    rw [connected_phase]
    exact List.mem_append_right _ (petal_row.mpr ⟨0,large,true,rfl⟩)
  have gate := List.all_eq_true.mp small (true,true) (TwoTerminal.bits_complete true true)
  have bound := (BinaryInterface.widthCheck_iff _).mp gate _ first
  exact (by decide : ¬ (arm 0 true).length ≤ 2) bound

set_option maxHeartbeats 1000000 in
theorem connected_detected (n : Nat) : (detect (connected n)).isSome = true := by
  let f := connected n
  let free := f.distinctVars.filter (fun v => v != 0 && v != 1)
  have center : 2 ∈ f.distinctVars := gate_vars n 2 List.mem_cons_self
  have seed : 2 ∈ free := List.mem_filter.mpr ⟨center,by decide⟩
  obtain ⟨_,left,right⟩ := (eligible_iff _ _).mp (connected_eligible n)
  have allowed : TwoTerminal.Allowed f f.distinctVars.length ends free := by
    refine ⟨by decide,?_,?_,List.ne_nil_of_mem seed,(fun _ h => (List.mem_filter.mp h).1),
      List.length_filter_le _ _,?_⟩
    · intro used
      have no := (List.mem_filter.mp used).2
      contradiction
    · intro used
      have no := (List.mem_filter.mp used).2
      contradiction
    · intro r hr l hl
      have listed := (TwoTerminal.mem_local.mp hr).1
      have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,l.2,hl⟩)
      by_cases zero : l.1 = 0
      · exact Or.inr (Or.inl zero)
      by_cases one : l.1 = 1
      · exact Or.inr (Or.inr one)
      exact Or.inl (List.mem_filter.mpr ⟨active,by simp [zero,one]⟩)
  let q : Region := (ends,TwoTerminal.flood f.distinctVars.length f ends 2)
  obtain ⟨listed,closed,_⟩ := TwoTerminal.candidate_of_allowed left right allowed seed
  have atCenter : 2 ∈ q.2 := (TwoTerminal.flood_spec center (by decide : 2 ≠ ends.1 ∧ 2 ≠ ends.2)).1
  have all : localRows f q.2 = f := List.filter_eq_self.mpr fun r hr => by
    obtain ⟨l,hl,eq⟩ := connected_center hr
    exact (TwoTerminal.touches_iff ..).mpr ⟨l,hl,eq.symm ▸ atCenter⟩
  have ready : eligible f q = true := (eligible_iff _ _).mpr
    ⟨⟨closed.1,closed.2.1,closed.2.2.1,closed.2.2.2.1,closed.2.2.2.2.1,le_rfl,closed.2.2.2.2.2.2⟩,
      left,right⟩
  have same : summarize f q = summarize f (region n) := by
    unfold summarize phaseAnswers specification
    rw [all,show localRows f (region n).2 = f from local_connected n]
    rfl
  have bounded : (cap f q [[(0,true),(1,true)]]).isSome = true := by
    apply (cap_local f q _).mpr
    rw [all]
    have spent : (encCNF ([[(0,true),(1,true)]] : CNF Nat)).length ≤ (encCNF frame).length := by decide
    exact spent.trans (length_encList_sublist BatchBinary.encRow (List.sublist_append_left ..))
  obtain ⟨out,cost⟩ := Option.isSome_iff_exists.mp bounded
  have accepted : attempt f q = some out := by
    rw [attempt,ite_eq_left ready,same,connected_summary,Option.bind_some]
    exact cost
  exact detect_complete listed accepted

end CanonicalResidual.ProjectionWidth.HullRegion
