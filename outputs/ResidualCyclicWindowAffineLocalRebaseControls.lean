import ResidualCyclicWindowAffineLocalRebaseSolver
import ResidualCyclicWindowAffinePartialJoinControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors (outsideNames)

set_option maxHeartbeats 5600000
set_option maxRecDepth 19000

def tie (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(x,true),(y,false)]]

def chain (first aux n : Nat) : CNF Nat :=
  (List.range (n-1)).flatMap fun i => tie (first+i) (aux+i) ++ tie (aux+i) (first+i+1)

def wire (n : Nat) (twist : Bool) (i : Nat) : Eqn := ⟨[i,n+i],twist && i+1 == n⟩

def coupled (n : Nat) (twist : Bool) : State :=
  ((List.range n).map (wire n twist),chain 0 (2*n) n ++ chain n (3*n) n)

def side (n : Nat) : List Nat := List.range n ++ (List.range (n-1)).map (fun i => 2*n+i)

def rankChange (s : State) (g : List Nat) : Nat × Nat :=
  ((CutStream.cutRows s.1 g).length,(CutStream.cutRows (strengthen (prepare s) g).1 g).length)

private theorem side_left {n i : Nat} (hi : i < n) : i ∈ side n :=
  List.mem_append_left _ (List.mem_range.mpr hi)

private theorem side_right {n i : Nat} (hi : i < n) : n+i ∉ side n := by
  intro hit
  rcases List.mem_append.mp hit with l | r
  · have := List.mem_range.mp l
    omega
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp r
    omega

private theorem tie_exact (x y : Nat) (a : Nat → Bool) : (tie x y).eval a = true ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;> simp [tie,Literal.eval,hx,hy]

private theorem chain_width (first aux n : Nat) {c : Clause Nat} (hc : c ∈ chain first aux n) :
    c.length ≤ 2 := by
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp used with h | h <;>
    simp only [tie,List.mem_cons,List.not_mem_nil,or_false] at h <;>
    rcases h with rfl | rfl <;> exact Nat.le_refl 2

theorem coupled_width (n : Nat) (twist : Bool) : ∀ c ∈ (coupled n twist).2,c.length ≤ 2 := by
  intro c hc
  exact (List.mem_append.mp hc).elim (chain_width 0 (2*n) n) (chain_width n (3*n) n)

private theorem chain_step {first aux n i : Nat} {a : Nat → Bool}
    (h : (chain first aux n).eval a = true) (hi : i+1 < n) :
    a (first+i) = a (first+i+1) := by
  have mem : i ∈ List.range (n-1) := List.mem_range.mpr (by omega)
  have both : (tie (first+i) (aux+i) ++ tie (aux+i) (first+i+1)).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    exact (CNF.eval_eq_true_iff ..).mp h c (List.mem_flatMap.mpr ⟨i,mem,hc⟩)
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp (by simpa only [CNF.eval_append] using both)
  exact ((tie_exact ..).mp l).trans ((tie_exact ..).mp r)

private theorem chain_constant (first aux n : Nat) (b : Bool) :
    (chain first aux n).eval (fun _ => b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp used with l | r
  · exact (CNF.eval_eq_true_iff ..).mp ((tie_exact (first+i) (aux+i) (fun _ => b)).mpr rfl) c l
  · exact (CNF.eval_eq_true_iff ..).mp ((tie_exact (aux+i) (first+i+1) (fun _ => b)).mpr rfl) c r

private theorem chain_equal {first aux n i : Nat} {a : Nat → Bool}
    (h : (chain first aux n).eval a = true) (hi : i < n) : a first = a (first+i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (ih (by omega)).trans (chain_step h hi)

private theorem coupled_body {n : Nat} {twist : Bool} {a : Nat → Bool} (h : (coupled n twist).2.eval a = true) :
    (chain 0 (2*n) n).eval a = true ∧ (chain n (3*n) n).eval a = true :=
  (Bool.and_eq_true _ _).mp (by simpa only [coupled,CNF.eval_append] using h)

private theorem coupled_row {n : Nat} {twist : Bool} {i : Nat} (hi : i<n) :
    wire n twist i ∈ (coupled n twist).1 := List.mem_map_of_mem (List.mem_range.mpr hi)

private theorem wire_exact (n : Nat) (twist : Bool) (i : Nat) (a : Nat → Bool) :
    (wire n twist i).Holds a ↔ a i + a (n+i) = (twist && i+1 == n) := by
  simp [wire,AffineEquation.Holds]

theorem family_sat (n : Nat) (twist : Bool) (large : 2 ≤ n) :
    Satisfiable (coupled n twist) ↔ twist = false := by
  constructor
  · rintro ⟨a,board,cnf⟩
    have both := coupled_body (n := n) (twist := twist) cnf
    have large' : 1 ≠ n := by omega
    have zero := (wire_exact n twist 0 a).mp (board _ (coupled_row (by omega)))
    have last := (wire_exact n twist (n-1) a).mp (board _ (coupled_row (by omega)))
    have l : a 0 = a (n-1) := by simpa using chain_equal both.1 (show n-1 < n by omega)
    have r : a n = a (n+(n-1)) := chain_equal both.2 (by omega)
    have endAt : n-1+1 = n := by omega
    rw [← l,← r,endAt] at last
    simp [beq_eq_false_iff_ne.mpr large'] at zero
    simpa using last.symm.trans zero
  · rintro rfl
    refine ⟨fun _ => false,?_,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact (wire_exact ..).mpr rfl
    · rw [coupled,CNF.eval_append,Bool.and_eq_true]
      exact ⟨chain_constant 0 (2*n) n false,chain_constant n (3*n) n false⟩

private theorem left_label {n i : Nat} {twist : Bool} (hi : i < n) : i ∈ XORSAT.labels (coupled n twist).1 :=
  XORSAT.mem_labels.mpr ⟨wire n twist i,coupled_row hi,by simp [wire]⟩

private theorem right_label {n i : Nat} {twist : Bool} (hi : i < n) : n+i ∈ XORSAT.labels (coupled n twist).1 :=
  XORSAT.mem_labels.mpr ⟨wire n twist i,coupled_row hi,by simp [wire]⟩

private theorem candidate_pair {F : Rows} {u v : Nat} (hu : u ∈ XORSAT.labels F) (hv : v ∈ XORSAT.labels F) :
    (⟨[u,v],false⟩ : Eqn) ∈ AffineWidthTwo.candidates F := by
  apply List.mem_flatMap.mpr
  refine ⟨[u,v],?_,by simp [AffineWidthTwo.alternatives]⟩
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩))

private theorem equal_row (a : Nat → Bool) (x y : Nat) :
    (⟨[x,y],false⟩ : Eqn).Holds a ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;> simp [AffineEquation.Holds,hx,hy,Bool.add_eq_xor]

private theorem learned_pair {s : State} {g : List Nat} {x y : Nat}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (xLabel : x ∈ XORSAT.labels s.1) (yLabel : y ∈ XORSAT.labels s.1)
    (conf : OnSide g (⟨[x,y],false⟩ : Eqn)) (equal : ∀ b, s.2.eval b = true → b x = b y) :
    (⟨[x,y],false⟩ : Eqn) ∈ (prepare s).2.filter (confined g) :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨candidate_pair xLabel yLabel,
    (checks_exact (e := ⟨[x,y],false⟩) width (Nat.le_refl 2)).mpr fun b hb => (equal_row ..).mpr (equal b hb)⟩,
    (confined_exact ..).mpr conf⟩

private theorem left_carries {n i : Nat} {twist : Bool} (hi : i < n) {a : Nat → Bool}
    (board : (CutStream.cutBoard (strengthen (prepare (coupled n twist)) (side n)).1 (side n)).Holds a) :
    a 0 = a i := by
  have h0 : 0 < n := by omega
  have b := board_recovers_local (prepare (coupled n twist)) (side n) board
  apply (equal_row ..).mp (b _ ?_)
  apply learned_pair (coupled_width n twist) (left_label h0) (left_label hi)
  · left
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact side_left h0
    · exact side_left hi
  · intro model truth
    simpa using chain_equal (coupled_body (n := n) (twist := twist) truth).1 hi

private theorem right_carries {n i : Nat} {twist : Bool} (hi : i < n) {a : Nat → Bool}
    (board : (CutStream.cutBoard (strengthen (prepare (coupled n twist)) (side n)).1 (side n)).Holds a) :
    a n = a (n+i) := by
  have h0 : 0 < n := by omega
  have b := board_recovers_local (prepare (coupled n twist)) (side n) board
  apply (equal_row ..).mp (b _ ?_)
  have atN : n ∈ XORSAT.labels (coupled n twist).1 := by simpa using right_label h0
  apply learned_pair (coupled_width n twist) atN (right_label hi)
  · refine .inr ?_
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · simpa using side_right h0
    · exact side_right hi
  · intro model truth
    exact chain_equal (coupled_body (n := n) (twist := twist) truth).2 hi


private theorem right_hidden {n i : Nat} (hi : i < n) :
    n+i ∈ outsideNames (coupled n false).1 (side n) := by simp [outsideNames,right_label hi,side_right hi]

private theorem left_hidden_after_swap {n i : Nat} (hi : i < n) :
    i ∈ outsideNames (coupled n false).1 (outsideNames (coupled n false).1 (side n)) := by
  simp [outsideNames,left_label hi,side_left hi]

private theorem raw_cut_free (n : Nat) (a : Nat → Bool) :
    (CutStream.cutBoard (coupled n false).1 (side n)).Holds a := by
  let es := (coupled n false).1
  let l := fun v => if n ≤ v ∧ v < 2*n then a (v-n) else a v
  let r := fun v => if v < n then a (n+v) else a v
  have hl : es.Holds l := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have h := List.mem_range.mp hi
    have atLeft : ¬(n ≤ i ∧ i < 2*n) := by omega
    have atRight : n ≤ n+i ∧ n+i < 2*n := by omega
    exact (wire_exact ..).mpr (by simp [l,atLeft,atRight,Bool.add_eq_xor])
  have hr : es.Holds r := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have h := List.mem_range.mp hi
    have atRight : ¬n+i < n := by omega
    exact (wire_exact ..).mpr (by simp [r,h,atRight,Bool.add_eq_xor])
  have leftAgree : Cofactor.AgreesOutside (outsideNames es (side n)) l a := by
    intro v hv
    by_cases h : n ≤ v ∧ v < 2*n
    · have m := right_hidden (n := n) (i := v-n) (by omega)
      have label : n+(v-n) = v := by omega
      exact (hv (label ▸ m)).elim
    · simp [l,h]
  have rightAgree : Cofactor.AgreesOutside (outsideNames es (outsideNames es (side n))) r a := by
    intro v hv
    by_cases h : v < n
    · exact (hv (left_hidden_after_swap h)).elim
    · simp [r,h]
  exact (holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨l,leftAgree,hl⟩,
    (AffineRows.project_exact ..).mpr ⟨r,rightAgree,hr⟩⟩

theorem family_raw_rank (n : Nat) : (CutStream.cutRows (coupled n false).1 (side n)).length = n := by
  let es := (coupled n false).1
  let base := CutStream.cutBoard es (side n)
  let kept := CutStream.cutRows es (side n)
  have count : es.length = n := by simp [es,coupled]
  have nodup : es.Nodup := by
    apply List.nodup_range.map
    intro i j h
    exact congrArg (fun e : Eqn => e.vars.headD 0) h
  have all : es ⊆ kept := by
    intro e he
    obtain ⟨i,listed,rfl⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp listed
    by_contra missing
    let a := fun v : Nat => v == i
    have onRight (j : Nat) : n+j ≠ i := by omega
    have hm : kept.Holds a := by
      intro z hz
      obtain ⟨j,inRange,rfl⟩ := List.mem_map.mp
        (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist base es).subset hz))
      have different : j ≠ i := fun eq => missing (eq ▸ hz)
      exact (wire_exact ..).mpr (by simp [a,beq_eq_false_iff_ne.mpr different,beq_eq_false_iff_ne.mpr (onRight j),Bool.zero_eq_false])
    have full := (AffineRelativeBasis.select_exact base es a (raw_cut_free n a)).mp hm
    have last := (wire_exact ..).mp (full _ (coupled_row hi))
    simp [a,beq_eq_false_iff_ne.mpr (onRight i)] at last
  have lower : es.length ≤ kept.length := nodup.length_le_of_subset all
  have enough : n ≤ kept.length := calc
    n = es.length := count.symm
    _ ≤ kept.length := lower
  exact Nat.le_antisymm ((AffineRelativeBasis.select_length base es).trans_eq count) enough


theorem family_rebased_rank (n : Nat) (large : 2 ≤ n) :
    (CutStream.cutRows (strengthen (prepare (coupled n false)) (side n)).1 (side n)).length ≤ 1 := by
  let p := prepare (coupled n false)
  let s := strengthen p (side n)
  let base := CutStream.cutBoard s.1 (side n)
  let gen : Rows := [wire n false 0]
  have exactGen : AffineRelativeBasis.Presents base s.1 gen := by
    intro a ha
    constructor
    · intro h
      have pivot := (wire_exact n false 0 a).mp (h _ (by simp [gen]))
      apply (holds_append ..).mpr
      refine ⟨?_,local_board (added_local p (side n)) ha⟩
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have small := List.mem_range.mp hi
      apply (wire_exact ..).mpr
      rw [← left_carries small ha,← right_carries small ha]
      simpa using pivot
    · intro h e he
      have eq : e = wire n false 0 := by simpa [gen] using he
      subst e
      exact ((holds_append ..).mp h).1 _ (coupled_row (by omega))
  obtain ⟨a,ha,_⟩ := (strengthen_exact p (side n) (prepare_valid _ (coupled_width n false))).mpr
    ((family_sat n false large).mpr rfl)
  have hb : base.Holds a := (holds_append ..).mpr
    ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,ha⟩,
      (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
  exact AffineRelativeBasis.select_minimal base s.1 gen ⟨a,(holds_append ..).mpr ⟨ha,hb⟩⟩ exactGen


theorem family_rank_one (n : Nat) (large : 2 ≤ n) :
    (CutStream.cutRows (strengthen (prepare (coupled n false)) (side n)).1 (side n)).length = 1 := by
  let p := prepare (coupled n false)
  let s := strengthen p (side n)
  let g := side n
  have bounded : (CutStream.cutRows s.1 g).length ≤ 1 := family_rebased_rank n large
  by_contra wrong
  change (CutStream.cutRows s.1 g).length ≠ 1 at wrong
  have empty : CutStream.cutRows s.1 g = [] := List.length_eq_zero_iff.mp (by omega)
  have constants (b : Bool) : s.1.Holds (fun _ => b) := by
    apply ((strengthen_models p g (prepare_valid _ (coupled_width n false)) _).mpr ?_).1
    constructor
    · intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact (wire_exact ..).mpr (by cases b <;> rfl)
    · change (((chain 0 (2*n) n) ++ (chain n (3*n) n)).eval (fun _ => b)) = true
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨chain_constant 0 (2*n) n b,chain_constant n (3*n) n b⟩
  let a := CutStream.splice g (fun _ => false) (fun _ => true)
  have valid : s.1.Holds a := ThreeBitBranch.splice_cut (constants false) (constants true)
    (fun e he => False.elim (by simp [empty] at he))
  have first := ((holds_append ..).mp valid).1 _ (coupled_row (n := n) (twist := false) (i := 0) (by omega))
  have impossible := (wire_exact n false 0 a).mp first
  have left : 0 ∈ g := side_left (by omega)
  have right : n ∉ g := by simpa using side_right (n := n) (i := 0) (by omega)
  simp [a,CutStream.splice,left,right,Bool.add_eq_xor] at impossible


theorem family_twist_gate (n : Nat) (large : 2 ≤ n) :
    XORSAT.solve (strengthen (prepare (coupled n true)) (side n)).1 = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hit
  let p := prepare (coupled n true)
  let s := strengthen p (side n)
  obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff s.1).mp hit
  have board : (CutStream.cutBoard s.1 (side n)).Holds a := (holds_append ..).mpr
    ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,ha⟩,
      (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
  have orig : (coupled n true).1.Holds a := ((holds_append ..).mp ha).1
  have zero := (wire_exact n true 0 a).mp (orig _ (coupled_row (by omega)))
  have last := (wire_exact n true (n-1) a).mp (orig _ (coupled_row (by omega)))
  have hlast : n-1 < n := by omega
  have endAt : n-1+1 = n := by omega
  rw [← left_carries hlast board,← right_carries hlast board,endAt] at last
  have bad : 1 ≠ n := by omega
  simp [beq_eq_false_iff_ne.mpr bad] at zero
  simp [zero] at last


theorem family_agenda (n : Nat) (large : 2 ≤ n) :
    (PartialJoin.agenda n (CutStream.cutRows (coupled n false).1 (side n))).length = 2^n ∧
    (PartialJoin.agenda 1 (CutStream.cutRows (strengthen (prepare (coupled n false)) (side n)).1 (side n))).length = 2 := by
  have raw := family_raw_rank n
  have rebased := family_rank_one n large
  constructor
  · rw [PartialJoin.agenda_count (Nat.le_of_eq raw),raw]
  · rw [PartialJoin.agenda_count (Nat.le_of_eq rebased),rebased]
    rfl


theorem genuine_pair_without_units :
    let s := coupled 4 false
    s.2.eval (fun _ => false) = true ∧ s.2.eval (fun _ => true) = true ∧
    (encodes ⟨[0,3],false⟩).all (fun c => !s.2.contains c) = true ∧
    checks s.2 ⟨[0,3],false⟩ = true := by
  refine ⟨?_,?_,by decide +kernel,?_⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨chain_constant 0 8 4 false,chain_constant 4 12 4 false⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨chain_constant 0 8 4 true,chain_constant 4 12 4 true⟩
  · apply (checks_exact (coupled_width 4 false) (by decide : [0,3].length ≤ 2)).mpr
    intro a ha
    exact (equal_row ..).mpr (chain_equal (i := 3) (coupled_body (n := 4) (twist := false) ha).1 (by decide))

#print axioms coupled_width
#print axioms family_sat
#print axioms family_raw_rank
#print axioms family_rebased_rank
#print axioms family_rank_one
#print axioms family_twist_gate
#print axioms family_agenda
#print axioms genuine_pair_without_units

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase.Controls
