import ResidualMixedPivot
import ResidualJointPivotFamily

/-! A ternary family with no eligible single pivot and an eligible interacting pair. -/
namespace CanonicalResidual.MixedPivot

open Cslib.Logic.PL
open JointPivot (family leftNames rightNames collapsed)
open SinglePairPivot (rowCount touches_iff)

private def cap (k : Nat) : Nat := 3 + 2*k
private def padNames (k : Nat) : List Nat := 2 :: List.range' 3 (2*k)
private def anchor (k : Nat) (i : Fin 3) : Nat := cap k + i.val

private def frameRow (x y z : Bool) : Clause (Fin 3) := [(0,x),(1,y),(2,z)]

private def frame : CNF (Fin 3) :=
  [frameRow false false true,frameRow false true false,frameRow false true true,
   frameRow true false false,frameRow true false true,frameRow true true false,frameRow true true true]

private def guardRows (k v : Nat) (b : Bool) : CNF Nat :=
  [[(v,b),(anchor k 0,true),(anchor k 1,true)],[(v,b),(anchor k 1,true),(anchor k 2,true)],
   [(v,b),(anchor k 2,true),(anchor k 0,true)]]

private def guard (k v : Nat) : CNF Nat := guardRows k v false ++ guardRows k v true

def padding (k : Nat) : CNF Nat := (padNames k).flatMap (guard k) ++ frame.relabel (anchor k)

def fixture (k : Nat) : CNF Nat := family k ++ padding k

private theorem padNames_iff (k v : Nat) : v ∈ padNames k ↔ 2 ≤ v ∧ v < cap k := by
  simp [padNames,cap,List.mem_range'_1]
  omega

private theorem anchor_inj (k : Nat) : Function.Injective (anchor k) := by
  intro x y eq
  apply Fin.ext
  exact Nat.add_left_cancel eq

private theorem fresh {k v : Nat} (hv : v ∈ padNames k) (i : Fin 3) : v ≠ anchor k i := by
  have before := ((padNames_iff k v).mp hv).2
  unfold anchor
  omega

private theorem phase_names (x y : Bool) (ns : List Nat) {r : Clause Nat}
    (hr : r ∈ JointPivot.guardedPhase x y ns) :
    ∃ v ∈ ns, r = [(0,!x),(1,!y),(v,true)] := by
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hr
  exact ⟨v,hv,eq.symm⟩

private theorem source_row (k : Nat) {r : Clause Nat} (hr : r ∈ family k) :
    ∃ x y v, v ∈ padNames k ∧ r = [(0,x),(1,y),(v,true)] := by
  simp only [family,List.mem_append] at hr
  rcases hr with ((a | b) | c) | d
  · obtain ⟨v,hv,rfl⟩ := phase_names _ _ _ a
    have bounds := List.mem_range'_1.mp hv
    exact ⟨_,_,v,(padNames_iff _ _).mpr (by unfold cap; omega),rfl⟩
  · obtain ⟨v,hv,rfl⟩ := phase_names _ _ _ b
    exact ⟨_,_,v,List.mem_cons.mpr (.inl (List.mem_singleton.mp hv)),rfl⟩
  · obtain ⟨v,hv,rfl⟩ := phase_names _ _ _ c
    refine ⟨_,_,v,(padNames_iff _ _).mpr ?_,rfl⟩
    rcases List.mem_cons.mp hv with rfl | inside
    · unfold cap
      omega
    · have bounds := List.mem_range'_1.mp inside
      unfold cap
      omega
  · obtain ⟨v,hv,rfl⟩ := phase_names _ _ _ d
    have bounds := List.mem_range'_1.mp hv
    exact ⟨_,_,v,(padNames_iff _ _).mpr (by unfold cap; omega),rfl⟩

private theorem frame_shape {r : Clause (Fin 3)} (hr : r ∈ frame) :
    ∃ x y z, r = frameRow x y z := by
  simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,_,_,rfl⟩

private theorem guard_shape {k v : Nat} {r : Clause Nat} (hr : r ∈ guard k v) :
    ∃ (b : Bool) (i j : Fin 3), i ≠ j ∧ r = [(v,b),(anchor k i,true),(anchor k j,true)] := by
  simp only [guard,guardRows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  all_goals exact ⟨_,_,_,by decide,rfl⟩

private theorem padding_names {k : Nat} {r : Clause Nat} (hr : r ∈ padding k) (l : Literal Nat) (hl : l ∈ r) :
    l.1 ∈ padNames k ∨ ∃ i : Fin 3, l.1 = anchor k i := by
  rcases List.mem_append.mp hr with local_ | border
  · obtain ⟨v,hv,hrow⟩ := List.mem_flatMap.mp local_
    obtain ⟨b,i,j,_,rfl⟩ := guard_shape hrow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact .inl hv
    · exact .inr ⟨i,rfl⟩
    · exact .inr ⟨j,rfl⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp border
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact .inr ⟨p.1,rfl⟩

private theorem padding_away {k : Nat} {r : Clause Nat} (hr : r ∈ padding k) (l : Literal Nat) (hl : l ∈ r) :
    2 ≤ l.1 := by
  rcases padding_names hr l hl with regular | ⟨i,same⟩
  · exact ((padNames_iff _ _).mp regular).1
  · rw [same,anchor,cap]
    omega

theorem fixture_shape (k : Nat) : ∀ r ∈ fixture k, r.length = 3 ∧ (r.map Prod.fst).Nodup := by
  intro r hr
  rcases List.mem_append.mp hr with body | pad
  · obtain ⟨x,y,v,hv,rfl⟩ := source_row k body
    have lower := ((padNames_iff _ _).mp hv).1
    have n0 : 0 ≠ v := by omega
    have n1 : 1 ≠ v := by omega
    simp [n0,n1]
  · rcases List.mem_append.mp pad with local_ | border
    · obtain ⟨v,hv,hrow⟩ := List.mem_flatMap.mp local_
      obtain ⟨b,i,j,apart,rfl⟩ := guard_shape hrow
      have off : anchor k i ≠ anchor k j := fun h => apart (anchor_inj _ h)
      simp [fresh hv i,fresh hv j,off]
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp border
      obtain ⟨x,y,z,rfl⟩ := frame_shape hs
      have n01 : anchor k 0 ≠ anchor k 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (anchor_inj _ h)
      have n02 : anchor k 0 ≠ anchor k 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (anchor_inj _ h)
      have n12 : anchor k 1 ≠ anchor k 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (anchor_inj _ h)
      simp [Clause.relabel,frameRow,n01,n02,n12]

private theorem covered_names {k v : Nat} (hv : v ∈ (fixture k).vars) :
    v = 0 ∨ v = 1 ∨ v ∈ padNames k ∨ ∃ i : Fin 3, v = anchor k i := by
  obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with old | pad
  · obtain ⟨x,y,w,hw,rfl⟩ := source_row k old
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩
    · exact .inl eq
    · exact .inr (.inl eq)
    · exact .inr (.inr (.inl (eq.symm ▸ hw)))
  · exact .inr (.inr (padding_names pad (v,b) hit))

private theorem block_sublist {α β : Type} {xs : List α} {v : α} (listed : v ∈ xs) (addRows : α → List β) :
    (addRows v).Sublist (xs.flatMap addRows) := by
  induction xs with
  | nil => simp at listed
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp listed with rfl | later
    · exact List.sublist_append_left ..
    · exact (ih later).trans (List.sublist_append_right ..)

private theorem count_from_block {f g : CNF Nat} (sub : g.Sublist f) {l : Literal Nat}
    (found : ∀ r ∈ g, l ∈ r) : g.length ≤ rowCount f l := by
  have intact : g.filter (·.contains l) = g := List.filter_eq_self.mpr fun r hr =>
    List.contains_iff_mem.mpr (found r hr)
  rw [rowCount,List.countP_eq_length_filter,← intact]
  exact (sub.filter _).length_le

private theorem guard_count (k v : Nat) (hv : v ∈ padNames k) (b : Bool) :
    3 ≤ rowCount (fixture k) (v,b) := by
  have inner : (guardRows k v b).Sublist (guard k v) := by
    cases b
    · exact List.sublist_append_left ..
    · exact List.sublist_append_right ..
  have whole : (guardRows k v b).Sublist (fixture k) := by
    refine (inner.trans (block_sublist hv (guard k))).trans ?_
    exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)
  exact count_from_block whole (by intro r hr; simp [guardRows] at hr; rcases hr with rfl | rfl | rfl <;> simp)

private theorem anchor_count (k : Nat) (i : Fin 3) (b : Bool) : 3 ≤ rowCount (fixture k) (anchor k i,b) := by
  let sub := frame.filter fun r => r.contains (i,b)
  have small : 3 ≤ sub.length := by
    fin_cases i <;> cases b <;> decide
  have inherited : (sub.map (Clause.relabel (anchor k))).Sublist (fixture k) := by
    exact ((List.filter_sublist (l := frame)).map _).trans
      ((List.sublist_append_right ..).trans (List.sublist_append_right ..))
  have many : 3 ≤ (sub.map (Clause.relabel (anchor k))).length := by simpa only [List.length_map] using small
  refine many.trans (count_from_block inherited ?_)
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have has := List.contains_iff_mem.mp (List.mem_filter.mp hs).2
  exact List.mem_map.mpr ⟨(i,b),has,rfl⟩

private theorem not_dual {r : Clause Nat} (clean : (r.map Prod.fst).Nodup) (v : Nat) :
    ¬ ((v,false) ∈ r ∧ (v,true) ∈ r) := by
  intro ⟨neg,pos⟩
  have injective := List.inj_on_of_nodup_map clean
  have same : (v,false) = (v,true) := injective neg pos rfl
  simp at same

private theorem phase_lengths {f : CNF Nat} (v : Nat)
    (noDual : ∀ r ∈ f, ¬ ((v,false) ∈ r ∧ (v,true) ∈ r)) :
    (∀ b, (BoundedPivot.phase (f,v) b).length = rowCount f (v,!b)) ∧
      (BoundedPivot.localRows (f,v)).length =
        (BoundedPivot.phase (f,v) false).length + (BoundedPivot.phase (f,v) true).length := by
  let kept (b : Bool) (r : Clause Nat) := decide ((v,b) ∉ r)
  let local_ := BoundedPivot.localRows (f,v)
  have phase_len (b : Bool) : (BoundedPivot.phase (f,v) b).length = (local_.filter (kept b)).length := by
    rw [BoundedPivot.phase,CNF.restrict,List.length_map]
  have rowcounts (b : Bool) : (BoundedPivot.phase (f,v) b).length = rowCount f (v,!b) := by
    rw [phase_len,rowCount,List.countP_eq_length_filter]
    change (((f.filter (PairProjection.touches (v,v))).filter (kept b)).length) = _
    rw [List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro r hr
    rw [Bool.eq_iff_iff]
    have notBoth := noDual r hr
    cases b <;>
      simp only [Bool.and_eq_true,kept,decide_eq_true_eq,touches_iff,List.contains_iff_mem,Bool.not_false,Bool.not_true] <;>
      tauto
  have complement : local_.filter (kept true) = local_.filter (fun r => !kept false r) := by
    apply List.filter_congr
    intro r hr
    have seen := List.mem_filter.mp hr
    have one := (touches_iff v r).mp seen.2
    have both := noDual r seen.1
    rw [Bool.eq_iff_iff]
    simp only [kept,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_not]
    tauto
  refine ⟨rowcounts,?_⟩
  rw [phase_len false,phase_len true,complement,← List.length_append]
  exact (List.filter_append_perm (kept false) local_).length_eq.symm

private theorem large_signs_rejected (f : CNF Nat) (v : Nat)
    (clean : ∀ r ∈ f, (r.map Prod.fst).Nodup) (counts : ∀ b, 3 ≤ rowCount f (v,b)) :
    WidthFreePivot.eligible (f,v) = false := by
  obtain ⟨sizes,total⟩ := phase_lengths v (fun r hr => not_dual (clean r hr) v)
  have left : 3 ≤ (BoundedPivot.phase (f,v) false).length := by rw [sizes]; exact counts true
  have right : 3 ≤ (BoundedPivot.phase (f,v) true).length := by rw [sizes]; exact counts false
  apply Bool.eq_false_iff.mpr
  intro ok
  have bound : (BoundedPivot.phase (f,v) false).length * (BoundedPivot.phase (f,v) true).length ≤
      (BoundedPivot.localRows (f,v)).length := of_decide_eq_true ok
  rw [total] at bound
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le right
  rw [ha,hb] at bound
  nlinarith

private theorem padding_touch {k : Nat} {r : Clause Nat} (hr : r ∈ padding k) {ends : Ends}
    (first : ends.1 < 2) (second : ends.2 < 2) : PairProjection.touches ends r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,hl,used⟩ := List.any_eq_true.mp yes
  have lo := padding_away hr l hl
  simp only [Bool.or_eq_true,beq_iff_eq] at used
  rcases used with h | h <;> omega

private theorem local_unpadded (k : Nat) (ends : Ends) (a : ends.1 < 2) (b : ends.2 < 2) :
    PairProjection.localRows (fixture k,ends) = PairProjection.localRows (family k,ends) := by
  have empty : (padding k).filter (PairProjection.touches ends) = [] := List.filter_eq_nil_iff.mpr fun r hr => by
    simp [padding_touch hr a b]
  simp [PairProjection.localRows,fixture,List.filter_append,empty]

theorem fixture_single_fixed (k : Nat) (large : 3 ≤ k) : WidthFreePivot.pick (fixture k) = none := by
  rw [WidthFreePivot.pick,List.find?_eq_none]
  have ends (v : Nat) (small : v < 2) : WidthFreePivot.eligible (fixture k,v) = WidthFreePivot.eligible (family k,v) := by
    have same : BoundedPivot.localRows (fixture k,v) = BoundedPivot.localRows (family k,v) :=
      local_unpadded k (v,v) small small
    let test (g : CNF Nat) := decide ((g.restrict v false).length * (g.restrict v true).length ≤ g.length)
    exact congrArg test same
  intro v hv yes
  rcases covered_names hv with rfl | rfl | left | ⟨i,rfl⟩
  · rw [ends 0 (by decide)] at yes
    exact Bool.false_ne_true ((JointPivot.both_single_fail k large true).symm.trans yes)
  · rw [ends 1 (by decide)] at yes
    exact Bool.false_ne_true ((JointPivot.both_single_fail k large false).symm.trans yes)
  · exact Bool.false_ne_true ((large_signs_rejected _ _ (fun r hr => (fixture_shape k r hr).2)
      (guard_count k v left)).symm.trans yes)
  · exact Bool.false_ne_true ((large_signs_rejected _ _ (fun r hr => (fixture_shape k r hr).2)
      (anchor_count k i)).symm.trans yes)

theorem fixture_joint_eligible (k : Nat) (large : 3 ≤ k) : JointPivot.eligible (fixture k,(0,1)) = true := by
  have same := local_unpadded k (0,1) (by decide) (by decide)
  have phases : JointPivot.pool (fixture k,(0,1)) = JointPivot.pool (family k,(0,1)) := by
    simp only [JointPivot.pool,PairProjection.phase,same]
  obtain ⟨g,pass,_,_⟩ := JointPivot.family_joint_pass k large
  have h : JointPivot.eligible (family k,(0,1)) = true := by
    by_contra no
    simp [JointPivot.tryPair,no] at pass
  have equal : JointPivot.summaryCount (fixture k,(0,1)) = JointPivot.summaryCount (family k,(0,1)) := by
    simp only [JointPivot.summaryCount,phases]
  apply decide_eq_true
  rw [equal,same]
  exact of_decide_eq_true h

private theorem first_names (k : Nat) : 0 ∈ (fixture k).vars ∧ 1 ∈ (fixture k).vars := by
  have row : [(0,true),(1,false),(2,true)] ∈ fixture k := by
    rw [fixture,family]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_cons_self
  exact ⟨CNF.mem_vars.mpr ⟨_,row,true,by simp⟩,CNF.mem_vars.mpr ⟨_,row,false,by simp⟩⟩

theorem fixture_mixed_advances (k : Nat) (large : 3 ≤ k) :
    (∀ r ∈ fixture k, r.length = 3 ∧ (r.map Prod.fst).Nodup) ∧
      WidthFreePivot.pick (fixture k) = none ∧ ∃ ends, pickPair (fixture k) = some ends ∧
      (step (fixture k)).vars.toFinset.card + 2 ≤ (fixture k).vars.toFinset.card := by
  have found : pickPair (fixture k) ≠ none := by
    intro stop
    have forbidden := (pair_none _).mp stop 0 (first_names k).1 1 (first_names k).2 (by decide)
    exact Bool.false_ne_true (forbidden.symm.trans (fixture_joint_eligible k large))
  refine ⟨fixture_shape k,fixture_single_fixed k large,?_⟩
  cases chosen : pickPair (fixture k) with
  | none => exact (found chosen).elim
  | some b =>
    refine ⟨b,rfl,?_⟩
    obtain ⟨left,right,apart,_⟩ := picked_pair chosen
    simpa [step,fixture_single_fixed k large,pairStep,chosen] using
      JointPivot.removes_two_active (fixture k,b) apart left right

private theorem frame_eval (a : Fin 3 → Bool) : frame.eval a = true ↔ a 0 = true ∧ a 1 = true ∧ a 2 = true := by
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [frame,frameRow,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z]

theorem padding_eval (k : Nat) (a : Nat → Bool) : (padding k).eval a = true ↔
    a (anchor k 0) = true ∧ a (anchor k 1) = true ∧ a (anchor k 2) = true := by
  rw [padding,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,frame_eval]
  constructor
  · exact And.right
  · intro all
    have bits (i : Fin 3) : a (anchor k i) = true := by
      fin_cases i
      · exact all.1
      · exact all.2.1
      · exact all.2.2
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,all⟩
    intro r hr
    obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp hr
    obtain ⟨b,i,j,_,rfl⟩ := guard_shape seen
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(anchor k i,true),by simp,bits i⟩

theorem fixture_pair_residual (k : Nat) (large : 3 ≤ k) :
    (JointPivot.output (fixture k,(0,1))).length = (padding k).length + k ∧
      ∀ a : Nat → Bool, (JointPivot.output (fixture k,(0,1))).eval a = (padding k ++ collapsed k).eval a := by
  have same := local_unpadded k (0,1) (by decide) (by decide)
  have pools : JointPivot.pool (fixture k,(0,1)) = JointPivot.pool (family k,(0,1)) := by
    simp only [JointPivot.pool,PairProjection.phase,same]
  have summaries : JointPivot.summary (fixture k,(0,1)) = JointPivot.summary (family k,(0,1)) := by
    simp only [JointPivot.summary,pools]
  have removed : PairProjection.outsideRows (family k,(0,1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨x,y,v,_,rfl⟩ := source_row k hr
    change ¬ (!PairProjection.touches (0,1) [(0,x),(1,y),(v,true)]) = true
    simp [PairProjection.touches]
  have kept : (padding k).filter (fun r => !PairProjection.touches (0,1) r) = padding k := by
    apply List.filter_eq_self.mpr
    intro r hr
    simp [padding_touch hr (ends := (0,1)) (by decide) (by decide)]
  have outside : PairProjection.outsideRows (fixture k,(0,1)) = padding k := by
    change ((family k ++ padding k).filter fun r => !PairProjection.touches (0,1) r) = _
    rw [List.filter_append,kept]
    change PairProjection.outsideRows (family k,(0,1)) ++ padding k = _
    rw [removed,List.nil_append]
  rw [JointPivot.output,outside,summaries]
  refine ⟨?_,?_⟩
  · rw [List.length_append,JointPivot.summary_count,JointPivot.family_summary_count k large]
  · intro a
    have eval := Bool.eq_iff_iff.mpr ((JointPivot.output_exact (family k,(0,1)) a).trans
      (JointPivot.collapsed_exact k a).symm)
    rw [JointPivot.output,removed,List.nil_append] at eval
    rw [CNF.eval_append,CNF.eval_append,eval]

end CanonicalResidual.MixedPivot

#print axioms CanonicalResidual.MixedPivot.fixture_single_fixed
#print axioms CanonicalResidual.MixedPivot.fixture_mixed_advances
#print axioms CanonicalResidual.MixedPivot.fixture_pair_residual
