import ResidualSettledCirculant

namespace CanonicalResidual.SettledCutBarriers

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ParityElimination.WidthTwo.IsolatedTriangles (resolveTwoReads settleSource)

set_option maxRecDepth 24000
set_option maxHeartbeats 11500000

theorem positive_rows_survive_false {f : CNF Nat} {v : Nat}
    (consistent : ∀ r ∈ f, (v,true) ∈ r → (v,false) ∉ r) :
    SinglePairPivot.rowCount f (v,true) ≤ (BoundedPivot.phase (f,v) false).length := by
  rw [BoundedPivot.phase,CNF.restrict,List.length_map]
  change SinglePairPivot.rowCount f (v,true) ≤
    ((f.filter (PairProjection.touches (v,v))).filter (fun r => decide ((v,false) ∉ r))).length
  rw [List.filter_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro r hr hit
  have member := List.contains_iff_mem.mp hit
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (consistent r hr member),(SinglePairPivot.touches_iff ..).mpr (.inr member)⟩

theorem settle_of_positive_rows {f : CNF Nat} (both : PureSweep.BothSigns f)
    (consistent : ∀ r ∈ f,∀ v : Nat, (v,true) ∈ r → (v,false) ∉ r)
    (dense : ∀ v ∈ f.vars, 2 ≤ SinglePairPivot.rowCount f (v,true)) :
    settleSource f = f := by
  have noPivot : SinglePairPivot.pick f = none := by
    apply List.find?_eq_none.mpr
    intro v live pass
    have small := (SinglePairPivot.eligible_iff _).mp pass false
    have large := (dense v live).trans (positive_rows_survive_false (fun r hr => consistent r hr v))
    omega
  have reduced : SinglePairPivot.reduce f = f := by simp [SinglePairPivot.reduce,noPivot]
  have fixed : resolveTwoReads f = f := by
    rw [resolveTwoReads,PureSweep.prepare_of_both both,SinglePairPivot.prepare,Function.iterate_fixed reduced]
  exact Function.iterate_fixed fixed f.length


private theorem trim_cons (n : Nat) (pins : List Nat) (i v : Nat) :
    trim n (v::pins) i = (trim n pins i).filter (fun w => decide (w ≠ v)) := by
  unfold trim
  rw [List.filter_filter]
  apply List.filter_congr
  intro w _
  by_cases eq : w = v
  · subst w; simp
  · simp [eq]

private theorem keeps_cons (n : Nat) (pins : List Nat) (i v : Nat) :
    keeps n (v::pins) i = (keeps n pins i && !(span n i).contains v) := by
  rw [Bool.eq_iff_iff,keeps_iff,Bool.and_eq_true,keeps_iff]
  simp only [List.mem_cons,not_or,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro both
    exact ⟨fun w h => (both w h).2,fun h => (both v (List.contains_iff_mem.mp h)).1 rfl⟩
  · rintro ⟨old,miss⟩ w h
    exact ⟨fun eq => miss (List.contains_iff_mem.mpr (eq ▸ h)),old w h⟩

private theorem filter_signed_true (xs : List Nat) (v : Nat) :
    (signed true xs).filter (fun l => decide (l ≠ (v,true))) =
      signed true (xs.filter (fun w => decide (w ≠ v))) := by
  unfold signed
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro w _
  simp

private theorem filter_signed_false (xs : List Nat) (v : Nat) :
    (signed false xs).filter (fun l => decide (l ≠ (v,true))) = signed false xs := by
  apply List.filter_eq_self.mpr
  rintro ⟨w,b⟩ seen
  have bit := (mem_signed.mp seen).2
  simp [bit]

theorem cofactor_restrict_false (n : Nat) (pins : List Nat) (v : Nat) :
    (cofactor n pins).restrict v false = cofactor n (v::pins) := by
  simp only [cofactor,CNF.restrict,List.filter_append,List.map_append,List.filter_map,List.map_map,Bool.not_false]
  congr 1
  · have keep : (List.range n).filter
        ((fun (c : Clause Nat) => decide ((v,false) ∉ c)) ∘ fun i => signed true (trim n pins i)) = List.range n :=
      List.filter_eq_self.mpr (fun _ _ => by simp [Function.comp_apply,mem_signed])
    rw [keep]
    apply List.map_congr_left
    intro i _
    exact (filter_signed_true (trim n pins i) v).trans (congrArg (signed true) (trim_cons n pins i v).symm)
  · rw [List.filter_filter]
    have same : (fun i => ((fun (c : Clause Nat) => decide ((v,false) ∉ c)) ∘
          fun i => signed false (span n i)) i && keeps n pins i) =
        keeps n (v::pins) := by
      funext i
      rw [keeps_cons,Bool.and_comm]
      congr 1
      simp [Function.comp_apply,mem_signed]
    rw [same]
    apply List.map_congr_left
    intro i _
    exact filter_signed_false (span n i) v

def back (n v d : Nat) : Nat := (v+n-d)%n

theorem back_position {n v d : Nat} (wide : 6 < n) (live : v < n) (offset : d ∈ offsets) :
    (back n v d+d)%n = v := by
  have enough : d ≤ v+n := by have k := offset_le offset; omega
  have h := (Nat.mod_modEq (v+n-d) n).add_right d
  change (back n v d+d)%n = (v+n-d+d)%n at h
  rw [Nat.sub_add_cancel enough,Nat.add_mod_right,Nat.mod_eq_of_lt live] at h
  exact h

private theorem back_unique {n v i d : Nat} (wide : 6 < n) (live : v < n) (idx : i < n)
    (offset : d ∈ offsets) (seen : (i+d)%n = v) : i = back n v d := by
  have equ : i+d ≡ back n v d+d [MOD n] := seen.trans (back_position wide live offset).symm
  have same := Nat.ModEq.add_right_cancel' d equ
  have back_lt : back n v d < n := Nat.mod_lt _ (by omega)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt idx,Nat.mod_eq_of_lt back_lt] using same

private theorem back_inj {n v a b : Nat} (wide : 6 < n) (live : v < n)
    (ha : a ∈ offsets) (hb : b ∈ offsets) (eq : back n v a = back n v b) : a = b := by
  have phases : back n v a+a ≡ back n v a+b [MOD n] :=
    (back_position wide live ha).trans ((eq ▸ back_position wide live hb).symm)
  have same := Nat.ModEq.add_left_cancel' (back n v a) phases
  have sa : a < n := (offset_le ha).trans_lt (by omega)
  have sb : b < n := (offset_le hb).trans_lt (by omega)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt sa,Nat.mod_eq_of_lt sb] using same

def incidenceRows (n v : Nat) : List Nat :=
  (List.range n).filter (fun i => (span n i).contains v)

theorem incidenceRows_mem {n i v : Nat} : i ∈ incidenceRows n v ↔ i < n ∧ v ∈ span n i := by
  simp [incidenceRows]

theorem incidenceRows_three {n v : Nat} (wide : 6 < n) (live : v < n) :
    (incidenceRows n v).length = 3 := by
  have mapClean : (offsets.map (back n v)).Nodup :=
    offsets_nodup.map_on (fun _ ha _ hb => back_inj wide live ha hb)
  have clipped : (incidenceRows n v).Nodup := (List.nodup_range).filter _
  have same {i : Nat} : i ∈ incidenceRows n v ↔ i ∈ offsets.map (back n v) := by
    rw [incidenceRows_mem,List.mem_map]
    constructor
    · rintro ⟨hi,there⟩
      obtain ⟨d,hd,seen⟩ := mem_span.mp there
      exact ⟨d,hd,(back_unique wide live hi hd seen).symm⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨Nat.mod_lt _ (by omega),mem_span.mpr ⟨d,hd,back_position wide live hd⟩⟩
  have eq := le_antisymm (clipped.length_le_of_subset (fun _ => same.mp))
    (mapClean.length_le_of_subset (fun _ => same.mpr))
  simpa only [List.length_map,offsets_length] using eq

theorem cofactor_no_empty {n : Nat} {pins : List Nat} (wide : 6 < n) (cap : pins.length ≤ 2) :
    ∀ r ∈ cofactor n pins,r ≠ [] := by
  intro r used empty
  rcases cofactor_rows used with ⟨i,hi,rfl⟩ | ⟨i,hi,keep,rfl⟩
  · have miss : trim n pins i = [] := List.length_eq_zero_iff.mp (by
      have len := congrArg List.length empty
      simpa only [signed,List.length_map,List.length_nil] using len)
    have subs : span n i ⊆ pins := by
      intro v here
      by_contra free
      simpa only [miss,List.not_mem_nil] using (show v ∈ trim n pins i from mem_trim.mpr ⟨here,free⟩)
    have size := (span_nodup (i := i) (by omega : 3 < n)).length_le_of_subset subs
    simp only [span,List.length_map,offsets_length] at size
    omega
  · have len := congrArg List.length empty
    simp [signed,span,offsets] at len

private theorem negative_incident {n v : Nat} {pins : List Nat} (wide : 6 < n)
    (cap : pins.length ≤ 2) (live : v < n) (free : v ∉ pins) :
    ∃ i < n, v ∈ span n i ∧ keeps n pins i = true := by
  classical
  by_contra none
  let rows := (incidenceRows n v).toFinset
  have hit (i : Nat) (entry : i ∈ rows) : ∃ w ∈ pins, w ∈ span n i := by
    have row := incidenceRows_mem.mp (List.mem_toFinset.mp entry)
    by_contra noPin
    have ok : keeps n pins i = true := keeps_iff.mpr (fun w hm wp => noPin ⟨w,wp,hm⟩)
    exact none ⟨i,row.1,row.2,ok⟩
  let pick (i : Nat) := if h : i ∈ rows then (hit i h).choose else 0
  have desc {i : Nat} (entry : i ∈ rows) : pick i ∈ pins ∧ pick i ∈ span n i := by
    simpa only [pick,dite_eq_left entry] using (hit i entry).choose_spec
  have le : rows.card ≤ pins.toFinset.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro i hi
      exact List.mem_toFinset.mpr (desc hi).1
    · intro i hi j hj eq
      obtain ⟨ri,vi⟩ := incidenceRows_mem.mp (List.mem_toFinset.mp hi)
      obtain ⟨rj,vj⟩ := incidenceRows_mem.mp (List.mem_toFinset.mp hj)
      have diff : v ≠ pick i := fun same => free (same ▸ (desc hi).1)
      exact spans_linear wide ri rj diff vi vj (desc hi).2 (eq.symm ▸ (desc hj).2)
  have three : rows.card = 3 := by
    change (incidenceRows n v).toFinset.card = 3
    rw [List.toFinset_card_of_nodup (show (incidenceRows n v).Nodup from (List.nodup_range).filter _),
      incidenceRows_three wide live]
  have bounded := List.toFinset_card_le pins
  omega

private theorem positive_occurrences {n v : Nat} {pins : List Nat} (wide : 6 < n) (live : v < n)
    (free : v ∉ pins) : 3 ≤ SinglePairPivot.rowCount (cofactor n pins) (v,true) := by
  rw [SinglePairPivot.rowCount,cofactor,List.countP_append,List.countP_map]
  have same : ((fun (r : Clause Nat) => r.contains (v,true)) ∘ fun i => signed true (trim n pins i)) =
      (fun i => (span n i).contains v) := by
    funext i
    change (signed true (trim n pins i)).contains (v,true) = (span n i).contains v
    rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem,mem_signed,mem_trim]
    simp [free]
  rw [same,List.countP_eq_length_filter]
  change 3 ≤ (incidenceRows n v).length + _
  rw [incidenceRows_three wide live]
  omega

theorem cofactor_fixed {n : Nat} {pins : List Nat} (wide : 6 < n) (cap : pins.length ≤ 2) :
    settleSource (cofactor n pins) = cofactor n pins := by
  apply settle_of_positive_rows
  · intro v live b
    obtain ⟨hi,free⟩ := cofactor_vars.mp (CNF.mem_distinctVars.mpr live)
    cases b with
    | false =>
      obtain ⟨i,idx,seen,keep⟩ := negative_incident wide cap hi free
      exact ⟨_,negative_row idx keep,mem_signed.mpr ⟨seen,rfl⟩⟩
    | true =>
      exact ⟨_,positive_row hi,mem_signed.mpr ⟨mem_trim.mpr ⟨span_seed hi,free⟩,rfl⟩⟩
  · intro r used v yes no
    rcases cofactor_rows used with ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
    · exact Bool.false_ne_true (mem_signed.mp no).2
    · exact Bool.false_ne_true ((mem_signed.mp yes).2).symm
  · intro v live
    obtain ⟨hi,free⟩ := cofactor_vars.mp (CNF.mem_distinctVars.mpr live)
    exact (by decide : 2 ≤ 3).trans (positive_occurrences wide hi free)

#print axioms cofactor_restrict_false
#print axioms incidenceRows_three
#print axioms cofactor_no_empty
#print axioms cofactor_fixed

end CanonicalResidual.SettledCutBarriers
