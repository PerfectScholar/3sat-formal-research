import ResidualPrivateLinkSaturation

/-! A rolling duplicated boundary can delay each new signed link until the preceding contraction. -/
namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Depth

open Cslib.Logic.PL

set_option maxHeartbeats 1600000
set_option maxRecDepth 22500

private def stepRow (k : Nat) : Clause Nat :=
  [(k+1,false),(k+2,true),(k+3,true)]

private def stopRow (k : Nat) : Clause Nat := [(k+1,false)]
private def frontRow (k : Nat) : Clause Nat := [(k+2,true),(k+1,true),(0,true)]

def ladder (k n : Nat) : CNF Nat :=
  (List.range' k n).map stepRow ++ [stopRow (k+n),frontRow k]

theorem ladder_length (k n : Nat) : (ladder k n).length = n+2 := by simp [ladder]

theorem ladder_simple_model (k n : Nat) : (ladder k n).eval (fun v => v == 0) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with inside | ends
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(j+1,false),by simp [stepRow],by simp⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ends
    rcases ends with rfl | rfl
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(k+n+1,false),by simp [stopRow],by simp⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),by simp [frontRow],by simp⟩

private theorem read_ladder (k n i : Nat) (hi : i < n+2) :
    (ladder k n).getD i [] =
      if i < n then stepRow (k+i) else if i = n then stopRow (k+n) else frontRow k := by
  unfold ladder
  have bound : i < ((List.range' k n).map stepRow ++ [stopRow (k+n),frontRow k]).length := by
    simpa using hi
  rw [List.getD_eq_getElem _ _ bound]
  by_cases low : i < n
  · have here : i < ((List.range' k n).map stepRow).length := by simpa using low
    rw [ite_eq_left low,List.getElem_append_left here,List.getElem_map,List.getElem_range'_1]
  · have here : ((List.range' k n).map stepRow).length ≤ i := by simpa using Nat.le_of_not_gt low
    rw [ite_eq_right low,List.getElem_append_right here]
    simp only [List.length_map,List.length_range']
    by_cases atStop : i = n
    · subst i
      simp
    · have last : i = n+1 := by omega
      subst i
      simp

private theorem negative_position {k n i v : Nat} (hi : i < n+2) :
    (v,false) ∈ (ladder k n).getD i [] ↔ i ≤ n ∧ v = k+i+1 := by
  rw [read_ladder k n i hi]
  split
  · rename_i low
    simp [stepRow,low.le]
  · rename_i low
    split
    · rename_i atStop
      subst i
      simp [stopRow]
    · have late : ¬ i ≤ n := by omega
      simp [frontRow,late]

private theorem first_positive {k n i : Nat} (hi : i < n+2) :
    (k+1,true) ∈ (ladder k n).getD i [] ↔ i = n+1 := by
  rw [read_ladder k n i hi]
  split
  · rename_i low
    have invalid : i ≠ n+1 := by omega
    simp [stepRow,invalid]
    omega
  · rename_i low
    split
    · rename_i same
      subst i
      simp [stopRow]
    · have last : i = n+1 := by omega
      simp [frontRow,last]

private theorem singleton_of_unique {A : Type} {xs : List A} {x : A}
    (nd : xs.Nodup) (used : x ∈ xs) (only : ∀ y ∈ xs,y = x) : xs = [x] := by
  classical
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup nd (by simp)).mpr
  intro y
  exact ⟨fun h => List.mem_singleton.mpr (only y h),fun h => (List.mem_singleton.mp h).symm ▸ used⟩

private theorem first_occurrences (k n : Nat) :
    occurrences (ladder k n) (k+1) false = [0] ∧ occurrences (ladder k n) (k+1) true = [n+1] := by
  have negative (i : Nat) :
      i ∈ occurrences (ladder k n) (k+1) false ↔ i = 0 := by
    rw [occurrences,SignedChoice.FixedRows.mem_occurrenceRows,List.mem_range,ladder_length]
    constructor
    · rintro ⟨bound,seen⟩
      have eq := (negative_position bound).mp seen
      omega
    · rintro rfl
      exact ⟨by omega,(negative_position (by omega)).mpr (by simp)⟩
  have positive (i : Nat) :
      i ∈ occurrences (ladder k n) (k+1) true ↔ i = n+1 := by
    rw [occurrences,SignedChoice.FixedRows.mem_occurrenceRows,List.mem_range,ladder_length]
    constructor
    · rintro ⟨bound,seen⟩
      exact (first_positive bound).mp seen
    · rintro rfl
      exact ⟨by omega,(first_positive (by omega)).mpr rfl⟩
  exact ⟨singleton_of_unique (List.nodup_range.filter _) ((negative 0).mpr rfl)
    (fun i h => (negative i).mp h),
    singleton_of_unique (List.nodup_range.filter _) ((positive (n+1)).mpr rfl)
      (fun i h => (positive i).mp h)⟩

private theorem first_only (k n : Nat) {e : Link} (used : e ∈ links (ladder k n)) :
    e = (k+1,0,n+1) := by
  have fields := (link_fields used).2
  have negBound := (fields false).1
  have posBound := (fields true).1
  change e.2.1 < (ladder k n).length at negBound
  change e.2.2 < (ladder k n).length at posBound
  have negative := (fields false).2 e.2.1 negBound |>.mpr rfl
  have positive := (fields true).2 e.2.2 posBound |>.mpr rfl
  rw [ladder_length] at negBound posBound
  obtain ⟨beforeStop,name⟩ := (negative_position negBound).mp negative
  have first : e.2.1 = 0 := by
    by_contra fresh
    let i := e.2.1 - 1
    have iLow : i < n := by dsimp [i]; omega
    have lowAddr : i < (ladder k n).length := by rw [ladder_length]; omega
    have appears : (e.1,true) ∈ (ladder k n).getD i [] := by
      rw [read_ladder k n i (by omega),ite_eq_left iLow,name]
      simp [stepRow,i]
      omega
    have left := (fields true).2 i lowAddr |>.mp appears
    by_cases secondPos : e.2.1 = 1
    · have seen : (e.1,true) ∈ (ladder k n).getD (n+1) [] := by
        rw [read_ladder k n (n+1) (by omega),ite_eq_right (by omega),ite_eq_right (by omega),name,secondPos]
        simp [frontRow]
      have right := (fields true).2 (n+1) (by rw [ladder_length]; omega) |>.mp seen
      omega
    · let j := e.2.1 - 2
      have jLow : j < n := by dsimp [j]; omega
      have seen : (e.1,true) ∈ (ladder k n).getD j [] := by
        rw [read_ladder k n j (by omega),ite_eq_left jLow,name]
        simp [stepRow,j]
        omega
      have right := (fields true).2 j (by rw [ladder_length]; omega) |>.mp seen
      dsimp [i,j] at left right
      omega
  have nameFirst : e.1 = k+1 := by simpa [first] using name
  rw [nameFirst] at positive
  exact Prod.ext nameFirst (Prod.ext first ((first_positive posBound).mp positive))

theorem ladder_link (k n : Nat) : links (ladder k n) = [(k+1,0,n+1)] := by
  obtain ⟨negative,positive⟩ := first_occurrences k n
  have read : linkAt (ladder k n) (k+1) = some (k+1,0,n+1) := by simp [linkAt,negative,positive]
  have listed : frontRow k ∈ ladder k n := by
    simp [ladder]
  have present : k+1 ∈ (ladder k n).distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨frontRow k,listed,true,by simp [frontRow]⟩)
  have member : (k+1,0,n+1) ∈ links (ladder k n) := List.mem_filterMap.mpr ⟨_,present,read⟩
  exact singleton_of_unique ((link_names_nodup _).of_map _) member (fun _ => first_only k n)

private theorem ladder_region (k n : Nat) : region (ladder k n,0) = [0,n+1] := by
  rw [region_single_link (ladder_link k n),ladder_length]
  have head : ((List.range (n+1)).filter fun i => i == 0 || i == n+1) = [0] := by
    apply singleton_of_unique (List.nodup_range.filter _)
    · simp [List.mem_range]
    · intro i hit
      obtain ⟨h,found⟩ := List.mem_filter.mp hit
      rcases Bool.or_eq_true_iff.mp found with left | right
      · exact beq_iff_eq.mp left
      · have below := List.mem_range.mp h
        have eq := beq_iff_eq.mp right
        omega
  rw [List.range_succ,List.filter_append,head]
  simp

private theorem range_middle (n : Nat) :
    ((List.range (n+2)).filter fun i => !([0,n+1] : List Nat).contains i) = List.range' 1 n := by
  rw [List.range_succ,List.filter_append]
  have beforeLast : List.range (n+1) = 0 :: List.range' 1 n := by
    rw [List.range_eq_range',List.range'_succ]
  have keepAll : (List.range' 1 n).filter (fun i => !([0,n+1] : List Nat).contains i) =
      List.range' 1 n := by
    apply List.filter_eq_self.mpr
    intro i used
    obtain ⟨start,finish⟩ := List.mem_range'_1.mp used
    have first : i ≠ 0 := by omega
    have last : i ≠ n+1 := by omega
    simp [first,last]
  have zeroOff : (!([0,n+1] : List Nat).contains 0) = false := by simp
  have lastOff : (!([0,n+1] : List Nat).contains (n+1)) = false := by simp
  rw [beforeLast]
  simp only [List.filter_cons,zeroOff,lastOff,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil,keepAll]

private theorem middle_reads (k n : Nat) :
    ((List.range' 1 (n+1)).map (fun i => (ladder k (n+1)).getD i [])) =
      (List.range' (k+1) n).map stepRow ++ [stopRow (k+1+n)] := by
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp only [List.length_map,List.length_range'] at hl
    rw [List.getElem_map,List.getElem_range'_1]
    by_cases early : i < n
    · rw [List.getElem_append_left (by simpa using early),List.getElem_map,List.getElem_range'_1]
      rw [read_ladder k (n+1) (1+i) (by omega),ite_eq_left (by omega)]
      congr 1
      omega
    · have last : i = n := by omega
      subst i
      rw [List.getElem_append_right (by simp),read_ladder k (n+1) (1+n) (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega)]
      simp [Nat.add_comm,Nat.add_left_comm]

private theorem ladder_advance (k n : Nat) : Projection.reduce (ladder k (n+1)) = ladder (k+1) n := by
  have size := ladder_length k (n+1)
  have selected := ladder_link k (n+1)
  have region_ := ladder_region k (n+1)
  have middle := middle_reads k n
  have firstRead := read_ladder k (n+1) 0 (by omega)
  have lastRead := read_ladder k (n+1) (n+2) (by omega)
  simp only [Nat.zero_lt_succ,ite_true,Nat.add_zero] at firstRead
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at lastRead
  have out : outside (ladder k (n+1)) [0,n+2] =
      (List.range' (k+1) n).map stepRow ++ [stopRow (k+1+n)] := by
    unfold outside
    rw [size,range_middle]
    exact middle
  have projected :
      summary (ladder k (n+1)) [0,n+2] [(k+1,0,n+2)] = [frontRow (k+1)] := by
    have notEnough : ¬ ([0,n+2] : List Nat).length ≤ ([(k+1,0,n+2)] : List Link).length := by simp
    rw [summary,ite_eq_right notEnough]
    simp only [border,inRegion,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.append_nil,firstRead,lastRead]
    simp [stepRow,frontRow,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have chosenLinks : localLinks (links (ladder k (n+1))) [0,n+2] = [(k+1,0,n+2)] := by
    simp [selected,localLinks,ends,SignedChoice.HallCuts.RowComponents.contained]
  simp only [selected] at chosenLinks
  unfold Projection.reduce reduceAt
  simp only [selected,List.head?_cons,Option.elim_some,ladder_length,region_,Nat.zero_lt_succ,ite_true]
  rw [chosenLinks,out,projected]
  simp [ladder,List.append_assoc]

private theorem ladder_last (k : Nat) : Projection.reduce (ladder k 0) = [[(k+2,true),(0,true)]] := by
  have selected := ladder_link k 0
  have region_ := ladder_region k 0
  simp only [Nat.zero_add] at selected region_
  unfold Projection.reduce reduceAt
  simp only [selected,List.head?_cons,Option.elim_some,ladder_length,region_,Nat.zero_lt_succ,ite_true]
  simp [outside,summary,border,inRegion,ladder,stopRow,frontRow,localLinks,ends,
    SignedChoice.HallCuts.RowComponents.contained]
  omega

theorem exact_depth (k n : Nat) :
    (∀ t ≤ n, Projection.reduce^[t] (ladder k n) = ladder (k+t) (n-t)) ∧
    Projection.reduce^[n+1] (ladder k n) = [[(k+n+2,true),(0,true)]] := by
  induction n generalizing k with
  | zero =>
    refine ⟨fun t bound => ?_,?_⟩
    · have : t = 0 := by omega
      subst t
      simp
    · simpa using ladder_last k
  | succ n ih =>
    refine ⟨fun t bound => ?_,?_⟩
    · cases t with
      | zero => simp
      | succ t =>
        rw [Function.iterate_succ_apply,ladder_advance,(ih (k+1)).1 t (by omega)]
        congr 1 <;> omega
    · rw [Function.iterate_succ_apply,ladder_advance,(ih (k+1)).2]
      congr 4
      omega

theorem no_early_fixpoint (k n : Nat) (t : Nat) (early : t ≤ n) :
    (links (Projection.reduce^[t] (ladder k n))).length = 1 := by
  rw [(exact_depth k n).1 t early,ladder_link]
  rfl

theorem settled_at_depth (k n : Nat) : links (Projection.reduce^[n+1] (ladder k n)) = [] := by
  rw [(exact_depth k n).2]
  apply List.filterMap_eq_nil_iff.mpr
  intro v _
  have negative : occurrences [[(k+n+2,true),(0,true)]] v false = [] := by
    unfold occurrences SignedChoice.FixedRows.occurrenceRows
    apply List.filter_eq_nil_iff.mpr
    intro i used
    have bound := List.mem_range.mp used
    have eq : i = 0 := by simpa using bound
    subst i
    simp
  simp [linkAt,negative]

theorem close_ladder (k n : Nat) : close (ladder k n) = [[(k+n+2,true),(0,true)]] := by
  rw [close_eq_iterate,ladder_length,Function.iterate_succ_apply',reduce_fixed (settled_at_depth k n)]
  exact (exact_depth k n).2

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Depth
