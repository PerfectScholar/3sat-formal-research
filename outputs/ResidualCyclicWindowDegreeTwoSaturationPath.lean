import ResidualCyclicWindowDegreeTwoSaturation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_iff)

set_option maxHeartbeats 6500000

private def edge (i : Nat) : Clause Nat := [(i,true),(i+1,true)]

def positivePath (lo : Nat) : Nat → Formula
  | 0 => [[(lo,true)]]
  | n+1 => edge lo :: positivePath (lo+1) n

private theorem mem_path {lo n : Nat} {r : Clause Nat} :
    r ∈ positivePath lo n ↔ r = [(lo+n,true)] ∨ ∃ i,lo ≤ i ∧ i < lo+n ∧ r = edge i := by
  induction n generalizing lo with
  | zero =>
    simp [positivePath]
    intro i low high _
    omega
  | succ n ih =>
    rw [positivePath,List.mem_cons,ih]
    constructor
    · rintro (rfl | rfl | ⟨i,lower,upper,rfl⟩)
      · exact Or.inr ⟨lo,le_rfl,by omega,rfl⟩
      · exact Or.inl (by rw [show lo+1+n = lo+(n+1) by omega])
      · exact Or.inr ⟨i,by omega,by omega,rfl⟩
    · rintro (rfl | ⟨i,lower,upper,rfl⟩)
      · exact Or.inr (Or.inl (by rw [show lo+(n+1) = lo+1+n by omega]))
      · by_cases h : i = lo
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inr ⟨i,by omega,by omega,rfl⟩)

private theorem edge_name {i : Nat} {l : Literal Nat} (has : l ∈ edge i) :
    l.1 = i ∨ l.1 = i+1 := by
  simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at has
  exact has.imp (congrArg Prod.fst) (congrArg Prod.fst)

private theorem path_names {lo n v : Nat} :
    v ∈ (positivePath lo n).distinctVars ↔ lo ≤ v ∧ v ≤ lo+n := by
  rw [CNF.mem_distinctVars]
  constructor
  · intro used
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
    rcases mem_path.mp hr with rfl | ⟨i,lower,upper,rfl⟩
    · have same := congrArg Prod.fst (List.mem_singleton.mp hb)
      change v = lo+n at same
      omega
    · have range := edge_name hb
      change v = i ∨ v = i+1 at range
      omega
  · rintro ⟨lower,upper⟩
    by_cases h : v=lo+n
    · subst v
      exact CNF.mem_vars.mpr ⟨_,mem_path.mpr (Or.inl rfl),true,by simp⟩
    · exact CNF.mem_vars.mpr ⟨_,mem_path.mpr (Or.inr ⟨v,lower,by omega,rfl⟩),true,by simp [edge]⟩

private theorem path_neighbor {lo n u v : Nat} (edgeHit : adjacent (positivePath lo n) u v = true) :
    u = v+1 ∨ v = u+1 := by
  obtain ⟨different,r,hr,⟨s,hs⟩,⟨t,ht⟩⟩ := adjacent_iff.mp edgeHit
  rcases mem_path.mp hr with rfl | ⟨i,_,_,rfl⟩
  · exact (different ((congrArg Prod.fst (List.mem_singleton.mp hs)).trans
      (congrArg Prod.fst (List.mem_singleton.mp ht)).symm)).elim
  · have us : u=i ∨ u=i+1 := edge_name hs
    have vs : v=i ∨ v=i+1 := edge_name ht
    omega

private theorem path_degree (lo n v : Nat) : (neighborNames (positivePath lo n) v).length ≤ 2 := by
  have unique : (neighborNames (positivePath lo n) v).Nodup :=
    (CNF.nodup_distinctVars _).filter _
  have pocket : neighborNames (positivePath lo n) v ⊆ [v-1,v+1] := by
    intro u used
    have adj := path_neighbor (neighbor_iff.mp used)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact unique.length_le_of_subset pocket

private theorem eligible_path {lo n v : Nat} :
    v ∈ eligible (positivePath lo n) ↔ lo ≤ v ∧ v ≤ lo+n := by
  rw [eligible,List.mem_filter,path_names]
  exact and_iff_left (decide_eq_true (path_degree lo n v))

private theorem first_chosen (lo n : Nat) : lo ∈ selected (positivePath lo n) := by
  apply List.mem_filter.mpr
  refine ⟨eligible_path.mpr (by omega),?_⟩
  have off : (eligible (positivePath lo n)).any
      (fun w => decide (w < lo) && adjacent (positivePath lo n) lo w) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hit
    obtain ⟨w,hw,on⟩ := List.any_eq_true.mp hit
    exact (Nat.not_lt_of_ge (eligible_path.mp hw).1) (of_decide_eq_true (Bool.and_eq_true_iff.mp on).1)
  simp [off]

private theorem only_first {lo n v : Nat} (chosen : v ∈ selected (positivePath lo n)) : v = lo := by
  obtain ⟨live,keep⟩ := List.mem_filter.mp chosen
  obtain ⟨lower,upper⟩ := eligible_path.mp live
  by_contra diff
  let before := v-1
  have less : before < v := by dsimp [before]; omega
  have active : before ∈ eligible (positivePath lo n) := eligible_path.mpr (by dsimp [before]; omega)
  have head : edge before ∈ positivePath lo n := mem_path.mpr
    (Or.inr ⟨before,by dsimp [before]; omega,by dsimp [before]; omega,rfl⟩)
  have adjacentBefore : adjacent (positivePath lo n) v before = true :=
    adjacent_iff.mpr ⟨by omega,edge before,head,⟨true,by simp [edge,show before+1=v by omega]⟩,
      ⟨true,by simp [edge]⟩⟩
  have hit : (eligible (positivePath lo n)).any (fun w => decide (w<v) && adjacent (positivePath lo n) v w) = true :=
    List.any_eq_true.mpr ⟨before,active,by simp [less,adjacentBefore]⟩
  simp [hit] at keep

private theorem path_batch (lo n : Nat) : selected (positivePath lo n) = [lo] := by
  have incl : selected (positivePath lo n) ⊆ [lo] :=
    fun _ h => List.mem_singleton.mpr (only_first h)
  have chosen := first_chosen lo n
  have unique : (selected (positivePath lo n)).Nodup := ((CNF.nodup_distinctVars _).filter _).filter _
  have small := unique.length_le_of_subset incl
  cases h : selected (positivePath lo n) with
  | nil => simp [h] at chosen
  | cons head tail =>
    have nil : tail = [] := List.length_eq_zero_iff.mp (by simp only [h,List.length_cons,List.length_nil] at small; omega)
    have eq : lo=head := by simpa [h,nil] using chosen
    simp [nil,eq]

private theorem path_sign {lo n : Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ positivePath lo n) (hl : l ∈ r) : l.2 = true := by
  rcases mem_path.mp hr with rfl | ⟨i,_,_,rfl⟩
  · exact congrArg Prod.snd (List.mem_singleton.mp hl)
  · simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at hl
    exact hl.elim (congrArg Prod.snd) (congrArg Prod.snd)

private theorem path_extend (lo n : Nat) (a : Nat → Bool) : extend (positivePath lo n) lo a = true := by
  apply (extend_exact _ _ _).mpr
  refine ⟨true,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨old,touch⟩ := List.mem_filter.mp hr
  obtain ⟨l,hl,owned⟩ := List.any_eq_true.mp touch
  have same : l.1=lo := by simpa [BoundedPivot.endpoints] using owned
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [same,path_sign old hl]⟩

private theorem path_output (lo n : Nat) :
    project (positivePath lo n) = TwoTerminal.outsideRows (positivePath lo n) [lo] := by
  have yes (ks : List Nat) (a : Nat → Bool) :
      compatible (positivePath lo n) [lo] ks a = true := by
    apply compatible_true.mpr
    intro v hv _
    have eq := List.mem_singleton.mp hv
    subst v
    exact path_extend lo n a
  have empty (ks : List Nat) : summarize (positivePath lo n) [lo] ks = [] := by
    unfold summarize table
    simp [yes,PairProjection.TwoBoundary.emit]
  rw [project,output,path_batch]
  simp [empty]

theorem project_positivePath (lo n : Nat) :
    project (positivePath lo (n+1)) = positivePath (lo+1) n := by
  rw [path_output,positivePath,TwoTerminal.outsideRows,List.filter_cons]
  have h : TwoTerminal.touches [lo] (edge lo) = true :=
    (TwoTerminal.touches_iff ..).mpr ⟨(lo,true),by simp [edge],by simp⟩
  simp only [h,Bool.not_true]
  apply List.filter_eq_self.mpr
  intro r hr
  have off : TwoTerminal.touches [lo] r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro touch
    obtain ⟨l,hl,hit⟩ := (TwoTerminal.touches_iff ..).mp touch
    have live : l.1 ∈ (positivePath (lo+1) n).distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    have low := (path_names.mp live).1
    have eq := List.mem_singleton.mp hit
    omega
  simp [off]

theorem project_positivePath_unit (lo : Nat) : project (positivePath lo 0) = [] := by
  rw [path_output]
  simp [positivePath,TwoTerminal.outsideRows,TwoTerminal.touches]

theorem positivePath_iterate (lo n k : Nat) (bound : k ≤ n) :
    project^[k] (positivePath lo n) = positivePath (lo+k) (n-k) := by
  induction k generalizing n lo with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply,project_positivePath,ih _ _ (by omega)]
      rw [show lo+1+k = lo+(k+1) by omega,show n-k = n+1-(k+1) by omega]

theorem positivePath_needs_all_rounds (lo n : Nat) :
    (∀ k ≤ n, eligible (project^[k] (positivePath lo n)) ≠ []) ∧
      project^[n+1] (positivePath lo n) = [] := by
  constructor
  · intro k hk
    rw [positivePath_iterate _ _ _ hk]
    have live : lo+k ∈ eligible (positivePath (lo+k) (n-k)) := eligible_path.mpr (by omega)
    intro empty
    simp [empty] at live
  · rw [Function.iterate_succ_apply',positivePath_iterate _ _ _ le_rfl,Nat.sub_self,project_positivePath_unit]

theorem positivePath_name_count (lo n : Nat) : (positivePath lo n).distinctVars.length = n+1 := by
  have same : (positivePath lo n).distinctVars.Perm (List.range' lo (n+1)) := by
    apply (List.perm_ext_iff_of_nodup (CNF.nodup_distinctVars _) List.nodup_range').mpr
    intro v
    rw [path_names,List.mem_range'_1]
    omega
  simpa using same.length_eq

#print axioms positivePath_name_count
#print axioms project_positivePath
#print axioms positivePath_needs_all_rounds

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
