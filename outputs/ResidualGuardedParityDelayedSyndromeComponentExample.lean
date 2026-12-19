import ResidualGuardedParityDelayedSyndromeReduced
import ResidualGuardedParityDelayedFactoredSyndromeSharp

/-! Independent crossing guards generate a global exponential table and separate constant-size tables. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open Cslib.Logic.PL Cslib.Complexity
open OrderLower (leftName rightName)
open CanonicalResidual (vars mem_vars mem_touched)
open CanonicalResidual.Separator (component component_least component_seed IsBoundary)

def unit (v : Nat) : Factor := ([v],[[]])

def units (n : Nat) : Body := (List.range (2*n)).map unit

private theorem units_holds (n : Nat) (a : Assignment) : Holds (units n) a := by
  intro f hf
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  exact ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩

theorem units_valid (n : Nat) : Valid (units n) := by
  constructor
  · intro f hf F hF
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    obtain rfl := List.mem_singleton.mp hF
    simp [Affine.scope]
  · apply List.pairwise_map.mpr
    apply (List.nodup_range (n := 2*n)).imp
    intro u v ne w hw hw'
    exact ne ((List.mem_singleton.mp hw).symm.trans (List.mem_singleton.mp hw'))

private theorem unit_support (n v : Nat) : v ∈ support (units n) ↔ v < 2*n := by
  constructor
  · intro h
    obtain ⟨f,hf,hv⟩ := mem_support.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
    have eq : v = w := List.mem_singleton.mp hv
    exact eq.symm ▸ List.mem_range.mp hw
  · exact fun h => mem_support.mpr ⟨unit v,List.mem_map_of_mem (List.mem_range.mpr h),List.mem_cons_self⟩

private def pairEq {n : Nat} (i : Fin n) : Eqn := ⟨[leftName i,rightName i],false⟩

private theorem guard_index {n : Nat} {e : Eqn} (he : e ∈ localGuards n) : ∃ i : Fin n, e = pairEq i := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact ⟨i,rfl⟩

private theorem quotient {n : Nat} (i : Fin n) {v : Nat} (hv : v ∈ (pairEq i).vars) : v/2 = i := by
  simp only [pairEq,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> simp only [leftName,rightName] <;> omega

private theorem below_width {n : Nat} (e : Eqn) (he : e ∈ localGuards n) (v : Nat) (hv : v ∈ e.vars) :
    v < 2*n := by
  obtain ⟨i,rfl⟩ := guard_index he
  have half := quotient i hv
  have limit := i.isLt
  omega

private theorem prepared (n : Nat) :
    prepare (localGuards n) (units n) = (localGuards n,localize (localGuards n) (units n)) := by
  have noFree : unclaimed (localGuards n) (units n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨name,hidden⟩ := List.mem_filter.mp hv
    obtain ⟨e,he,mentions⟩ := XORSAT.mem_labels.mp name
    have present := (unit_support n v).mpr (below_width e he v mentions)
    have inside : (support (units n)).contains v = true := List.contains_iff_mem.mpr present
    simp only [inside,Bool.not_true,Bool.false_eq_true] at hidden
  have allShared : sharedRows (localGuards n) (units n) = localGuards n := by
    apply List.filter_eq_self.mpr
    intro e he
    have notFit : (units n).any (fits e) = false := by
      apply Bool.eq_false_iff.mpr
      intro covered
      obtain ⟨f,hf,atF⟩ := List.any_eq_true.mp covered
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨i,rfl⟩ := guard_index he
      have inside := (fits_exact ..).mp atF
      have left : leftName i = v := List.mem_singleton.mp (inside List.mem_cons_self)
      have right : rightName i = v := List.mem_singleton.mp (inside (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [leftName,rightName] at left right
      omega
    simp only [notFit,Bool.not_false]
  simp only [prepare,projectFree,noFree,List.isEmpty_nil,ite_true,allShared]

private def scopePair {n : Nat} (i : Fin n) : Finset Nat := {leftName i,rightName i}

private theorem scopePair_exact {n : Nat} (i : Fin n) (v : Nat) : v ∈ scopePair i ↔ v/2 = i := by
  simp only [scopePair,Finset.mem_insert,Finset.mem_singleton,leftName,rightName]
  omega

private abbrev shaped (n : Nat) := localize (localGuards n) (units n)
private abbrev incidence (n : Nat) := Blocks.graph (localGuards n) (shaped n)

private theorem same_edge {n : Nat} {r : CanonicalResidual.Row} (hr : r ∈ incidence n)
    {p q : Nat × Bool} (hp : p ∈ r) (hq : q ∈ r) : p.1/2 = q.1/2 := by
  have names {ns : List Nat} {p : Nat × Bool} (lit : p ∈ Blocks.edge ns) : p.1 ∈ ns := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp lit)
    exact hv
  rcases List.mem_append.mp (List.mem_toFinset.mp hr) with fromFactor | fromGuard
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp fromFactor
    obtain ⟨old,hOld,rfl⟩ := List.mem_map.mp hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hOld
    have left : p.1 = v := List.mem_singleton.mp (names hp)
    have right : q.1 = v := List.mem_singleton.mp (names hq)
    rw [left,right]
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp fromGuard
    obtain ⟨i,rfl⟩ := guard_index he
    exact (quotient i (names hp)).trans (quotient i (names hq)).symm

private theorem vertex_bound {n v : Nat} (live : v ∈ vars (incidence n)) : v < 2*n := by
  rcases List.mem_append.mp ((Blocks.graph_labels ..).mp live) with inScopes | inRows
  · obtain ⟨f,hf,inside⟩ := mem_support.mp inScopes
    obtain ⟨old,hOld,rfl⟩ := List.mem_map.mp hf
    exact (unit_support ..).mp (mem_support.mpr ⟨old,hOld,inside⟩)
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp inRows
    exact below_width e he v hv

private theorem component_shape {n v : Nat} (live : v ∈ vars (incidence n)) :
    ∃ i : Fin n, component (incidence n) ∅ v = scopePair i := by
  let i : Fin n := ⟨v/2,by have := vertex_bound live; omega⟩
  have inPair : v ∈ scopePair i := (scopePair_exact ..).mpr rfl
  have closed : IsBoundary (incidence n) ∅ (scopePair i) := by
    intro w used
    obtain ⟨r,hr,b,wLit⟩ := mem_vars.mp used
    obtain ⟨present,p,hp,inScope⟩ := mem_touched.mp hr
    have same := same_edge present wLit hp
    exact Finset.mem_union_left _ ((scopePair_exact ..).mpr (same.trans ((scopePair_exact ..).mp inScope)))
  let S := component (incidence n) ∅ v
  have seen : v ∈ S := component_seed ..
  have rowPresent : pairEq i ∈ localGuards n := List.mem_map_of_mem (List.mem_finRange i)
  have vIn : v ∈ (pairEq i).vars := by
    simpa only [scopePair,Finset.mem_insert,Finset.mem_singleton,pairEq,List.mem_cons,List.not_mem_nil,or_false]
      using inPair
  have block : S ∈ Blocks.components (localGuards n) (shaped n) := Finset.mem_image.mpr ⟨v,live,rfl⟩
  have covers := Blocks.edge_within block (Blocks.graph_row rowPresent) ((Blocks.meets_exact ..).mpr ⟨v,vIn,seen⟩)
  refine ⟨i,Finset.Subset.antisymm (component_least closed inPair) ?_⟩
  intro w hw
  exact covers w (by simpa only [scopePair,Finset.mem_insert,Finset.mem_singleton,pairEq,
    List.mem_cons,List.not_mem_nil,or_false] using hw)

private theorem local_guard_nodup (n : Nat) : (localGuards n).Nodup := by
  apply (List.nodup_finRange n).map
  intro i j equal
  have lhs : leftName i = leftName j := by
    have vs := congrArg AffineEquation.vars equal
    exact (List.cons.inj vs).1
  apply Fin.ext
  simp only [leftName] at lhs
  omega

private theorem rows_one {n : Nat} {S : Finset Nat}
    (part : S ∈ Blocks.componentList (localGuards n) (shaped n)) :
    (Blocks.rowsAt (localGuards n) S).length ≤ 1 := by
  obtain ⟨v,live,rfl⟩ := Finset.mem_image.mp ((Blocks.componentList_exact ..).mp part)
  obtain ⟨i,eq⟩ := component_shape live
  have same (e : Eqn) (he : e ∈ Blocks.rowsAt (localGuards n) (scopePair i)) :
      e ∈ [pairEq i] := by
    obtain ⟨original,active⟩ := List.mem_filter.mp he
    obtain ⟨j,rfl⟩ := guard_index original
    obtain ⟨w,hw,hScope⟩ := (Blocks.meets_exact ..).mp active
    have sameIndex : j = i := Fin.ext ((quotient j hw).symm.trans ((scopePair_exact ..).mp hScope))
    subst j
    exact List.mem_cons_self
  rw [eq]
  exact List.Nodup.length_le_of_subset ((local_guard_nodup n).filter _) same

theorem separated_sizes (n : Nat) : sumTableSizes (localGuards n) (units n) ≤ 2*n := by
  rw [sumTableSizes,prepared]
  let cs := Blocks.componentList (localGuards n) (shaped n)
  have sub (S : Finset Nat) (hS : S ∈ cs) : S ∈ (List.finRange n).map scopePair := by
    obtain ⟨v,live,rfl⟩ := Finset.mem_image.mp ((Blocks.componentList_exact ..).mp hS)
    obtain ⟨i,eq⟩ := component_shape live
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,eq.symm⟩
  have count : cs.length ≤ n := by
    have byCount : cs.length ≤ ((List.finRange n).map scopePair).length :=
      List.Nodup.length_le_of_subset (List.nodup_dedup _ : cs.Nodup) sub
    exact byCount.trans_eq (by simp)
  have size (S : Finset Nat) (hS : S ∈ cs) : tableSize (Blocks.rowsAt (localGuards n) S)
      (Blocks.factorsAt (shaped n) S) ≤ 2 := by
    let H := Blocks.rowsAt (localGuards n) S
    let factors := Blocks.factorsAt (shaped n) S
    have cap := (checkRows_length H factors).trans ((GuardBasis.compact_length H).trans (rows_one hS))
    have valid := Blocks.factorsAt_valid (shaped n) S (localize_valid (localGuards n) (units n) (units_valid n))
    exact (tableSize_rows H factors valid).trans (Nat.pow_le_pow_right (by decide) cap)
  have sum (ls : List (Finset Nat)) (inCs : ls ⊆ cs) :
      (ls.map (fun S => tableSize (Blocks.rowsAt (localGuards n) S)
        (Blocks.factorsAt (shaped n) S))).sum ≤ 2*ls.length := by
    induction ls with
    | nil => simp
    | cons S tail ih =>
      have next := size S (inCs List.mem_cons_self)
      have rest := ih (fun Q hQ => inCs (List.mem_cons_of_mem _ hQ))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
      omega
  exact (sum cs (fun _ h => h)).trans (Nat.mul_le_mul_left 2 count)

theorem unsplit_sizes (n : Nat) :
    (table (localGuards n) (units n ++ [free (localGuards n) (units n)])).length = 2^n := by
  apply Nat.le_antisymm
  · simpa only [localGuards_length] using acceptsRows_table_bound (localGuards n) (units n) (units_valid n)
  · rw [← words_length]
    apply List.Nodup.length_le_of_subset (words_nodup _)
    intro s hs
    have wanted := all_local_signatures n s ((words_exact _ _).mp hs)
    obtain ⟨a,_,hit⟩ := (completed_exact _ _ (AffineView.sources_valid n) _).mp wanted
    exact (completed_exact _ _ (units_valid n) _).mpr ⟨a,units_holds n a,hit⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.separated_sizes
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.unsplit_sizes
