import ResidualAffineCoverTwoCutsLearningFixture

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within)
open AffineCoverGuard.Restriction (rank)
open AffineRelativeBasis (holds_append select select_exact select_minimal select_sublist)
open AffineCoverGrouped (side_exact)

set_option maxRecDepth 14800
set_option maxHeartbeats 1650000

private def Supported (e : Eqn) (i : Fin 3) : Prop := ∀ v ∈ e.vars,v ∈ zone i

private theorem block_data (changed : Bool) (i : Fin 3) :
    (block changed i).all (fun d =>
      (XORSAT.solve d && (rank [] d == 2)) &&
        d.all (fun e => e.vars.all (fun v => (decide (v<9)) && (zone i).contains v))) = true := by
  fin_cases i <;> cases changed <;> decide +kernel

private theorem block_spec {changed : Bool} {i : Fin 3} {d : Equations} (used : d ∈ block changed i) :
    XORSAT.Satisfiable d ∧ rank [] d = 2 ∧ ∀ e ∈ d,∀ v ∈ e.vars, v < 9 ∧ v ∈ zone i := by
  have facts := List.all_eq_true.mp (block_data changed i) d used
  simp only [Bool.and_eq_true] at facts
  obtain ⟨⟨live,two⟩,scope⟩ := facts
  refine ⟨(XORSAT.solve_eq_true_iff d).mp live,beq_iff_eq.mp two,?_⟩
  intro e present v source
  have location := List.all_eq_true.mp (List.all_eq_true.mp scope e present) v source
  simp only [Bool.and_eq_true] at location
  obtain ⟨low,place⟩ := location
  exact ⟨of_decide_eq_true low,List.contains_iff_mem.mp place⟩

private theorem zone_disjoint {i j : Fin 3} {v : Nat} (apart : i ≠ j)
    (l : v ∈ zone i) (r : v ∈ zone j) : False := by
  have span (k : Fin 3) (h : v ∈ zone k) : 3*k.val ≤ v ∧ v < 3*k.val+3 := by
    simp only [zone,List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have neq : i.val ≠ j.val := fun eq => apart (Fin.ext eq)
  have a := span i l
  have b := span j r
  omega

private theorem agrees_row {e : Eqn} {a b : Assignment} (same : ∀ v ∈ e.vars,a v = b v) :
    e.Holds a ↔ e.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left same]

private theorem agrees_deny {d : Equations} {a b : Assignment}
    (same : ∀ e ∈ d,∀ v ∈ e.vars,a v = b v) : d.Holds a ↔ d.Holds b := by
  exact forall₂_congr fun e used => agrees_row (same e used)

private def pins (a : Assignment) (i : Fin 3) : Equations :=
  ((List.range 9).filter fun v => !(zone i).contains v).map fun v => ⟨[v],a v⟩

private theorem pinned (a b : Assignment) (i : Fin 3) :
    (pins a i).Holds b ↔ ∀ v < 9,v ∉ zone i → b v = a v := by
  simp only [pins,AffineSystem.Holds,List.forall_mem_map,List.mem_filter,List.mem_range,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem,AffineEquation.Holds,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  exact ⟨fun all v hv outside => all v ⟨hv,outside⟩,fun all v both => all v both.1 both.2⟩

private theorem free_inside {a : Assignment} {i : Fin 3} (b : Assignment) :
    ∃ x : Assignment,(pins a i).Holds x ∧ ∀ v ∈ zone i,x v = b v := by
  let x : Assignment := fun v => if v ∈ zone i then b v else a v
  exact ⟨x,(pinned a x i).mpr (fun v _ outside => by simp [x,outside]),
    fun v inside => by simp [x,inside]⟩

private theorem block_live_free {a : Assignment} {i : Fin 3} {changed : Bool} {d : Equations}
    (used : d ∈ block changed i) : XORSAT.Satisfiable (d ++ pins a i) := by
  obtain ⟨alive,_,scope⟩ := block_spec used
  obtain ⟨b,hit⟩ := alive
  obtain ⟨x,base,on⟩ := free_inside (a := a) (i := i) b
  have still := (agrees_deny (fun e he v hv => on v (scope e he v hv).2)).mpr hit
  exact ⟨x,(holds_append ..).mpr ⟨still,base⟩⟩

private theorem block_rank_free {a : Assignment} {i : Fin 3} {changed : Bool} {d : Equations}
    (used : d ∈ block changed i) : 2 ≤ rank (pins a i) d := by
  obtain ⟨alive,two,scope⟩ := block_spec used
  let rows := select (pins a i) d
  have back (e : Eqn) (he : e ∈ rows) : e ∈ d :=
    List.mem_reverse.mp ((select_sublist ..).subset he)
  have proof (b : Assignment) (_ : AffineSystem.Holds [] b) : rows.Holds b ↔ d.Holds b := by
    obtain ⟨x,on,same⟩ := free_inside (a := a) (i := i) b
    have dEq : d.Holds x ↔ d.Holds b := agrees_deny (fun e he v hv => same v (scope e he v hv).2)
    have rowEq : rows.Holds x ↔ rows.Holds b :=
      agrees_deny (fun e he v hv => same v (scope e (back e he) v hv).2)
    exact rowEq.symm.trans ((select_exact (pins a i) d x on).trans dEq)
  have live : XORSAT.Satisfiable (d ++ []) := by simpa using alive
  have cap := select_minimal [] d rows live proof
  rw [← two]
  exact cap

private theorem slice_stable {a : Assignment} {changed : Bool}
    (model : AffineCoverClosure.Holds (fixture changed) a) (i : Fin 3) :
    AffineCoverClosure.Stable (fixture changed).2 (pins a i) := by
  intro d used live
  have listed : d ∈ (List.finRange 3).flatMap (block changed) := used
  obtain ⟨j,_,there⟩ := List.mem_flatMap.mp listed
  by_cases same : i=j
  · subst j
    have := block_rank_free (a := a) there
    change 1 < rank (pins a i) d
    omega
  · obtain ⟨_,_,scope⟩ := block_spec there
    obtain ⟨b,both⟩ := live
    obtain ⟨hit,pinnedBoard⟩ := (holds_append ..).mp both
    have unchanged (e : Eqn) (he : e ∈ d) (v : Nat) (hv : v ∈ e.vars) : b v = a v := by
      obtain ⟨h,place⟩ := scope e he v hv
      exact (pinned a b i).mp pinnedBoard v h (fun mem => zone_disjoint same mem place)
    exact (model.2 d used ((agrees_deny unchanged).mp hit)).elim

private theorem ask_not_true_on_untouched_zone {changed : Bool} {e f : Eqn} {i j k : Fin 3}
    (srcE : Supported e i) (srcF : Supported f j) (notI : k ≠ i) (notJ : k ≠ j) :
    ask (cell (fixture changed) e f) ≠ some true := by
  intro got
  obtain ⟨a,m⟩ := (ask_correct _ true got).mp rfl
  obtain ⟨fOn,prior⟩ := (cut_exact (cut (fixture changed) e) f a).mp m
  obtain ⟨eOn,complete⟩ := (cut_exact (fixture changed) e a).mp prior
  let query : Query := cell (fixture changed) e f
  have inside : Within (pins a k) query.1 := by
    intro b on
    have eqNames (r : Eqn) (k' : Fin 3) (under : Supported r k') (apart : k ≠ k') :
        r.Holds b ↔ r.Holds a := by
      apply agrees_row
      intro v hv
      have where_ := under v hv
      have bnd : v < 9 := by
        have kBound := k'.isLt
        simp only [zone,List.mem_cons,List.not_mem_nil,or_false] at where_
        omega
      exact (pinned a b k).mp on v bnd (fun has => zone_disjoint apart has where_)
    change (AffineCoverGrouped.side (AffineCoverGrouped.side [] e) f).Holds b
    exact (side_exact (AffineCoverGrouped.side [] e) f b).mpr ⟨(eqNames f j srcF notJ).mpr fOn,
      (side_exact [] e b).mpr ⟨(eqNames e i srcE notI).mpr eOn,by simp [AffineSystem.Holds]⟩⟩
  have stable : AffineCoverClosure.Stable query.2 (pins a k) := slice_stable complete k
  have allowed : Within (pins a k) (AffineCoverClosure.close query).1 :=
    AffineCoverClosure.close_greatest query inside stable
  let d := (block changed k).headD []
  have inBlock : d ∈ block changed k := by simp [d,block]
  have original : d ∈ query.2 := by
    change d ∈ (List.finRange 3).flatMap (block changed)
    exact List.mem_flatMap.mpr ⟨k,by simp,inBlock⟩
  obtain ⟨b,both⟩ := block_live_free (a := a) inBlock
  obtain ⟨hit,slice⟩ := (holds_append ..).mp both
  have present : d ∈ (AffineCoverClosure.close query).2 := pending_exact.mpr
    ⟨original,⟨b,(holds_append ..).mpr ⟨hit,allowed b slice⟩⟩⟩
  change AffineCoverPairClosure.finish (AffineCoverClosure.close query) = some true at got
  have nonempty : (AffineCoverClosure.close query).2.isEmpty = false := by
    apply Bool.eq_false_of_not_eq_true
    intro empty
    rw [List.isEmpty_iff.mp empty] at present
    exact List.not_mem_nil present
  have noResult : AffineCoverPairClosure.finish (AffineCoverClosure.close query) = none := by
    simp only [AffineCoverPairClosure.finish,nonempty,Bool.false_eq_true,ite_false]
  have impossible : (none : Option Bool) = some true := noResult.symm.trans got
  exact (by decide : (none : Option Bool) ≠ some true) impossible

open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (sums xorRow)

private theorem sums_local (rows : Equations) (i : Fin 3) {e : Eqn}
    (inside : ∀ r ∈ rows,Supported r i) (hit : e ∈ sums rows) : Supported e i := by
  induction rows generalizing e with
  | nil =>
    obtain rfl := List.mem_singleton.mp hit
    intro v hv
    exact (List.not_mem_nil hv).elim
  | cons r rest ih =>
    have tail (s : Eqn) (used : s ∈ rest) := inside s (List.mem_cons_of_mem _ used)
    rw [sums] at hit
    rcases List.mem_append.mp hit with old | newRow
    · exact ih tail old
    · obtain ⟨s,used,rfl⟩ := List.mem_map.mp newRow
      intro v hv
      change v ∈ r.vars ++ s.vars at hv
      exact (List.mem_append.mp hv).elim (inside r List.mem_cons_self v) (ih tail used v)

private theorem localized (e : Eqn) (used : e ∈ directions (fixture false)) :
    ∃ i : Fin 3,Supported e i := by
  have recorded (d : Equations) (src : d ∈ (fixture false).2) :
      ∃ i : Fin 3,∀ r ∈ d,Supported r i := by
    change d ∈ (List.finRange 3).flatMap (block false) at src
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp src
    exact ⟨i,fun e he v hv => ((block_spec inside).2.2 e he v hv).2⟩
  have origin : e ∈ (fixture false).2.flatten ++
      (fixture false).2.flatMap (fun d => sums ((select (fixture false).1 d).take 2)) :=
    List.mem_dedup.mp used
  rcases List.mem_append.mp origin with raw | generated
  · obtain ⟨d,hd,inD⟩ := List.mem_flatten.mp raw
    obtain ⟨i,inScope⟩ := recorded d hd
    exact ⟨i,inScope e inD⟩
  · obtain ⟨d,hd,output⟩ := List.mem_flatMap.mp generated
    obtain ⟨i,inScope⟩ := recorded d hd
    refine ⟨i,sums_local _ i ?_ output⟩
    intro r found
    exact inScope r (List.mem_reverse.mp ((select_sublist ..).subset (List.mem_of_mem_take found)))

theorem single_pair_cannot_return_a_model {e f : Eqn}
    (he : e ∈ directions (fixture false)) (hf : f ∈ directions (fixture false)) :
    AffineCoverTwoCuts.probe (fixture false) e f ≠ some true := by
  intro result
  obtain ⟨i,hi⟩ := localized e he
  obtain ⟨j,hj⟩ := localized f hf
  have spare : ∀ i j : Fin 3,∃ k : Fin 3,k ≠ i ∧ k ≠ j := by decide +kernel
  obtain ⟨k,ni,nj⟩ := spare i j
  have he' : Supported (AffineWidthTwo.negate e) i := hi
  have hf' : Supported (AffineWidthTwo.negate f) j := hj
  by_cases independentHere : independent (stage (fixture false) e) f = true
  · rw [probe_unshared _ _ _ independentHere] at result
    rcases (join_true ..).mp result with pos | neg
    · exact ((join_true ..).mp pos).elim (ask_not_true_on_untouched_zone hi hj ni nj)
        (ask_not_true_on_untouched_zone hi hf' ni nj)
    · exact ((join_true ..).mp neg).elim (ask_not_true_on_untouched_zone he' hj ni nj)
        (ask_not_true_on_untouched_zone he' hf' ni nj)
  · simp [probe,after,independentHere] at result

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Controls

