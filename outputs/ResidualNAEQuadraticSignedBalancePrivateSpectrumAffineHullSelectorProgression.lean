import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorFactorSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

open Factor (Domain Code minimum minimum_sound minimum_complete full)
set_option maxHeartbeats 3000000

def pieces (d : Int) (m : Nat) : Domain :=
  (List.range m.size).map fun j=>d*((m/2^j-m/2^(j+1):Nat):Int)

theorem pieces_length (d : Int) (m : Nat) : (pieces d m).length=m.size := by
  simp [pieces]

theorem pieces_step (d : Int) (m : Nat) (pos : 0<m) :
    pieces d m=(d*((m-m/2:Nat):Int))::pieces d (m/2) := by
  unfold pieces
  rw [show m.size=(m/2).size+1 from (Nat.size_div_two_add_one pos.ne').symm]
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro j _
    change d*((m/2^(j+1)-m/2^(j+1+1):Nat):Int)=d*((m/2/2^j-m/2/2^(j+1):Nat):Int)
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    simp [pow_succ,Nat.mul_comm]

theorem pieces_exact (b d : Int) (m : Nat) (z : Int) :
    z∈Factor.sums b (pieces d m)↔∃ j : Nat,j≤m ∧ z=b+d*(j:Int) := by
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    by_cases small : m=0
    · subst m
      simp [pieces,Factor.sums]
    · have halfLt : m/2<m := Nat.div_lt_self (Nat.pos_of_ne_zero small) (by decide)
      have split : m/2+(m-m/2)=m := by omega
      have gap : m-m/2≤m/2+1 := by omega
      rw [pieces_step d m (Nat.pos_of_ne_zero small),Factor.sums]
      constructor
      · intro mem
        rcases List.mem_append.mp mem with old|extra
        · obtain ⟨j,jm,eq⟩ := (ih (m/2) halfLt z).mp old
          exact ⟨j,by omega,eq⟩
        · obtain ⟨t,tm,rfl⟩ := List.mem_map.mp extra
          obtain ⟨j,jm,eq⟩ := (ih (m/2) halfLt t).mp tm
          refine ⟨j+(m-m/2),by omega,?_⟩
          rw [eq]
          push_cast
          ring
      · rintro ⟨j,jm,eq⟩
        by_cases low : j≤m/2
        · exact List.mem_append_left _ ((ih (m/2) halfLt z).mpr ⟨j,low,eq⟩)
        · apply List.mem_append_right _
          let k := j-(m-m/2)
          have km : k≤m/2 := by dsimp [k]; omega
          have sum : k+(m-m/2)=j := by dsimp [k]; omega
          refine List.mem_map.mpr ⟨b+d*(k:Int),(ih (m/2) halfLt _).mpr ⟨k,km,rfl⟩,?_⟩
          rw [eq,←sum]
          push_cast
          ring

def grid (b d : Int) (m : Nat) : Domain :=
  (List.range (m+1)).map fun (j : Nat)=>b+d*(j:Int)

theorem grid_exact (b d : Int) (m : Nat) (z : Int) :
    z∈grid b d m↔∃ j : Nat,j≤m ∧ z=b+d*(j:Int) := by
  constructor
  · intro mem
    obtain ⟨j,jm,eq⟩ := List.mem_map.mp mem
    exact ⟨j,by have := List.mem_range.mp jm; omega,eq.symm⟩
  · rintro ⟨j,jm,eq⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),eq.symm⟩

theorem grid_length (b d : Int) (m : Nat) : (grid b d m).length=m+1 := by simp [grid]

theorem grid_nodup (b d : Int) (m : Nat) (pos : 0<d) : (grid b d m).Nodup := by
  apply List.Nodup.map
  · intro a c eq
    change b+d*(a:Int)=b+d*(c:Int) at eq
    have mul : d*(a:Int)=d*(c:Int) := by omega
    have same : (a:Int)=(c:Int) := mul_left_cancel₀ (by omega : d≠0) mul
    exact_mod_cast same
  · exact List.nodup_range

def stride (ds : Domain) (b : Int) : Int :=
  (minimum (ds.filter fun z=>z != b)).getD b-b

def spanCount (ds : Domain) : Nat := ds.dedup.length-1

def checkGrid (ds : Domain) (candidate : Domain) : Bool := full ds candidate && full candidate ds

theorem check_exact (ds candidate : Domain) :
    checkGrid ds candidate=true↔∀ z,z∈ds↔z∈candidate := by
  simp only [checkGrid,Bool.and_eq_true,Factor.full,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨f,g⟩ z
    exact ⟨f z,g z⟩
  · intro f
    exact ⟨fun z zm=>(f z).mp zm,fun z zm=>(f z).mpr zm⟩

def recognize (ds : Domain) : Option Code :=
  match minimum ds with
  | none=>none
  | some b=>
    let d := stride ds b
    let m := spanCount ds
    if checkGrid ds (grid b d m) then some (b,pieces d m) else none

theorem recognize_exact (ds : Domain) (b : Int) (ws : Domain) (h : recognize ds=some (b,ws)) :
    (∀ z,z∈ds↔z∈Factor.sums b ws) ∧ ws.length=(ds.dedup.length-1).size := by
  unfold recognize at h
  split at h
  · contradiction
  · rename_i a ha
    dsimp only at h
    split at h
    · rename_i check
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun z=>((check_exact _ _).mp check z).trans ((grid_exact _ _ _ z).trans (pieces_exact _ _ _ z).symm),?_⟩
      rw [pieces_length]
      rfl
    · contradiction

theorem grid_count (ds : Domain) (b d : Int) (m : Nat) (pos : 0<d)
    (fit : ∀ z,z∈ds↔z∈grid b d m) : ds.dedup.length=m+1 := by
  rw [←grid_length b d m]
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset (List.nodup_dedup _) (fun z zm=>(fit z).mp (List.mem_dedup.mp zm))
  · exact List.Nodup.length_le_of_subset (grid_nodup b d m pos) (fun z zm=>List.mem_dedup.mpr ((fit z).mpr zm))

theorem recognize_complete (ds : Domain) (b d : Int) (m : Nat) (pos : 0<d)
    (fit : ∀ z,z∈ds↔z∈grid b d m) :
    recognize ds=some (b,pieces d m) := by
  have base : b∈ds := (fit b).mpr ((grid_exact b d m b).mpr ⟨0,by omega,by simp⟩)
  have low (z : Int) (zm : z∈ds) : b≤z := by
    obtain ⟨j,_,eq⟩ := (grid_exact b d m z).mp ((fit z).mp zm)
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg pos.le (Int.natCast_nonneg _))
  have hbase := minimum_complete ds b base low
  have hm : spanCount ds=m := by unfold spanCount; rw [grid_count ds b d m pos fit]; omega
  unfold recognize
  rw [hbase]
  dsimp only
  rw [hm]
  by_cases zero : m=0
  · rw [zero] at fit ⊢
    have strideGrid : grid b (stride ds b) 0=grid b d 0 := by simp [grid]
    rw [strideGrid,(check_exact _ _).mpr fit]
    simp [pieces]
  · have first : b+d∈ds := (fit _).mpr ((grid_exact b d m _).mpr ⟨1,by omega,by simp⟩)
    have chosen : b+d∈ds.filter (fun z=>z != b) := by
      simp [first,show b+d≠b by omega]
    have secondLow (z : Int) (zm : z∈ds.filter (fun z=>z != b)) : b+d≤z := by
      have mem := List.mem_filter.mp zm
      obtain ⟨j,_,eq⟩ := (grid_exact b d m z).mp ((fit z).mp mem.1)
      have jpos : 1≤j := by
        by_contra h
        have j0 : j=0 := by omega
        have same : z=b := by simpa [j0] using eq
        simp [same] at mem
      rw [eq]
      have ge : d*1≤d*(j:Int) := mul_le_mul_of_nonneg_left (by exact_mod_cast jpos) pos.le
      omega
    have hstride : stride ds b=d := by
      unfold stride
      rw [minimum_complete _ _ chosen secondLow]
      simp
    rw [hstride,(check_exact _ _).mpr fit]
    simp

theorem arbitrary_code_bound (ds : Domain) (b : Int) (ws : Domain)
    (fit : ∀ z,z∈ds↔z∈Factor.sums b ws) : ds.dedup.length≤2^ws.length := by
  rw [←Factor.sums_length b ws]
  exact (List.Nodup.length_le_of_subset (List.nodup_dedup ds)
    (fun z zm=>List.mem_dedup.mpr ((fit z).mp (List.mem_dedup.mp zm)))).trans
    (List.Sublist.length_le (List.dedup_sublist (Factor.sums b ws)))

theorem recognize_minimal (ds : Domain) (b : Int) (ws : Domain) (h : recognize ds=some (b,ws))
    (otherBase : Int) (other : Domain) (fit : ∀ z,z∈ds↔z∈Factor.sums otherBase other) :
    ws.length≤other.length := by
  have bound := arbitrary_code_bound ds otherBase other fit
  have positive : 0<ds.dedup.length := by
    have mem : b∈Factor.sums b ws := by
      clear h
      induction ws with
      | nil => simp [Factor.sums]
      | cons w ws ih => exact List.mem_append_left _ ih
    have inside := List.mem_dedup.mpr (((recognize_exact ds b ws h).1 b).mpr mem)
    exact List.length_pos_of_mem inside
  rw [(recognize_exact ds b ws h).2,Nat.size_le]
  omega

#print axioms pieces_length
#print axioms pieces_step
#print axioms pieces_exact
#print axioms grid_nodup
#print axioms recognize_exact
#print axioms recognize_complete
#print axioms arbitrary_code_bound
#print axioms recognize_minimal

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression


