import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseUnitRadiusValid
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldQuery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem unit_fiber_radius_thick_valid (keys : List Int) (radius : Nat) (vs : List JointPoint) (q : Int) :
    intervalListValid (2*radius+1) (unitFiberLookup (unitFiberRunRadius keys radius vs) q) := by
  induction vs generalizing q with
  | nil =>
    rw [unitFiberRunRadius,unitFiberStartRadius,unit_fiber_lookup_table]
    by_cases zero : q=0
    · subst q
      by_cases mem : (0:Int)∈keys <;> simp [mem,intervalListValid]; omega
    · by_cases mem : q∈keys <;> simp [mem,zero,intervalListValid]
  | cons v vs ih =>
    rw [unitFiberRunRadius,unitFiberUpdate,unit_fiber_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem]
      apply interval_normalize_valid
      intro p hp
      simp only [List.mem_append,shiftFieldIntervals,List.mem_map] at hp
      rcases hp with (m | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
      · exact (ih q).1 p m
      · have h := (ih (q-v.1)).1 a ha
        omega
      · have h := (ih (q+v.1)).1 a ha
        omega
    · simp [mem,intervalListValid]

theorem unit_interval_unique {ps : List FieldInterval} (ordered : ps.Pairwise (fun p q=>p.2<q.1))
    {p q : FieldInterval} {x : Int} (hp : p∈ps) (hq : q∈ps)
    (pContains : unitIntervalContains p x) (qContains : unitIntervalContains q x) : p=q := by
  induction ps generalizing p q with
  | nil => contradiction
  | cons a ps ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hp with pa | hp
    · rcases List.mem_cons.mp hq with qa | hq
      · exact pa.trans qa.symm
      · have gap := first q hq
        rw [pa] at pContains
        unfold unitIntervalContains at *
        omega
    · rcases List.mem_cons.mp hq with qa | hq
      · have gap := first p hp
        rw [qa] at qContains
        unfold unitIntervalContains at *
        omega
      · exact ih rest hp hq pContains qContains
theorem unit_interval_connected_contains {ps : List FieldInterval}
    (ordered : ps.Pairwise (fun p q=>p.2<q.1)) (a b : Int) (order : a≤b)
    (covered : ∀ x,a≤x→x≤b→unitIntervalUnion ps x) :
    ∃ p∈ps,p.1≤a ∧ b<p.2 := by
  induction ps with
  | nil =>
    have h := covered a le_rfl order
    simp [unitIntervalUnion] at h
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨s,hs,contains⟩ := covered a le_rfl order
    rcases List.mem_cons.mp hs with eq | hs
    · subst s
      have ha := contains.1
      by_cases inside : b<p.2
      · exact ⟨p,List.mem_cons_self,ha,inside⟩
      · obtain ⟨z,hz,read⟩ := covered p.2 (by have eq:=contains.2; omega) (by omega)
        rcases List.mem_cons.mp hz with rfl | hz
        · unfold unitIntervalContains at read
          omega
        · have gap := first z hz
          unfold unitIntervalContains at read
          omega
    · have gap := first s hs
      have earlier : p.2<a := by
        have lo := contains.1
        omega
      have tailCovered : ∀ x,a≤x→x≤b→unitIntervalUnion ps x := by
        intro x lo hi
        obtain ⟨z,hz,hx⟩ := covered x lo hi
        rcases List.mem_cons.mp hz with rfl | hz
        · unfold unitIntervalContains at hx
          omega
        · exact ⟨z,hz,hx⟩
      obtain ⟨z,hz,lo,hi⟩ := ih rest tailCovered
      exact ⟨z,List.mem_cons_of_mem _ hz,lo,hi⟩

def radiusFiberList (keys : List Int) (radius : Nat) (vs : List JointPoint) (q : Int) : List FieldInterval :=
  unitFiberLookup (unitFiberRunRadius keys radius vs) q

theorem radius_fiber_contains_actual (keys : List Int) (radius : Nat) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {q y : Int} (actual : pointScore vs q y) :
    ∃ p∈radiusFiberList keys radius vs q,p.1+(radius:Int)≤y ∧ y≤p.2-1-(radius:Int) := by
  let ps := radiusFiberList keys radius vs q
  have valid := (unit_fiber_radius_thick_valid keys radius vs q).2
  have all : ∀ x,y-(radius:Int)≤x→x≤y+(radius:Int)→unitIntervalUnion ps x := by
    intro x lo hi
    exact (unit_fiber_radius_exact keys radius vs cover q x).mpr ⟨y,actual,by omega⟩
  obtain ⟨p,mem,lo,hi⟩ := unit_interval_connected_contains valid (y-(radius:Int)) (y+(radius:Int))
    (by omega) all
  exact ⟨p,mem,by omega,by omega⟩

theorem radius_fiber_endpoints_actual (keys : List Int) (radius : Nat) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {q : Int} {p : FieldInterval}
    (mem : p∈radiusFiberList keys radius vs q) :
    pointScore vs q (p.1+(radius:Int)) ∧ pointScore vs q (p.2-1-(radius:Int)) := by
  let ps := radiusFiberList keys radius vs q
  have valid := unit_fiber_radius_thick_valid keys radius vs q
  have width := valid.1 p mem
  have lowerMem : unitIntervalUnion ps p.1 := ⟨p,mem,le_rfl,by omega⟩
  have upperMem : unitIntervalUnion ps (p.2-1) := ⟨p,mem,by omega,by omega⟩
  obtain ⟨y,actual,close⟩ := (unit_fiber_radius_exact keys radius vs cover q p.1).mp lowerMem
  obtain ⟨z,actual',close'⟩ := (unit_fiber_radius_exact keys radius vs cover q (p.2-1)).mp upperMem
  obtain ⟨a,ma,alo,ahi⟩ := radius_fiber_contains_actual keys radius vs cover actual
  obtain ⟨b,mb,blo,bhi⟩ := radius_fiber_contains_actual keys radius vs cover actual'
  have containsA : unitIntervalContains a p.1 := by unfold unitIntervalContains; omega
  have containsB : unitIntervalContains b (p.2-1) := by unfold unitIntervalContains; omega
  have ea : a=p := unit_interval_unique valid.2 ma mem containsA ⟨le_rfl,by omega⟩
  have eb : b=p := unit_interval_unique valid.2 mb mem containsB ⟨by omega,by omega⟩
  rw [ea] at alo
  rw [eb] at bhi
  have ey : y=p.1+(radius:Int) := by omega
  have ez : z=p.2-1-(radius:Int) := by omega
  exact ⟨ey ▸ actual,ez ▸ actual'⟩

theorem radius_fiber_eroded_ordered (keys : List Int) (radius : Nat) (vs : List JointPoint)
    {q : Int} {p : FieldInterval} (mem : p∈radiusFiberList keys radius vs q) :
    p.1+(radius:Int)≤p.2-1-(radius:Int) := by
  have wide := (unit_fiber_radius_thick_valid keys radius vs q).1 p mem
  omega

#print axioms unit_fiber_radius_thick_valid
#print axioms unit_interval_connected_contains
#print axioms radius_fiber_contains_actual
#print axioms radius_fiber_endpoints_actual
#print axioms radius_fiber_eroded_ordered

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

