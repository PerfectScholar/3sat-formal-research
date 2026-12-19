import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutStructure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1950000

abbrev Stations := List (Nat × Nat)

def pathNetwork (xs : Stations) : Network :=
  (xs.zipIdx.map (fun p => (p.2,p.1.1)),
   (xs.zipIdx.filter fun p => decide (p.2+1 < xs.length)).map fun p => ((p.2,p.2+1),p.1.2))

def PositivePath (xs : Stations) : Prop := ∀ w ∈ (pathNetwork xs).2, 0 < w.2

private theorem path_wire_view {xs : Stations} {w : Key × Nat} (used : w ∈ (pathNetwork xs).2) :
    ∃ i : Nat, i+1 < xs.length ∧ w.1 = (i,i+1) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  exact ⟨p.2,of_decide_eq_true (List.mem_filter.mp hp).2,rfl⟩

private theorem adjacent_on_path {xs : Stations} {i : Nat} (room : i+1 < xs.length) :
    ∃ c, ((i,i+1),c) ∈ (pathNetwork xs).2 := by
  have bound : i < xs.length := by omega
  have used : (xs[i],i) ∈ xs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound)
  exact ⟨xs[i].2,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨used,decide_eq_true room⟩,rfl⟩⟩

theorem path_names {xs : Stations} {v : Nat} : v ∈ names (pathNetwork xs) ↔ v < xs.length := by
  constructor
  · intro seen
    rcases List.mem_append.mp seen with fromLoad | fromWire
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp fromLoad
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hp
    · obtain ⟨w,hw,seen⟩ := List.mem_flatMap.mp fromWire
      obtain ⟨i,room,pair⟩ := path_wire_view hw
      rw [pair] at seen
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at seen
      rcases seen with h | h <;> omega
  · intro room
    have used : (xs[v],v) ∈ xs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem room)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(v,xs[v].1),List.mem_map.mpr ⟨_,used,rfl⟩,rfl⟩)

theorem positive_path_connected {xs : Stations} (pos : PositivePath xs) : Connected (pathNetwork xs) := by
  intro side nonempty outside
  obtain ⟨a,ha,on⟩ := nonempty
  obtain ⟨b,hb,off⟩ := outside
  have ha := path_names.mp ha
  have hb := path_names.mp hb
  by_contra absent
  have equal (i : Nat) (room : i+1 < xs.length) : side i = side (i+1) := by
    by_contra neq
    obtain ⟨c,hc⟩ := adjacent_on_path room
    have good := pos _ hc
    have pay : c ∈ ((pathNetwork xs).2.map fun w => if side w.1.1 != side w.1.2 then w.2 else 0) :=
      List.mem_map.mpr ⟨_,hc,by simp [neq]⟩
    have nonzero := List.single_le_sum (fun z _ => Nat.zero_le z) c pay
    exact absent (lt_of_lt_of_le good nonzero)
  have whole (i : Nat) (room : i < xs.length) : side i = side 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (equal i room).symm.trans (ih (by omega))
  have same := (whole a ha).trans (whole b hb).symm
  rw [on] at same
  simp [← same] at off

private theorem unsplittable_interval {xs : Stations} {side : Nat → Bool}
    (atomic : ¬ Splittable (pathNetwork xs) side) {x y z : Nat} (xy : x ≤ y) (yz : y ≤ z)
    (hz : z < xs.length) (sx : side x = true) (sz : side z = true) : side y = true := by
  by_contra h
  have hy : side y = false := Bool.eq_false_iff.mpr h
  let a (v : Nat) := side v && decide (v < y)
  let b (v : Nat) := side v && decide (y ≤ v)
  have left : x < y := Nat.lt_of_le_of_ne xy (fun same => by rw [same,hy] at sx; contradiction)
  have right : y < z := Nat.lt_of_le_of_ne yz (fun same => by rw [← same,hy] at sz; contradiction)
  apply atomic
  refine ⟨a,b,?_,?_,?_,⟨x,path_names.mpr (by omega),by simp [a,sx,left]⟩,
    ⟨z,path_names.mpr hz,by simp [b,sz,right.le]⟩⟩
  · intro v
    by_cases close : v < y
    · simp [a,b,close]
    · have le : y ≤ v := Nat.le_of_not_gt close
      simp [a,b,close,le]
  · intro v
    by_cases close : v < y
    · have notLe : ¬ y ≤ v := Nat.not_le_of_gt close
      simp [a,b,notLe]
    · simp [a,b,close]
  · intro w hw _
    obtain ⟨i,_,key⟩ := path_wire_view hw
    rw [key]
    constructor
    · apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨a₀,b₁⟩ := Bool.and_eq_true_iff.mp yes
      have il := of_decide_eq_true (Bool.and_eq_true_iff.mp a₀).2
      obtain ⟨active,below⟩ := Bool.and_eq_true_iff.mp b₁
      have ir := of_decide_eq_true below
      have boundary : i+1 = y := by omega
      change side (i+1) = true at active
      rw [boundary,hy] at active
      contradiction
    · apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨b₀,a₁⟩ := Bool.and_eq_true_iff.mp yes
      have il := of_decide_eq_true (Bool.and_eq_true_iff.mp b₀).2
      have ir := of_decide_eq_true (Bool.and_eq_true_iff.mp a₁).2
      omega

private theorem positive_mass_has_vertex {q : Network} {side : Nat → Bool} (positive : 0 < mass q.1 side) :
    HasVertex q side := by
  by_contra absent
  have empty : mass q.1 side = 0 := by
    unfold mass
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
    have h : side d.1 = false := Bool.eq_false_iff.mpr
      (fun yes => absent ⟨d.1,List.mem_append_left _ (List.mem_map_of_mem hd),yes⟩)
    simp [h]
  omega

def initialSide (i : Nat) (v : Nat) : Bool := decide (v < i)

private theorem false_exists_prefix {xs : Stations} {side : Nat → Bool} (start : side 0 = true)
    (atomic : ¬ Splittable (pathNetwork xs) side) (outside : HasVertex (pathNetwork xs) (fun v => !side v)) :
    ∃ i < xs.length, ∀ v < xs.length, side v = initialSide i v := by
  classical
  have found : ∃ i : Nat, i < xs.length ∧ side i = false := by
    obtain ⟨v,hv,off⟩ := outside
    refine ⟨v,path_names.mp hv,?_⟩
    change (!side v) = true at off
    cases h : side v <;> simp [h] at off ⊢
  let i := Nat.find found
  obtain ⟨room,off⟩ := Nat.find_spec found
  refine ⟨i,room,?_⟩
  intro v within
  by_cases left : v < i
  · have on : side v = true := by
      by_contra neq
      exact (Nat.find_min found left) ⟨within,Bool.eq_false_iff.mpr neq⟩
    simp [initialSide,left,on]
  · have notOn : side v = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have atI := unsplittable_interval atomic (Nat.zero_le i) (Nat.le_of_not_gt left) within start yes
      rw [off] at atI
      contradiction
    simp [initialSide,left,notOn]

theorem violating_path_has_prefix {xs : Stations} (positive : PositivePath xs) :
    (pathNetwork xs) ∈ ViolatingCut ↔ ∃ i < xs.length, violates (pathNetwork xs) (initialSide i) := by
  constructor
  · intro bad
    obtain ⟨s,viol,atomic,coAtomic⟩ :=
      (violating_cut_with_two_unsplittable_sides (positive_path_connected positive)).mp bad
    obtain ⟨lo,hi⟩ := lt_min_iff.mp viol
    have useSide (side : Nat → Bool) (start : side 0 = true) (atom : ¬ Splittable (pathNetwork xs) side)
        (off : HasVertex (pathNetwork xs) (fun v => !side v)) (bad : violates (pathNetwork xs) side) :
        ∃ i < xs.length, violates (pathNetwork xs) (initialSide i) := by
      obtain ⟨i,ni,agree⟩ := false_exists_prefix start atom off
      exact ⟨i,ni,(violates_congr_names (fun v hv => agree v (path_names.mp hv))).mp bad⟩
    cases start : s 0
    · apply useSide (fun v => !s v) (by simp [start]) coAtomic
      · simpa using positive_mass_has_vertex ((Nat.zero_le _).trans_lt lo)
      · exact (violates_complement _ _).mpr viol
    · exact useSide s start atomic (positive_mass_has_vertex ((Nat.zero_le _).trans_lt hi)) viol
  · rintro ⟨i,_,h⟩
    exact (cut_counterexample_iff _ _).mpr ⟨initialSide i,lt_min_iff.mp h⟩

def checkPrefixes (xs : Stations) : Bool :=
  (List.range xs.length).all fun i => !checkCut (pathNetwork xs,List.range i)

theorem check_prefixes_exact {xs : Stations} (positive : PositivePath xs) :
    checkPrefixes xs = true ↔ CutPays (pathNetwork xs).1 (pathNetwork xs).2 := by
  have read (i : Nat) : (fun v => (List.range i).contains v) = initialSide i := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [initialSide]
  simp only [checkPrefixes,List.all_eq_true,List.mem_range,Bool.not_eq_true',checkCut,read]
  have no (i : Nat) : decide (violates (pathNetwork xs) (initialSide i)) = false ↔
      ¬ violates (pathNetwork xs) (initialSide i) := by simp
  simp only [no]
  constructor
  · intro every
    by_contra none
    obtain ⟨i,room,bad⟩ := (violating_path_has_prefix positive).mp none
    exact every i room bad
  · intro good i room bad
    exact ((violating_path_has_prefix positive).mpr ⟨i,room,bad⟩) good

#print axioms positive_path_connected
#print axioms violating_path_has_prefix
#print axioms check_prefixes_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
