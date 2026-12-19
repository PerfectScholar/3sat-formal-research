import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeResidueDyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def scalarChoices (w : Int) : List Int := [0,w,-w]

theorem field_values_cons_choices (w : Int) (ws : List Int) (z : Int) :
    z∈fieldValues (w::ws)↔∃ s∈scalarChoices w,∃ x∈fieldValues ws,z=s+x := by
  rw [fieldValues,extend_values_mem]
  constructor
  · rintro ⟨x,h,e⟩
    rcases e with e | e | e
    · exact ⟨0,by simp [scalarChoices],x,h,by omega⟩
    · exact ⟨w,by simp [scalarChoices],x,h,by omega⟩
    · exact ⟨-w,by simp [scalarChoices],x,h,by omega⟩
  · rintro ⟨s,mem,x,h,eq⟩
    have cases : s=0 ∨ s=w ∨ s= -w := by simpa [scalarChoices] using mem
    rcases cases with rfl | rfl | rfl
    · exact ⟨x,h,Or.inl (by omega)⟩
    · exact ⟨x,h,Or.inr (Or.inl (by omega))⟩
    · exact ⟨x,h,Or.inr (Or.inr (by omega))⟩

theorem field_values_perm_mem {xs ys : List Int} (perm : xs.Perm ys) :
    ∀ z,z∈fieldValues xs↔z∈fieldValues ys := by
  induction perm with
  | nil => intro z; rfl
  | cons a perm ih =>
    intro z
    rw [field_values_cons_choices,field_values_cons_choices]
    simp only [ih]
  | swap a b ws =>
    intro z
    have move (a b : Int) (z : Int) :
        z∈fieldValues (a::b::ws)→z∈fieldValues (b::a::ws) := by
      intro h
      obtain ⟨s,hs,x,hx,e⟩ := (field_values_cons_choices a (b::ws) z).mp h
      obtain ⟨t,ht,y,hy,eq⟩ := (field_values_cons_choices b ws x).mp hx
      apply (field_values_cons_choices b (a::ws) z).mpr
      refine ⟨t,ht,s+y,(field_values_cons_choices a ws _).mpr ⟨s,hs,y,hy,rfl⟩,by omega⟩
    exact ⟨move _ _ _,move _ _ _⟩
  | trans p q ihP ihQ =>
    intro z
    exact (ihP z).trans (ihQ z)

theorem field_limit_perm {xs ys : List Int} (perm : xs.Perm ys) : fieldLimit xs=fieldLimit ys :=
  (perm.map Int.natAbs).sum_eq

def smallerRadius (ws : List Int) (k : Nat) : Nat :=
  fieldLimit (ws.filter fun w=>decide (w.natAbs<k))

def DenseTernaryWeights (ws : List Int) : Prop :=
  ∀ w∈ws,w.natAbs≤2*smallerRadius ws w.natAbs+1

def denseTernaryCheck (ws : List Int) : Bool :=
  ws.all fun w=>decide (w.natAbs≤2*smallerRadius ws w.natAbs+1)

theorem dense_ternary_check_iff (ws : List Int) : denseTernaryCheck ws=true↔DenseTernaryWeights ws := by
  simp [denseTernaryCheck,DenseTernaryWeights,List.all_eq_true]

theorem smaller_radius_le (ws : List Int) (k : Nat) : smallerRadius ws k≤fieldLimit ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases small : w.natAbs<k
    · simpa [smallerRadius,small,fieldLimit] using Nat.add_le_add_left ih w.natAbs
    · have eq : smallerRadius (w::ws) k=smallerRadius ws k := by simp [smallerRadius,small]
      rw [eq]
      exact ih.trans (by simp [fieldLimit])

theorem smaller_radius_perm {xs ys : List Int} (perm : xs.Perm ys) (k : Nat) :
    smallerRadius xs k=smallerRadius ys k :=
  field_limit_perm (perm.filter _)

theorem dense_ternary_perm {xs ys : List Int} (perm : xs.Perm ys)
    (fit : DenseTernaryWeights xs) : DenseTernaryWeights ys := by
  intro w hw
  rw [← smaller_radius_perm perm]
  exact fit w (perm.mem_iff.mpr hw)

theorem dense_ternary_extend (w : Int) (ws : List Int)
    (tail : ∀ x,x.natAbs≤fieldLimit ws→x∈fieldValues ws)
    (small : w.natAbs≤2*fieldLimit ws+1) :
    ∀ x,x.natAbs≤fieldLimit (w::ws)→x∈fieldValues (w::ws) := by
  intro x hx
  change x.natAbs≤w.natAbs+fieldLimit ws at hx
  apply (extend_values_mem w _ x).mpr
  by_cases mid : x.natAbs≤fieldLimit ws
  · exact ⟨x,tail x mid,Or.inl rfl⟩
  · let u := (w.natAbs:Int)
    by_cases pos : 0≤x
    · have bound : (x-u).natAbs≤fieldLimit ws := by unfold u; omega
      refine ⟨x-u,tail _ bound,?_⟩
      by_cases wp : 0≤w
      · have h : u=w := Int.ofNat_natAbs_of_nonneg wp
        exact Or.inr (Or.inl (by omega))
      · have h : u= -w := by unfold u; omega
        exact Or.inr (Or.inr (by omega))
    · have bound : (x+u).natAbs≤fieldLimit ws := by unfold u; omega
      refine ⟨x+u,tail _ bound,?_⟩
      by_cases wp : 0≤w
      · have h : u=w := Int.ofNat_natAbs_of_nonneg wp
        exact Or.inr (Or.inr (by omega))
      · have h : u= -w := by unfold u; omega
        exact Or.inr (Or.inl (by omega))

theorem dense_ternary_sorted (ws : List Int) (ordered : ws.Pairwise (fun a b=>b.natAbs≤a.natAbs))
    (fit : DenseTernaryWeights ws) : ∀ x,x.natAbs≤fieldLimit ws→x∈fieldValues ws := by
  induction ws with
  | nil => intro x hx; simp [fieldLimit] at hx; simp [fieldValues,hx]
  | cons w ws ih =>
    obtain ⟨dominates,rest⟩ := List.pairwise_cons.mp ordered
    have tail : DenseTernaryWeights ws := by
      intro e he
      have le := dominates e he
      have same : smallerRadius (w::ws) e.natAbs=smallerRadius ws e.natAbs := by
        simp [smallerRadius,show ¬w.natAbs<e.natAbs by omega]
      rw [← same]
      exact fit e (List.mem_cons_of_mem _ he)
    have sample := fit w List.mem_cons_self
    have eq : smallerRadius (w::ws) w.natAbs=smallerRadius ws w.natAbs := by simp [smallerRadius]
    rw [eq] at sample
    have le := smaller_radius_le ws w.natAbs
    exact dense_ternary_extend w ws (ih rest tail) (by omega)

theorem dense_ternary_sufficient {ws : List Int} (fit : DenseTernaryWeights ws) :
    ∀ x,x.natAbs≤fieldLimit ws→x∈fieldValues ws := by
  let order := fun a b : Int=>decide (b.natAbs≤a.natAbs)
  let ys := ws.mergeSort order
  have perm : ys.Perm ws := List.mergeSort_perm ws order
  have sorted : ys.Pairwise (fun a b=>b.natAbs≤a.natAbs) := by
    have h := List.pairwise_mergeSort' (fun a b : Int=>b.natAbs≤a.natAbs) ws
    simpa [ys,order] using h
  intro x hx
  have same := field_limit_perm perm
  rw [← same] at hx
  exact (field_values_perm_mem perm x).mp (dense_ternary_sorted ys sorted (dense_ternary_perm perm.symm fit) x hx)

theorem scalar_deficit_bounds {w s : Int} (mem : s∈scalarChoices w) :
    let d := (w.natAbs:Int)-s
    0≤d ∧ d≤2*(w.natAbs:Int) ∧ (d=0 ∨ (w.natAbs:Int)≤d) := by
  have choices : s=0 ∨ s=w ∨ s= -w := by simpa [scalarChoices] using mem
  rcases choices with rfl | rfl | rfl <;> dsimp <;> omega

theorem ternary_deficit_gap (ws : List Int) (k : Nat) {x : Int} (mem : x∈fieldValues ws) :
    let t := (fieldLimit ws:Int)-x
    t≤2*(smallerRadius ws k:Int) ∨ (k:Int)≤t := by
  induction ws generalizing x with
  | nil =>
    have eq : x=0 := by simpa [fieldValues] using mem
    simp [eq,fieldLimit,smallerRadius]
  | cons w ws ih =>
    obtain ⟨s,hs,y,hy,rfl⟩ := (field_values_cons_choices w ws x).mp mem
    let t₀ := (fieldLimit ws:Int)-y
    let e := (w.natAbs:Int)-s
    have previous : t₀≤2*(smallerRadius ws k:Int) ∨ (k:Int)≤t₀ := ih hy
    have nonnegative : 0≤t₀ := by
      have b := values_bound _ hy
      unfold t₀
      omega
    obtain ⟨lo,hi,gap⟩ := scalar_deficit_bounds hs
    change 0≤e at lo
    change e≤2*(w.natAbs:Int) at hi
    change e=0 ∨ (w.natAbs:Int)≤e at gap
    have total : (fieldLimit (w::ws):Int)-(s+y)=t₀+e := by
      unfold t₀ e
      change ((w.natAbs+fieldLimit ws:Nat):Int)-(s+y)=_
      push_cast
      ring
    dsimp only
    rw [total]
    by_cases small : w.natAbs<k
    · have add : smallerRadius (w::ws) k=w.natAbs+smallerRadius ws k := by
        simp [smallerRadius,small,fieldLimit]
      rw [add,Nat.cast_add]
      rcases previous with low | high
      · left; omega
      · right; omega
    · have same : smallerRadius (w::ws) k=smallerRadius ws k := by simp [smallerRadius,small]
      rw [same]
      rcases gap with zero | big
      · simpa [zero] using previous
      · right; omega

theorem dense_ternary_necessary {ws : List Int}
    (full : ∀ x,x.natAbs≤fieldLimit ws→x∈fieldValues ws) : DenseTernaryWeights ws := by
  intro w mem
  by_contra bad
  let delta := 2*smallerRadius ws w.natAbs+1
  have fail : delta<w.natAbs := by unfold delta; omega
  have le : w.natAbs≤fieldLimit ws := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem mem)
  let x := (fieldLimit ws:Int)-(delta:Int)
  have bound : x.natAbs≤fieldLimit ws := by unfold x; omega
  have gap := ternary_deficit_gap ws w.natAbs (full x bound)
  change (fieldLimit ws:Int)-x≤2*(smallerRadius ws w.natAbs:Int) ∨
    (w.natAbs:Int)≤(fieldLimit ws:Int)-x at gap
  unfold x at gap
  unfold delta at fail gap
  omega

theorem dense_ternary_check_exact (ws : List Int) : denseTernaryCheck ws=true↔
    ∀ x,x∈fieldValues ws↔x.natAbs≤fieldLimit ws := by
  rw [dense_ternary_check_iff]
  exact ⟨fun fit x=>⟨values_bound ws,dense_ternary_sufficient fit x⟩,
    fun fit=>dense_ternary_necessary (fun x hx=>(fit x).mpr hx)⟩

theorem dense_ternary_controls :
    denseTernaryCheck [4,1,2,8,16]=true ∧ denseTernaryCheck [3,1]=true ∧
    denseTernaryCheck [4,1]=false ∧ denseTernaryCheck [2,3,4]=false := by decide

#print axioms field_values_perm_mem
#print axioms dense_ternary_sufficient
#print axioms dense_ternary_necessary
#print axioms dense_ternary_check_exact
#print axioms dense_ternary_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

