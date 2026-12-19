import ResidualNAEQuadraticCliqueSymmetricPairUniformEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

set_option maxHeartbeats 900000

abbrev Coord := Int × Int
abbrev Offer := Coord × Int
abbrev Menu := List Offer
abbrev Profile := List (Coord × Option Int)

def add (u v : Coord) : Coord := (u.1+v.1,u.2+v.2)
def sub (u v : Coord) : Coord := (u.1-v.1,u.2-v.2)

def axis (n : Nat) : List Int := (List.range (2*n+1)).map fun (j : Nat) => (j : Int)-(n : Int)
def grid (n : Nat) : List Coord := (axis n).flatMap fun x => (axis n).map (x,·)

def InBox (n : Nat) (u : Coord) : Prop :=
  -(n : Int) ≤ u.1 ∧ u.1 ≤ n ∧ -(n : Int) ≤ u.2 ∧ u.2 ≤ n

private theorem mem_axis {n : Nat} {x : Int} :
    x ∈ axis n ↔ -(n : Int) ≤ x ∧ x ≤ n := by
  unfold axis
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have h := List.mem_range.mp hj
    omega
  · rintro ⟨lo,hi⟩
    exact List.mem_map.mpr ⟨(x+n).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem mem_grid {n : Nat} {u : Coord} : u ∈ grid n ↔ InBox n u := by
  obtain ⟨x,y⟩ := u
  simp [grid,InBox,List.mem_flatMap,List.mem_map,mem_axis,and_assoc]

theorem grid_size (n : Nat) : (grid n).length = (2*n+1)^2 := by
  have axisSize : (axis n).length = 2*n+1 := by simp [axis]
  simp only [grid,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,axisSize,pow_two,nsmul_eq_mul]
  rw [Nat.cast_id]

inductive Select : List Menu → Coord → Int → Prop
  | nil : Select [] (0,0) 0
  | cons {m : Menu} {ms : List Menu} {o : Offer} {u : Coord} {v : Int} :
      o ∈ m → Select ms u v → Select (m::ms) (add o.1 u) (o.2+v)

theorem box_add {n m : Nat} {u v : Coord} (hu : InBox n u) (hv : InBox m v) :
    InBox (n+m) (add u v) := by
  unfold InBox at *
  simp only [add,Int.natCast_add]
  omega

theorem select_bound {ms : List Menu} {u : Coord} {v : Int}
    (h : Select ms u v) (size : ∀ m ∈ ms, ∀ o ∈ m, InBox 2 o.1) :
    InBox (2*ms.length) u := by
  induction h with
  | nil => simp [InBox]
  | @cons m ms o u v ho tail ih =>
    have h₁ := size m List.mem_cons_self o ho
    have h₂ := ih fun x hx => size x (List.mem_cons_of_mem _ hx)
    simpa [List.length_cons,Nat.mul_succ,Nat.add_comm] using box_add h₁ h₂

def lookup (tab : Profile) (u : Coord) : Option Int :=
  (tab.find? (fun e => e.1 == u)).elim none Prod.snd

def prices (tab : Profile) (m : Menu) (u : Coord) : List Int :=
  m.filterMap fun o => (lookup tab (sub u o.1)).map (fun v => o.2+v)

def step (ks : List Coord) (tab : Profile) (m : Menu) : Profile :=
  ks.map fun u => (u,(prices tab m u).min?)

def base : Profile := [((0,0),some 0)]

def table (ks : List Coord) (ms : List Menu) : Profile :=
  ms.reverse.foldl (step ks) base

theorem table_cons (ks : List Coord) (m : Menu) (ms : List Menu) :
    table ks (m::ms) = step ks (table ks ms) m := by
  simp [table,List.reverse_cons,List.foldl_append]

theorem lookup_some {tab : Profile} {u : Coord} {v : Int}
    (h : lookup tab u = some v) : (u,some v) ∈ tab := by
  unfold lookup at h
  cases seen : tab.find? (fun e => e.1 == u) with
  | none => simp [seen] at h
  | some e =>
    have hit : (e.1 == u) = true := List.find?_some (p := fun e : Coord × Option Int => e.1 == u) seen
    have eq : e.1 = u := beq_iff_eq.mp hit
    have value : e.2 = some v := by simpa only [seen,Option.elim_some] using h
    have same : e = (u,some v) := Prod.ext eq value
    exact same ▸ List.mem_of_find?_eq_some seen

private theorem lookup_map (ks : List Coord) (f : Coord → Option Int) (u : Coord) :
    lookup (ks.map fun k => (k,f k)) u = if u ∈ ks then f u else none := by
  induction ks with
  | nil => simp [lookup]
  | cons k ks ih =>
    by_cases h : k = u
    · subst k
      simp [lookup]
    · have miss : ¬ ((k == u) = true) := fun yes => h (beq_iff_eq.mp yes)
      have skip := List.find?_cons_of_neg (a := (k,f k)) (l := ks.map fun k => (k,f k))
        (p := fun e : Coord × Option Int => e.1 == u) miss
      simpa only [lookup,List.map_cons,skip,List.mem_cons,Ne.symm h,false_or] using ih

private theorem lookup_base (u : Coord) :
    lookup base u = if u = (0,0) then some 0 else none := by
  by_cases h : u = (0,0)
  · subst u; rfl
  · simp [lookup,base,h,Ne.symm h]

private theorem sub_add_left (x y : Coord) : sub (add x y) x = y := by
  exact Prod.ext (by simp [add,sub]) (by simp [add,sub])

private theorem add_sub_left (x y : Coord) : add x (sub y x) = y := by
  apply Prod.ext <;> simp only [add,sub] <;> omega

theorem table_attained {ks : List Coord} {ms : List Menu} {u : Coord} {v : Int}
    (h : lookup (table ks ms) u = some v) : Select ms u v := by
  induction ms generalizing u v with
  | nil =>
    change lookup base u = some v at h
    rw [lookup_base] at h
    split at h
    next eq => subst u; obtain rfl := Option.some.inj h; exact .nil
    next => cases h
  | cons m ms ih =>
    rw [table_cons] at h
    have seen := lookup_some h
    obtain ⟨k,_,eq⟩ := List.mem_map.mp seen
    have keys := congrArg Prod.fst eq
    change k = u at keys
    subst k
    have val : (prices (table ks ms) m u).min? = some v := congrArg Prod.snd eq
    obtain ⟨o,ho,price⟩ := List.mem_filterMap.mp (List.min?_mem val)
    cases available : lookup (table ks ms) (sub u o.1) with
    | none => simp [available] at price
    | some tail =>
      have eq : o.2+tail = v := by simpa only [available,Option.map_some,Option.some.injEq] using price
      exact (add_sub_left o.1 u) ▸ eq ▸ Select.cons ho (ih available)

theorem table_dominates {n : Nat} {ms : List Menu} {u : Coord} {v : Int}
    (h : Select ms u v) (size : ∀ m ∈ ms, ∀ o ∈ m, InBox 2 o.1)
    (room : 2*ms.length ≤ n) :
    ∃ low, lookup (table (grid n) ms) u = some low ∧ low ≤ v := by
  have fits : u ∈ grid n := by
    obtain ⟨a,b,c,d⟩ := select_bound h size
    exact mem_grid.mpr ⟨by omega,by omega,by omega,by omega⟩
  induction h with
  | nil => exact ⟨0,rfl,le_rfl⟩
  | @cons m ms o u v ho tail ih =>
    have shorter : 2*ms.length ≤ n := by simp only [List.length_cons] at room; omega
    obtain ⟨w,hw,le⟩ := ih (fun x hx => size x (List.mem_cons_of_mem _ hx)) shorter
      (mem_grid.mpr (by
        obtain ⟨a,b,c,d⟩ := select_bound tail (fun x hx => size x (List.mem_cons_of_mem _ hx))
        exact ⟨by omega,by omega,by omega,by omega⟩))
    have seen : o.2+w ∈ prices (table (grid n) ms) m (add o.1 u) :=
      List.mem_filterMap.mpr ⟨o,ho,by simp [sub_add_left,hw]⟩
    cases hmin : (prices (table (grid n) ms) m (add o.1 u)).min? with
    | none => exact (List.not_mem_nil (List.min?_eq_none_iff.mp hmin ▸ seen)).elim
    | some low =>
      exact ⟨low,by simp [table_cons,step,lookup_map,fits,hmin],by
        have lower := (List.min?_eq_some_iff.mp hmin).2 _ seen
        omega⟩

theorem table_rows (ks : List Coord) (ms : List Menu) :
    (table ks ms).length ≤ max 1 ks.length := by
  cases ms with
  | nil => exact Nat.le_max_left ..
  | cons m ms => rw [table_cons]; simp [step]

theorem table_row_lookup {ks : List Coord} {ms : List Menu} {u : Coord} {v : Int}
    (h : (u,some v) ∈ table ks ms) : lookup (table ks ms) u = some v := by
  cases ms with
  | nil =>
    change (u,some v) ∈ base at h
    have eq : (u,some v) = ((0,0),some 0) := List.mem_singleton.mp h
    have key : u = (0,0) := congrArg Prod.fst eq
    have value := Option.some.inj (congrArg Prod.snd eq)
    subst u
    subst v
    rfl
  | cons m ms =>
    rw [table_cons] at h ⊢
    obtain ⟨k,seen,eq⟩ := List.mem_map.mp h
    have key : k = u := congrArg Prod.fst eq
    subst k
    rw [step,lookup_map,ite_eq_left seen]
    exact congrArg Prod.snd eq

#print axioms grid_size
#print axioms select_bound
#print axioms table_attained
#print axioms table_dominates
#print axioms table_rows

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
