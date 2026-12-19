import ResidualNAEQuadraticTwoSumMatchEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open TernaryProfile (Spin)

set_option maxHeartbeats 1050000

abbrev Site := Bool × Int × Int
abbrev State := Coord × Spin
abbrev Profile := List (State × Option Int)

def delta (p : Site) (s : Spin) : Coord :=
  if p.1 then (TernaryProfile.signed s,0) else (0,TernaryProfile.signed s)

def localCost (p : Site) (s t : Spin) : Int :=
  p.2.1*(TernaryProfile.signed s)^2+p.2.2*TernaryProfile.signed s*TernaryProfile.signed t

def indexing (n : Nat) : List State := (grid n).flatMap fun u => alphabet.map (u,·)

theorem alphabet_mem (s : Spin) : s ∈ alphabet := by fin_cases s <;> decide

theorem indexing_mem {n : Nat} {k : State} : k ∈ indexing n ↔ InBox n k.1 := by
  rcases k with ⟨u,s⟩
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t,_,eq⟩ := List.mem_map.mp h
    have eq' : v = u := congrArg Prod.fst eq
    exact mem_grid.mp (eq' ▸ hv)
  · intro h
    exact List.mem_flatMap.mpr ⟨u,mem_grid.mpr h,List.mem_map.mpr ⟨s,alphabet_mem s,rfl⟩⟩

theorem indexing_size (n : Nat) : (indexing n).length = 3*(2*n+1)^2 := by
  simp only [indexing,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,alphabet,
    List.length_cons,List.length_nil,nsmul_eq_mul,Nat.cast_id,grid_size]
  omega

theorem delta_bound (p : Site) (s : Spin) : InBox 1 (delta p s) := by
  rcases p with ⟨a,w,e⟩
  cases a <;> fin_cases s <;> norm_num [InBox,delta,TernaryProfile.signed]

inductive Run (terminal : Spin) : List Site → State → Int → Prop
  | nil : Run terminal [] ((0,0),terminal) 0
  | cons {p : Site} {ps : List Site} {u : State} {v : Int} (spin : Spin) :
      Run terminal ps u v →
        Run terminal (p::ps) (add (delta p spin) u.1,spin) (localCost p spin u.2+v)

theorem run_bound {terminal : Spin} {ps : List Site} {u : State} {v : Int}
    (h : Run terminal ps u v) : InBox ps.length u.1 := by
  induction h with
  | nil => simp [InBox]
  | @cons p ps u v s h ih =>
    simpa only [List.length_cons,Nat.add_comm] using box_add (delta_bound p s) ih

def lookup (tab : Profile) (u : State) : Option Int :=
  (tab.find? (fun e => e.1 == u)).elim none Prod.snd

def prices (tab : Profile) (p : Site) (u : State) : List Int :=
  alphabet.filterMap fun prev =>
    (lookup tab (sub u.1 (delta p u.2),prev)).map (fun v => localCost p u.2 prev+v)

def step (ks : List State) (tab : Profile) (p : Site) : Profile :=
  ks.map fun u => (u,(prices tab p u).min?)

def base (tail : Spin) : Profile := [(((0,0),tail),some 0)]

def table (ks : List State) (ps : List Site) (tail : Spin) : Profile :=
  ps.reverse.foldl (step ks) (base tail)

theorem table_cons (ks : List State) (p : Site) (ps : List Site) (tail : Spin) :
    table ks (p::ps) tail = step ks (table ks ps tail) p := by
  simp [table,List.reverse_cons,List.foldl_append]

theorem lookup_some {tab : Profile} {u : State} {v : Int}
    (h : lookup tab u = some v) : (u,some v) ∈ tab := by
  unfold lookup at h
  cases found : tab.find? (fun e => e.1 == u) with
  | none => simp [found] at h
  | some e =>
    have hit : (e.1 == u) = true := List.find?_some (p := fun e : State × Option Int => e.1 == u) found
    have same : e = (u,some v) :=
      Prod.ext (beq_iff_eq.mp hit) (by simpa only [found,Option.elim_some] using h)
    exact same ▸ List.mem_of_find?_eq_some found

private theorem lookup_map (ks : List State) (f : State → Option Int) (u : State) :
    lookup (ks.map fun k => (k,f k)) u = if u ∈ ks then f u else none := by
  induction ks with
  | nil => simp [lookup]
  | cons k ks ih =>
    by_cases h : k = u
    · subst k; simp [lookup]
    · have miss : ¬ ((k == u) = true) := fun yes => h (beq_iff_eq.mp yes)
      have skip := List.find?_cons_of_neg (a := (k,f k)) (l := ks.map fun k => (k,f k))
        (p := fun e : State × Option Int => e.1 == u) miss
      simpa only [lookup,List.map_cons,skip,List.mem_cons,Ne.symm h,false_or] using ih

private theorem lookup_base (tail : Spin) (u : State) :
    lookup (base tail) u = if u = ((0,0),tail) then some 0 else none := by
  by_cases h : u = ((0,0),tail)
  · subst u
    simp [base,lookup]
  · simp [base,lookup,h,Ne.symm h]

private theorem sub_add_left (x y : Coord) : sub (add x y) x = y :=
  Prod.ext (by simp [add,sub]) (by simp [add,sub])

private theorem add_sub_left (x y : Coord) : add x (sub y x) = y := by
  apply Prod.ext <;> simp only [add,sub] <;> omega

theorem table_attained {ks : List State} {ps : List Site} {tail : Spin} {u : State} {v : Int}
    (h : lookup (table ks ps tail) u = some v) : Run tail ps u v := by
  induction ps generalizing u v with
  | nil =>
    change lookup (base tail) u = some v at h
    rw [lookup_base] at h
    split at h
    next e => subst u; obtain rfl := Option.some.inj h; exact .nil
    next => cases h
  | cons p ps ih =>
    rw [table_cons] at h
    obtain ⟨k,_,eq⟩ := List.mem_map.mp (lookup_some h)
    have same : k = u := congrArg Prod.fst eq
    subst k
    have val : (prices (table ks ps tail) p u).min? = some v := congrArg Prod.snd eq
    obtain ⟨s,_,localHit⟩ := List.mem_filterMap.mp (List.min?_mem val)
    cases available : lookup (table ks ps tail) (sub u.1 (delta p u.2),s) with
    | none => simp [available] at localHit
    | some w =>
      have eqVal : localCost p u.2 s+w = v := by simpa only [available,Option.map_some,Option.some.injEq] using localHit
      have key : (add (delta p u.2) (sub u.1 (delta p u.2)),u.2) = u :=
        Prod.ext (add_sub_left _ _) rfl
      exact key ▸ eqVal ▸ Run.cons u.2 (ih available)

theorem table_dominates {n : Nat} {ps : List Site} {tail : Spin} {u : State} {v : Int}
    (h : Run tail ps u v) (room : ps.length ≤ n) :
    ∃ low, lookup (table (indexing n) ps tail) u = some low ∧ low ≤ v := by
  have fits : u ∈ indexing n := by
    obtain ⟨a,b,c,d⟩ := run_bound h
    exact indexing_mem.mpr ⟨by omega,by omega,by omega,by omega⟩
  induction h with
  | nil =>
    exact ⟨0,by change lookup (base tail) ((0,0),tail) = some 0; simp [lookup_base],le_rfl⟩
  | @cons p ps u v s h ih =>
    have shorter : ps.length ≤ n := by simp only [List.length_cons] at room; omega
    obtain ⟨w,hw,le⟩ := ih shorter (indexing_mem.mpr (by
      obtain ⟨a,b,c,d⟩ := run_bound h
      exact ⟨by omega,by omega,by omega,by omega⟩))
    have seen : localCost p s u.2+w ∈ prices (table (indexing n) ps tail) p (add (delta p s) u.1,s) :=
      List.mem_filterMap.mpr ⟨u.2,alphabet_mem _,by
        change (lookup (table (indexing n) ps tail) (sub (add (delta p s) u.1) (delta p s),u.2)).map
          (fun v => localCost p s u.2+v) = _
        rw [sub_add_left,Prod.eta,hw,Option.map_some]⟩
    cases lowEq : (prices (table (indexing n) ps tail) p (add (delta p s) u.1,s)).min? with
    | none => exact (List.not_mem_nil (List.min?_eq_none_iff.mp lowEq ▸ seen)).elim
    | some low =>
      exact ⟨low,by simp [table_cons,step,lookup_map,fits,lowEq],by
        have lower := (List.min?_eq_some_iff.mp lowEq).2 _ seen
        omega⟩

theorem row_lookup {ks : List State} {ps : List Site} {tail : Spin} {u : State} {v : Int}
    (h : (u,some v) ∈ table ks ps tail) : lookup (table ks ps tail) u = some v := by
  cases ps with
  | nil =>
    change (u,some v) ∈ base tail at h
    have eq : (u,some v) = (((0,0),tail),some 0) := List.mem_singleton.mp h
    have key : u = ((0,0),tail) := congrArg Prod.fst eq
    have value := Option.some.inj (congrArg Prod.snd eq)
    subst u
    subst v
    change lookup (base tail) ((0,0),tail) = some 0
    simp [lookup_base]
  | cons p ps =>
    rw [table_cons] at h ⊢
    obtain ⟨k,seen,eq⟩ := List.mem_map.mp h
    have key : k = u := congrArg Prod.fst eq
    subst k
    rw [step,lookup_map,ite_eq_left seen]
    exact congrArg Prod.snd eq

theorem table_rows (ks : List State) (ps : List Site) (tail : Spin) :
    (table ks ps tail).length ≤ max 1 ks.length := by
  cases ps with
  | nil => exact Nat.le_max_left ..
  | cons m ms => rw [table_cons]; simp [step]

#print axioms indexing_size
#print axioms table_attained
#print axioms table_dominates
#print axioms table_rows

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
