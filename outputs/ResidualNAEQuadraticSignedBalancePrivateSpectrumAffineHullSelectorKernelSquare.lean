import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
set_option maxHeartbeats 2300000

def anchor : Nat := Nat.pair 0 0

def pairKey (x y : Nat) : Nat :=
  if x=y then anchor else Nat.pair 1 (Nat.pair (min x y) (max x y))

theorem pair_diagonal (x : Nat) : pairKey x x=anchor := by simp [pairKey]

theorem pair_symmetric (x y : Nat) : pairKey x y=pairKey y x := by
  simp [pairKey,eq_comm,min_comm,max_comm]

theorem pair_nondiagonal (x y : Nat) (h : x≠y) : pairKey x y≠anchor := by
  simp [pairKey,h,anchor,Nat.pair_eq_pair]

def productPaint (a : Nat→Bool) (v : Nat) : Bool :=
  let p := Nat.unpair v
  if p.1=0 then true else
    let q := Nat.unpair p.2
    a q.1 == a q.2

theorem paint_anchor (a : Nat→Bool) : productPaint a anchor=true := by
  simp [productPaint,anchor,Nat.unpair_pair]

theorem paint_pair (a : Nat→Bool) (x y : Nat) : productPaint a (pairKey x y)=(a x==a y) := by
  by_cases same : x=y
  · subst y
    simp [pair_diagonal,paint_anchor]
  · rcases le_total x y with h|h
    · simp [pairKey,same,productPaint,Nat.unpair_pair,min_eq_left h,max_eq_right h]
    · simp [pairKey,same,productPaint,Nat.unpair_pair,min_eq_right h,max_eq_left h,BEq.comm]

theorem product_spin (a : Nat→Bool) (x y : Nat) :
    Gram.spinVal (productPaint a (pairKey x y))=Gram.spinVal (a x)*Gram.spinVal (a y) := by
  rw [paint_pair]
  cases a x <;> cases a y <;> decide

def columnAssignment (a : Nat→Bool) (j : Nat) (x : Nat) : Bool := a (pairKey x j)

def row (j : Nat) (v : Vector) : Vector := v.map fun w=>(pairKey w.1 j,w.2)

theorem row_read (a : Nat→Bool) (j : Nat) (v : Vector) :
    Gram.read a (row j v)=Gram.read (columnAssignment a j) v := by
  induction v with
  | nil => rfl
  | cons w ws ih =>
    change Gram.entryValue a (pairKey w.1 j,w.2)+Gram.read a (row j ws)=
      Gram.entryValue (columnAssignment a j) w+Gram.read (columnAssignment a j) ws
    rw [ih]
    rfl

theorem product_read (a : Nat→Bool) (j : Nat) (v : Vector) :
    Gram.read (productPaint a) (row j v)=Gram.spinVal (a j)*Gram.read a v := by
  induction v with
  | nil => simp [row,Gram.read]
  | cons w ws ih =>
    change Gram.entryValue (productPaint a) (pairKey w.1 j,w.2)+Gram.read (productPaint a) (row j ws)=
      Gram.spinVal (a j)*(Gram.entryValue a w+Gram.read a ws)
    rw [ih]
    unfold Gram.entryValue
    rw [product_spin]
    ring

def liftSystem (vs : System) : System :=
  (names vs).flatMap fun j=>vs.map (row j)

theorem row_covered (vs : System) (v : Vector) (vm : v∈vs) (j : Nat) (jm : j∈names vs) :
    row j v∈liftSystem vs := List.mem_flatMap.mpr ⟨j,jm,List.mem_map_of_mem vm⟩

theorem row_empty_of_names_nil (vs : System) (v : Vector) (vm : v∈vs) (empty : names vs=[]) : v=[] := by
  cases v with
  | nil => rfl
  | cons w ws =>
    have cover := names_cover vs (w::ws) vm (List.mem_map_of_mem List.mem_cons_self)
    rw [empty] at cover
    exact False.elim (List.not_mem_nil cover)

theorem lift_model (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) :
    Satisfies (liftSystem vs) (productPaint a) := by
  intro w wm
  obtain ⟨j,jm,inside⟩ := List.mem_flatMap.mp wm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp inside
  rw [product_read,fit v vm,mul_zero]

theorem column_model (vs : System) (a : Nat→Bool) (fit : Satisfies (liftSystem vs) a)
    (j : Nat) (jm : j∈names vs) : Satisfies vs (columnAssignment a j) := by
  intro v vm
  rw [←row_read]
  exact fit _ (row_covered vs v vm j jm)

theorem lift_exact (vs : System) : (∃ a,Satisfies (liftSystem vs) a)↔∃ a,Satisfies vs a := by
  constructor
  · rintro ⟨a,fit⟩
    cases h : names vs with
    | nil =>
      refine ⟨fun _=>false,fun v vm=>?_⟩
      rw [row_empty_of_names_nil vs v vm h]
      rfl
    | cons j js =>
      exact ⟨columnAssignment a j,column_model vs a fit j (h.symm ▸ List.mem_cons_self)⟩
  · rintro ⟨a,fit⟩
    exact ⟨productPaint a,lift_model vs a fit⟩

theorem pair_cover (vs : System) (x j : Nat) (xm : x∈names vs) (jm : j∈names vs) :
    pairKey x j∈names (liftSystem vs) := by
  obtain ⟨v,vm,here⟩ := List.mem_flatMap.mp (List.mem_dedup.mp xm)
  obtain ⟨w,wm,eq⟩ := List.mem_map.mp here
  apply names_cover (liftSystem vs) (row j v) (row_covered vs v vm j jm)
  apply List.mem_map.mpr
  exact ⟨(pairKey w.1 j,w.2),List.mem_map_of_mem wm,by simp [eq]⟩

theorem pair_names (vs : System) :
    names (liftSystem vs)⊆(names vs).flatMap (fun x=>(names vs).map (pairKey x)) := by
  intro key km
  obtain ⟨w,wm,here⟩ := List.mem_flatMap.mp (List.mem_dedup.mp km)
  obtain ⟨j,jm,inside⟩ := List.mem_flatMap.mp wm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp inside
  obtain ⟨p,pm,eq⟩ := List.mem_map.mp here
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp pm
  have xm := names_cover vs v vm (List.mem_map_of_mem qm)
  exact List.mem_flatMap.mpr ⟨q.1,xm,List.mem_map.mpr ⟨j,jm,eq⟩⟩

theorem lift_count (vs : System) :
    (liftSystem vs).length=(names vs).length*vs.length := by
  simp [liftSystem,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem lift_entries (vs : System) :
    ((liftSystem vs).map List.length).sum=(names vs).length*(vs.map List.length).sum := by
  have each (j : Nat) : (vs.map (List.length ∘ row j)).sum=(vs.map List.length).sum := by
    simp [row,Function.comp_def]
  have total (ns : List Nat) : ((ns.flatMap fun j=>vs.map (row j)).map List.length).sum=
      ns.length*(vs.map List.length).sum := by
    induction ns with
    | nil => simp
    | cons j js ih =>
      simp [List.flatMap_cons,List.map_append,List.sum_append,each,ih,Nat.succ_mul,Nat.add_comm]
  exact total (names vs)

theorem lift_names_bound (vs : System) : (names (liftSystem vs)).length≤(names vs).length^2 := by
  have subset : names (liftSystem vs)⊆((names vs).flatMap fun x=>(names vs).map (pairKey x)).dedup :=
    fun _ h=>List.mem_dedup.mpr (pair_names vs h)
  have bound := List.Nodup.length_le_of_subset (List.nodup_dedup _) subset
  have small := List.Sublist.length_le (List.dedup_sublist ((names vs).flatMap fun x=>(names vs).map (pairKey x)))
  have eq : ((names vs).flatMap fun x=>(names vs).map (pairKey x)).length=(names vs).length^2 := by
    simp [List.length_flatMap,List.map_const',List.sum_replicate,pow_two]
  exact bound.trans (small.trans eq.le)

theorem iterate_exact (n : Nat) (vs : System) :
    (∃ a,Satisfies (liftSystem^[n] vs) a)↔∃ a,Satisfies vs a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (lift_exact _).trans ih

theorem iterate_names_bound (n : Nat) (vs : System) :
    (names (liftSystem^[n] vs)).length ≤ (names vs).length^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_mul]
    exact (lift_names_bound _).trans (Nat.pow_le_pow_left ih 2)

#print axioms pair_symmetric
#print axioms paint_pair
#print axioms product_read
#print axioms column_model
#print axioms lift_exact
#print axioms pair_cover
#print axioms lift_count
#print axioms lift_entries
#print axioms lift_names_bound
#print axioms iterate_exact
#print axioms iterate_names_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

