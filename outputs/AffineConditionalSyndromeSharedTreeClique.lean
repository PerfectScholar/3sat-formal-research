import AffineConditionalSyndromeSharedTreeLower
import Mathlib.Data.List.Perm.Subperm

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 2100000

abbrev Point (m : Nat) := Fin m

def zero (m : Nat) : Bits := List.ofFn (0 : Word (m*m))

def column {m : Nat} (u v : Point m) : Word (m*m) :=
  fun i =>
    let p := (finProdFinEquiv : Point m × Point m ≃ Fin (m*m)).symm i
    decide ((p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u))

def edge {m : Nat} (u v : Point m) : Bits := List.ofFn (column u v)

@[simp] theorem column_at {m : Nat} (u v a b : Point m) :
    column u v (finProdFinEquiv (a,b)) = decide ((a=u ∧ b=v) ∨ (a=v ∧ b=u)) := by
  simp [column]

theorem edge_comm {m : Nat} (u v : Point m) : edge u v = edge v u := by
  unfold edge
  congr 1
  funext i
  simp [column,or_comm]

def row {m : Nat} (u : Point m) : Options := zero m :: List.ofFn (edge u)

theorem row_zero {m : Nat} (u : Point m) : zero m ∈ row u := List.mem_cons_self

theorem row_edge {m : Nat} (u v : Point m) : edge u v ∈ row u :=
  List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨v,rfl⟩)

theorem row_injective (m : Nat) : Function.Injective (@row m) := by
  intro u v eq
  have has : edge u u ∈ row v := eq ▸ row_edge u u
  change edge u u ∈ zero m :: List.ofFn (edge v) at has
  rcases List.mem_cons.mp has with z | listed
  · have h := congrArg (fun x : Bits => ofList (m*m) x (finProdFinEquiv (u,u))) z
    simp [zero,edge] at h
  · obtain ⟨w,read⟩ := List.mem_ofFn.mp listed
    have h := congrArg (fun x : Bits => ofList (m*m) x (finProdFinEquiv (u,u))) read
    have ids : (u=v ∧ u=w) ∨ (u=w ∧ u=v) := by
      simpa [edge] using h
    exact ids.elim And.left And.right

def blocks (m : Nat) : Blocks := List.ofFn (@row m)

theorem blocks_nodup (m : Nat) : (blocks m).Nodup :=
  List.nodup_ofFn.mpr (row_injective m)

@[simp] theorem blocks_length (m : Nat) : (blocks m).length = m := List.length_ofFn

theorem row_present {m : Nat} (u : Point m) : row u ∈ blocks m :=
  List.mem_ofFn.mpr ⟨u,rfl⟩

def vertices (m : Nat) (bs : Blocks) : Finset (Point m) :=
  Finset.univ.filter (fun u => row u ∈ bs)

@[simp] theorem mem_vertices {m : Nat} {bs : Blocks} {u : Point m} :
    u ∈ vertices m bs ↔ row u ∈ bs := by simp [vertices]

theorem vertices_card {m : Nat} {bs : Blocks} (noDup : bs.Nodup)
    (subset : bs ⊆ blocks m) : (vertices m bs).card = bs.length := by
  have imageEq : (vertices m bs).image row = bs.toFinset := by
    ext x
    simp only [Finset.mem_image,mem_vertices,List.mem_toFinset]
    constructor
    · rintro ⟨u,used,rfl⟩
      exact used
    · intro used
      obtain ⟨u,rfl⟩ := List.mem_ofFn.mp (subset used)
      exact ⟨u,used,rfl⟩
  rw [← Finset.card_image_of_injective (vertices m bs) (row_injective m),
    imageEq,List.toFinset_card_of_nodup noDup]

theorem pick_vertices {m k : Nat} {bs : Blocks} (enough : k ≤ (vertices m bs).card) :
    ∃ a : Fin k ↪ Point m, ∀ i, row (a i) ∈ bs := by
  obtain ⟨s,sub,card⟩ := Finset.exists_subset_card_eq enough
  let e := (s.equivFinOfCardEq card).symm
  refine ⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,?_⟩
  exact fun i => mem_vertices.mp (sub (e i).property)

private theorem count_zero {m : Nat} {bs : Blocks}
    (has : ∀ b ∈ bs, zero m ∈ b) : (0 : Word (m*m)) ∈ choices (m*m) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    refine ⟨zero m,has b List.mem_cons_self,0,ih (fun x hx => has x (List.mem_cons_of_mem _ hx)),?_⟩
    simp [zero]

theorem all_zero (m : Nat) : RePair.HasSum (zero m,blocks m) := by
  change ofList (zero m).length (zero m) ∈ choices (zero m).length (blocks m)
  have width : (zero m).length = m*m := by simp [zero]
  rw [width]
  simpa [zero] using count_zero (bs := blocks m) (fun b used => by
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp used
    exact row_zero u)

private theorem choices_sublist_zero {m : Nat} {a b : Blocks} (sub : a.Sublist b)
    (has : ∀ row ∈ b, zero m ∈ row) {v : Word (m*m)} (formed : v ∈ choices (m*m) a) :
    v ∈ choices (m*m) b := by
  induction sub generalizing v with
  | slnil => exact formed
  | cons row sub ih =>
    refine ⟨zero m,has row List.mem_cons_self,v,ih (fun r hr => has r (List.mem_cons_of_mem _ hr)) formed,?_⟩
    simp [zero]
  | cons_cons row sub ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := formed
    exact ⟨x,hx,y,ih (fun r hr => has r (List.mem_cons_of_mem _ hr)) hy,rfl⟩

private theorem choices_subperm_zero {m : Nat} {a b : Blocks} (sub : a.Subperm b)
    (has : ∀ row ∈ b, zero m ∈ row) {v : Word (m*m)} (formed : v ∈ choices (m*m) a) :
    v ∈ choices (m*m) b := by
  obtain ⟨c,order,sublist⟩ := List.subperm_iff.mp sub
  rw [← CoordinateComponents.choices_perm order]
  exact choices_sublist_zero sublist (fun r hr => has r (order.mem_iff.mp hr)) formed

private theorem indexed_choices {m k : Nat} (rows : Fin k → Options)
    (values : Fin k → Word (m*m)) (has : ∀ i, List.ofFn (values i) ∈ rows i) :
    (∑ i, values i) ∈ choices (m*m) (List.ofFn rows) := by
  induction k with
  | zero => simp [choices]
  | succ k ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    refine ⟨List.ofFn (values 0),has 0,_,ih (fun i => rows i.succ)
      (fun i => values i.succ) (fun i => has i.succ),?_⟩
    simp

def code {m k : Nat} (a b : Fin k → Point m) (flags : Fin k → Bool) : Word (m*m) :=
  ∑ i, if flags i then column (a i) (b i) else 0

theorem code_choices {m k : Nat} {bs : Blocks} (a : Fin k ↪ Point m) (b : Fin k → Point m)
    (selected : ∀ i, row (a i) ∈ bs) (valid : bs ⊆ blocks m) (flags : Fin k → Bool) :
    code a b flags ∈ choices (m*m) bs := by
  have appears : (List.ofFn (fun i => row (a i))) ⊆ bs := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact selected i
  have nd : (List.ofFn (fun i => row (a i))).Nodup :=
    List.nodup_ofFn.mpr ((row_injective m).comp a.injective)
  apply choices_subperm_zero (nd.subperm appears)
  · intro r used
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp (valid used)
    exact row_zero u
  · apply indexed_choices
    intro i
    change List.ofFn (if flags i then column (a i) (b i) else 0) ∈ row (a i)
    cases h : flags i
    · simpa [h,zero] using row_zero (a i)
    · simpa [h,edge] using row_edge (a i) (b i)

theorem code_comm {m k : Nat} (a b : Fin k → Point m) (flags : Fin k → Bool) :
    code a b flags = code b a flags := by
  have swap (u v : Point m) : column u v = column v u := List.ofFn_injective (edge_comm u v)
  unfold code
  apply Finset.sum_congr rfl
  intro i _
  rw [swap (a i) (b i)]

theorem code_read {m k : Nat} (a b : Fin k ↪ Point m) (apart : ∀ i j, a i ≠ b j)
    (flags : Fin k → Bool) (i : Fin k) :
    code a b flags (finProdFinEquiv (a i,b i)) = flags i := by
  classical
  rw [code,Finset.sum_apply,Finset.sum_eq_single i]
  · cases flags i <;> simp [Bool.zero_eq_false]
  · intro j _ neq
    have first : a i ≠ a j := fun e => neq (a.injective e).symm
    cases flags j <;> simp [first,apart,Bool.zero_eq_false]
  · simp

theorem code_injective {m k : Nat} (a b : Fin k ↪ Point m) (apart : ∀ i j, a i ≠ b j) :
    Function.Injective (code a b) := by
  intro f g same
  funext i
  exact (code_read a b apart f i).symm.trans
    ((congrArg (fun v : Word (m*m) => v (finProdFinEquiv (a i,b i))) same).trans
      (code_read a b apart g i))

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique
