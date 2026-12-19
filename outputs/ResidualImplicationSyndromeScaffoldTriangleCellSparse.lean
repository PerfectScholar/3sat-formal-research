import ResidualImplicationSyndromeScaffoldTriangleCell
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Local support bounds compose because the private names of different cells
are disjoint. This classifies every invariant on at most three labels. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Sparse

open Barrier (Triple)
open ModThreeDense (F)
open scoped BigOperators

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

abbrev Form := (Nat → F) →ₗ[F] F
abbrev Weights (ts : List Triple) := Fin ts.length → Fin 7 → F

def rowAt (ts : List Triple) (i : Fin ts.length) (r : Fin 7) : Triple :=
  (cell ts[i] i.val)[r.val]'(by simp [cell])

theorem row_mem (ts : List Triple) (i : Fin ts.length) (r : Fin 7) : rowAt ts i r ∈ expand ts := by
  apply List.mem_flatMap.mpr
  refine ⟨(ts[i],i.val),List.mk_mem_zipIdx_iff_getElem?.mpr ?_,List.getElem_mem _⟩
  exact List.getElem?_eq_getElem i.isLt

theorem row_models (ts : List Triple) (a : Nat → F) :
    Models (expand ts) a ↔ ∀ i r,sumAt (rowAt ts i r) a = 1 := by
  constructor
  · exact fun h i r => h _ (row_mem ts i r)
  · intro h t used
    obtain ⟨⟨u,j⟩,inList,inCell⟩ := List.mem_flatMap.mp used
    obtain ⟨hi,atIndex⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp inList)
    obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp inCell
    obtain ⟨fits,eq⟩ := List.getElem?_eq_some_iff.mp hr
    have small : r < 7 := by simpa [cell] using fits
    subst u
    rw [← eq]
    exact h ⟨j,hi⟩ ⟨r,small⟩

def atName (v : Nat) : Form where
  toFun a := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem atName_apply (v : Nat) (a : Nat → F) : atName v a = a v := rfl

def rowForm (t : Triple) : Form := atName t.1 + atName t.2.1 + atName t.2.2

@[simp] theorem rowForm_apply (t : Triple) (a : Nat → F) : rowForm t a = sumAt t a := rfl

def point (v : Nat) : Nat → F := fun w => indicator w v

@[simp] theorem sumAt_point (t : Triple) (v : Nat) : sumAt t (point v) = coefficient t v := rfl

theorem affine_combination (ts : List Triple) (l : Form) (d : F)
    (invariant : ∀ a,Models (expand ts) a → l a = d) :
    ∃ w : Weights ts,
      (∀ a,l a = ∑ i,∑ r,w i r * sumAt (rowAt ts i r) a) ∧ d = ∑ i,∑ r,w i r := by
  let form : Fin ts.length × Fin 7 → Form := fun p => rowForm (rowAt ts p.1 p.2)
  obtain ⟨base,baseModel,_⟩ := modular_model ts (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have byRows := (row_models ts base).mp baseModel
  have kernels : (⨅ p, LinearMap.ker (form p)) ≤ LinearMap.ker l := by
    intro direction zero
    have zeroAt (i : Fin ts.length) (r : Fin 7) : rowForm (rowAt ts i r) direction = 0 :=
      (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp zero (i,r)))
    have after : Models (expand ts) (base + direction) := (row_models _ _).mpr fun i r => by
      rw [← rowForm_apply,map_add,zeroAt,add_zero,rowForm_apply,byRows]
    apply LinearMap.mem_ker.mpr
    have still := invariant _ after
    rw [map_add,invariant _ baseModel] at still
    exact add_left_cancel (still.trans (add_zero d).symm)
  obtain ⟨c,spanEq⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (mem_span_of_iInf_ker_le_ker kernels)
  have read (a : Nat → F) : l a = ∑ i,∑ r,c (i,r) * sumAt (rowAt ts i r) a := by
    have eq := congrArg (fun f : Form => f a) spanEq.symm
    simpa [form,LinearMap.sum_apply,Fintype.sum_prod_type] using eq
  refine ⟨fun i r => c (i,r),read,?_⟩
  simpa [byRows] using (invariant _ baseModel).symm.trans (read base)

private theorem edge_eq_edge {i k : Nat} {j l : Fin 9} :
    edge i j = edge k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have eq : (Sum.inr (i,j) : Label) = Sum.inr (k,l) := name_injective h
    simpa using eq
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem port_ne_edge (x i : Nat) (j : Fin 9) : port x ≠ edge i j := by
  intro h
  have impossible : (Sum.inl x : Label) = Sum.inr (i,j) := name_injective h
  cases impossible

private theorem port_eq_port {x y : Nat} : port x = port y ↔ x = y := by
  constructor
  · intro h
    have eq : (Sum.inl x : Label) = Sum.inl y := name_injective h
    simpa using eq
  · rintro rfl
    rfl

def blockCoeff {ts : List Triple} (w : Weights ts) (i : Fin ts.length) (v : Nat) : F :=
  ∑ r,w i r * coefficient (rowAt ts i r) v

def privateAt (w : Fin 7 → F) (j : Fin 9) : F :=
  ![w 0+w 1,w 0+w 2,w 0+w 3,w 1+w 4,w 2+w 5,w 3+w 6,w 4+w 5,w 5+w 6,w 4+w 6] j

private theorem outside_edge {ts : List Triple} (w : Weights ts) (i k : Fin ts.length)
    (different : k ≠ i) (j : Fin 9) : blockCoeff w k (edge i.val j) = 0 := by
  have diff : k.val ≠ i.val := fun h => different (Fin.ext h)
  apply Finset.sum_eq_zero
  intro r _
  fin_cases r <;> simp [rowAt,cell,coefficient,indicator,edge_eq_edge,diff,port_ne_edge]

theorem block_private {ts : List Triple} (w : Weights ts) (i : Fin ts.length) (j : Fin 9) :
    blockCoeff w i (edge i.val j) = privateAt (w i) j := by
  fin_cases j <;>
    simp [blockCoeff,Fin.sum_univ_succ,rowAt,cell,coefficient,indicator,edge_eq_edge,
      port_ne_edge,privateAt]

theorem whole_private {ts : List Triple} (w : Weights ts) (i : Fin ts.length) (j : Fin 9) :
    ∑ k, blockCoeff w k (edge i.val j) = privateAt (w i) j := by
  rw [Finset.sum_eq_single i (fun k _ hk => outside_edge w i k hk j) (by simp),block_private]

private theorem private_word (w : Fin 7 → F) :
    List.ofFn (privateAt w) = privateCoefficients (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) := by
  simp [privateAt,privateCoefficients,List.ofFn_succ]

private theorem weights_word (w : Fin 7 → F) : List.ofFn w = [w 0,w 1,w 2,w 3,w 4,w 5,w 6] := by
  simp [List.ofFn_succ]

private theorem count_indices {n : Nat} (w : Fin n → F) :
    nonzeroCount (List.ofFn w) = (Finset.univ.filter fun i => w i ≠ 0).card := by
  classical
  rw [List.ofFn_eq_map,nonzeroCount,List.filter_map,List.length_map]
  let kept := (List.finRange n).filter fun i => w i != 0
  have nd : kept.Nodup := (List.nodup_finRange n).filter _
  have eq : kept.toFinset = Finset.univ.filter fun i => w i ≠ 0 := by
    ext i
    simp [kept]
  rw [← eq,List.toFinset_card_of_nodup nd]
  rfl

private theorem each_active_has_two (w : Fin 7 → F) (live : ∃ r,w r ≠ 0) :
    ∃ x y : Fin 9,x ≠ y ∧ privateAt w x ≠ 0 ∧ privateAt w y ≠ 0 := by
  classical
  have stable := rowCombination_stable (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  have two : 1 < (Finset.univ.filter fun j => privateAt w j ≠ 0).card := by
    by_contra small
    have less : nonzeroCount (List.ofFn (privateAt w)) < 2 := by rw [count_indices]; omega
    rw [private_word] at less
    have none := stable.1 less
    rw [← weights_word] at none
    obtain ⟨r,hr⟩ := live
    have member : w r ∈ List.ofFn w := List.mem_ofFn.mpr ⟨r,rfl⟩
    exact hr (beq_iff_eq.mp (List.all_eq_true.mp none _ member))
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp two
  exact ⟨x,y,xy,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

private theorem only_live_cell {ts : List Triple} (w : Weights ts) (s : Finset Nat) (small : s.card ≤ 3)
    (off : ∀ v ∉ s, ∑ i, blockCoeff w i v = 0)
    (i k : Fin ts.length) (li : ∃ r,w i r ≠ 0) (lk : ∃ r,w k r ≠ 0) : i = k := by
  classical
  by_contra h
  obtain ⟨a,b,ab,ha,hb⟩ := each_active_has_two (w i) li
  obtain ⟨c,d,cd,hc,hd⟩ := each_active_has_two (w k) lk
  have inSet (p : Fin ts.length) (j : Fin 9) (hz : privateAt (w p) j ≠ 0) :
      edge p.val j ∈ s := by
    by_contra away
    exact hz ((whole_private w p j).symm.trans (off _ away))
  let four : Finset Nat := {edge i.val a,edge i.val b,edge k.val c,edge k.val d}
  have all : four ⊆ s := by
    intro v hv
    simp only [four,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact inSet i a ha
    · exact inSet i b hb
    · exact inSet k c hc
    · exact inSet k d hd
  have diff : i.val ≠ k.val := fun e => h (Fin.ext e)
  have large : four.card = 4 := by
    simp [four,Finset.card_insert_of_notMem,edge_eq_edge,diff,ab,cd]
  have bound := Finset.card_le_card all
  omega

private theorem distinct_triple (t : Triple) (h : (Barrier.names t).Nodup) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simpa [Barrier.names,and_assoc] using h

private def cellNames (t : Triple) (i : Nat) : List Nat :=
  List.ofFn (edge i) ++ [port t.1,port t.2.1,port t.2.2]

private theorem cellNames_nodup {t : Triple} (nd : (Barrier.names t).Nodup) (i : Nat) :
    (cellNames t i).Nodup := by
  obtain ⟨xy,xz,yz⟩ := distinct_triple t nd
  unfold cellNames
  apply List.nodup_append.mpr
  refine ⟨?_,by simp [port_eq_port,xy,xz,yz],?_⟩
  · rw [List.ofFn_eq_map]
    exact (List.nodup_finRange 9).map (fun _ _ h => (edge_eq_edge.mp h).2)
  · intro v hv u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl <;> exact (port_ne_edge _ _ _).symm

private theorem cellWord {ts : List Triple} (distinct : Barrier.Distinct ts)
    (w : Weights ts) (i : Fin ts.length) :
    (cellNames ts[i] i.val).map (blockCoeff w i) =
      List.ofFn (privateAt (w i)) ++ [w i 1,w i 2,w i 3] := by
  obtain ⟨xy,xz,yz⟩ := distinct_triple ts[i] (distinct _ (List.getElem_mem _))
  change ts[i.val].1 ≠ ts[i.val].2.1 at xy
  change ts[i.val].1 ≠ ts[i.val].2.2 at xz
  change ts[i.val].2.1 ≠ ts[i.val].2.2 at yz
  have privateEq : blockCoeff w i ∘ edge i.val = privateAt (w i) :=
    funext (block_private w i)
  have neq (j : Fin 9) (v : Nat) : edge i.val j ≠ port v := (port_ne_edge v i.val j).symm
  have portA : blockCoeff w i (port ts[i].1) = w i 1 := by
    simp [blockCoeff,Fin.sum_univ_succ,rowAt,cell,coefficient,indicator,port_eq_port,neq,xy.symm,xz.symm]
  have portB : blockCoeff w i (port ts[i].2.1) = w i 2 := by
    simp [blockCoeff,Fin.sum_univ_succ,rowAt,cell,coefficient,indicator,port_eq_port,neq,xy,yz.symm]
  have portC : blockCoeff w i (port ts[i].2.2) = w i 3 := by
    simp [blockCoeff,Fin.sum_univ_succ,rowAt,cell,coefficient,indicator,port_eq_port,neq,xz,yz]
  simp only [cellNames,List.map_append,List.map_ofFn,List.map_cons,List.map_nil,privateEq,portA,portB,portC]

private theorem count_supported (g : Nat → F) (s : Finset Nat) (xs : List Nat) (nd : xs.Nodup)
    (off : ∀ v ∉ s,g v = 0) : nonzeroCount (xs.map g) ≤ s.card := by
  classical
  let kept := xs.filter (fun v => g v != 0)
  have included : kept.toFinset ⊆ s := by
    intro v inKept
    have test := (List.mem_filter.mp (List.mem_toFinset.mp inKept)).2
    by_contra away
    simp [off v away] at test
  have ndKept : kept.Nodup := nd.filter _
  have bound := Finset.card_le_card included
  rw [List.toFinset_card_of_nodup ndKept] at bound
  rw [nonzeroCount,List.filter_map,List.length_map]
  exact bound

theorem sparse_affine {ts : List Triple} (distinct : Barrier.Distinct ts) (l : Form) (d : F)
    (invariant : ∀ a, Models (expand ts) a → l a = d)
    (s : Finset Nat) (short : s.card ≤ 3) (off : ∀ v ∉ s,l (point v) = 0)
    (nonzero : ∃ v,l (point v) ≠ 0) :
    ∃ t ∈ expand ts,∃ c : F, c ≠ 0 ∧ d = c ∧ ∀ a,l a = c * sumAt t a := by
  classical
  obtain ⟨w,read,readD⟩ := affine_combination ts l d invariant
  have offRows (v : Nat) (hv : v ∉ s) : ∑ i,blockCoeff w i v = 0 := by
    simpa only [read,blockCoeff,sumAt_point] using off v hv
  have existsLive : ∃ i r, w i r ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨v,hv⟩ := nonzero
    apply hv
    simp [read,h]
  obtain ⟨i,r,live⟩ := existsLive
  have other (k : Fin ts.length) (hk : k ≠ i) (j : Fin 7) : w k j = 0 := by
    by_contra hn
    exact hk (only_live_cell w s short offRows k i ⟨j,hn⟩ ⟨r,live⟩)
  have oneBlock (a : Nat → F) : l a = ∑ j,w i j * sumAt (rowAt ts i j) a := by
    rw [read,Finset.sum_eq_single i]
    · intro k _ hk
      simp [other k hk]
    · simp
  have offBlock (v : Nat) (hv : v ∉ s) : blockCoeff w i v = 0 := by
    simpa only [oneBlock,blockCoeff,sumAt_point] using off v hv
  have bound := count_supported (blockCoeff w i) s (cellNames ts[i] i.val)
    (cellNames_nodup (distinct _ (List.getElem_mem _)) i.val) offBlock
  rw [cellWord distinct,private_word] at bound
  have localBound := (rowCombination_stable (w i 0) (w i 1) (w i 2) (w i 3) (w i 4) (w i 5) (w i 6)).2.1
    (bound.trans short)
  rw [← weights_word,count_indices] at localBound
  have onlyRow (j : Fin 7) (hj : j ≠ r) : w i j = 0 := by
    by_contra hn
    exact hj (Finset.card_le_one.mp localBound _ (by simp [hn]) _ (by simp [live]))
  have single (a : Nat → F) : l a = w i r * sumAt (rowAt ts i r) a := by
    rw [oneBlock,Finset.sum_eq_single r]
    · intro j _ hj
      simp [onlyRow j hj]
    · simp
  obtain ⟨base,model,_⟩ := modular_model ts (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have used := row_mem ts i r
  have value : d = w i r := by
    rw [← invariant base model,single,model _ used,mul_one]
  exact ⟨rowAt ts i r,used,w i r,live,value,single⟩

private theorem coefficient_one {t : Triple} (nd : (Barrier.names t).Nodup)
    {v : Nat} (used : v ∈ Barrier.names t) : coefficient t v = 1 := by
  obtain ⟨xy,xz,yz⟩ := distinct_triple t nd
  simp only [Barrier.names,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> simp [coefficient,indicator,xy,xy.symm,xz,xz.symm,yz,yz.symm]

theorem no_fixed_difference {ts : List Triple} (distinct : Barrier.Distinct ts) {x y : Nat}
    (xy : x ≠ y) (d : F) : ¬ ∀ a, Models (expand ts) a → a x - a y = d := by
  classical
  intro invariant
  let s : Finset Nat := {x,y}
  let l : Form := atName x - atName y
  have count : s.card = 2 := Finset.card_pair_eq_two_iff.mpr xy
  have off (v : Nat) (hv : v ∉ s) : l (point v) = 0 := by
    simp [s] at hv
    simp [l,point,indicator,Ne.symm hv.1,Ne.symm hv.2]
  have nz : l (point x) ≠ 0 := by simp [l,point,indicator,xy.symm]
  obtain ⟨t,ht,c,hc,_,read⟩ := sparse_affine distinct l d invariant s (by omega) off ⟨x,nz⟩
  have nd := expand_distinct ts _ ht
  have included : (Barrier.names t).toFinset ⊆ s := by
    intro v used
    by_contra away
    have eq := read (point v)
    rw [off v away,sumAt_point,coefficient_one nd (List.mem_toFinset.mp used),mul_one] at eq
    exact hc eq.symm
  have enough := Finset.card_le_card included
  rw [List.toFinset_card_of_nodup nd,count] at enough
  simp [Barrier.names] at enough

theorem no_ternary_zero {ts : List Triple} (distinct : Barrier.Distinct ts) {x y z : Nat}
    (xy : x ≠ y) (xz : x ≠ z) :
    ¬ ∀ a, Models (expand ts) a → a x + a y + a z = 0 := by
  classical
  intro invariant
  let s : Finset Nat := {x,y,z}
  let l : Form := atName x + atName y + atName z
  have count : s.card ≤ 3 := by
    have first := Finset.card_insert_le x ({y,z} : Finset Nat)
    have second := Finset.card_insert_le y ({z} : Finset Nat)
    simp only [Finset.card_singleton] at second
    exact first.trans (by omega)
  have off (v : Nat) (hv : v ∉ s) : l (point v) = 0 := by
    simp [s] at hv
    simp [l,point,indicator,Ne.symm hv.1,Ne.symm hv.2.1,Ne.symm hv.2.2]
  have nz : l (point x) ≠ 0 := by simp [l,point,indicator,xy.symm,xz.symm]
  obtain ⟨_,_,c,hc,eq,_⟩ := sparse_affine distinct l 0 invariant s count off ⟨x,nz⟩
  exact hc eq.symm

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Sparse
