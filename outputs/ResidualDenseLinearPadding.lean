import ResidualCNFPinHallDense
import ResidualPureSweep
import ResidualSharedXORBinaryPairFeedbackBarrier
import ResidualScopeGuardStarLinearEncoding

/-! Give every name four incident clauses of both signs with private affine-plane blocks. -/
namespace CanonicalResidual.DenseLinearPadding

open Cslib.Logic.PL Finset DistinctSupports
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding

def table : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(3,false),(4,true),(5,true)],
   [(6,false),(7,true),(8,true)],[(0,false),(3,true),(6,true)],
   [(1,true),(4,false),(7,true)],[(2,false),(5,true),(8,true)],
   [(0,true),(4,true),(8,false)],[(1,true),(5,false),(6,true)],
   [(2,true),(3,true),(7,false)],[(0,false),(5,true),(7,true)],
   [(1,false),(3,true),(8,true)],[(2,false),(4,true),(6,true)]]

private theorem table_width (r : Clause Nat) (hr : r ∈ table) :
    r.length = 3 ∧ (support r).card = 3 := by
  have checked : table.all (fun q => decide (q.length = 3 ∧ (support q).card = 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

theorem table_linear : HornPair.LinearThree table := by
  refine ⟨table_width,?_⟩
  intro r hr q hq ne
  have checked : table.all (fun r => table.all (fun q =>
      decide (r = q ∨ ((support r) ∩ (support q)).card ≤ 1))) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) q hq)).resolve_left ne

private theorem table_range {r : Clause Nat} (hr : r ∈ table) {k : Nat} (hk : k ∈ support r) :
    k < 9 := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hk
  have checked : table.all (fun r => r.all (fun l => decide (l.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) l hl)

private theorem table_witness {r : Clause Nat} (hr : r ∈ table) :
    ∃ k, 0 < k ∧ k < 9 ∧ (k,true) ∈ r := by
  have checked : table.all (fun r => (List.range 9).any
      (fun k => decide (0 < k) && r.contains (k,true))) = true := by decide +kernel
  obtain ⟨k,inside,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked r hr)
  exact ⟨k,of_decide_eq_true (Bool.and_eq_true_iff.mp found).1,List.mem_range.mp inside,
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp found).2⟩

private theorem table_degree {k : Nat} (hk : k < 9) :
    (table.toFinset.filter fun r => k ∈ support r).card = 4 := by
  have checked : (List.range 9).all (fun k => decide
      ((table.toFinset.filter fun r => k ∈ support r).card = 4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))

private theorem table_signed {k : Nat} (hk : k < 9) (b : Bool) :
    ∃ r ∈ table, (k,b) ∈ r := by
  have checked : (List.range 9).all (fun k =>
      table.any (fun r => r.contains (k,true)) && table.any (fun r => r.contains (k,false))) =
      true := by decide +kernel
  obtain ⟨positive,negative⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
  have found : table.any (fun r => r.contains (k,b)) = true := by cases b <;> assumption
  obtain ⟨r,hr,yes⟩ := List.any_eq_true.mp found
  exact ⟨r,hr,List.contains_iff_mem.mp yes⟩

def home (v : Nat) : Nat := 16 * v
def localName (v k : Nat) : Nat := home v + k
def gadget (v : Nat) : CNF Nat := table.relabel (localName v)
def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap gadget

private theorem local_inj (v : Nat) : Function.Injective (localName v) :=
  fun _ _ h => Nat.add_left_cancel h

private theorem home_inj : Function.Injective home := by
  intro u v h
  unfold home at h
  omega

private theorem gadget_names {v w : Nat} {r : Clause Nat} (hr : r ∈ gadget v)
    (hw : w ∈ support r) : ∃ k < 9, w = localName v k := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hw
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨k,table_range hq hk,rfl⟩

private theorem home_names {f : CNF Nat} {w : Nat} {r : Clause Nat} (hr : r ∈ f.relabel home)
    (hw : w ∈ support r) : ∃ v ∈ f.distinctVars, w = home v := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hw
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨v,b⟩,hl,same⟩ := support_mem.mp hk
  change v = k at same
  subst v
  exact ⟨k,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,hl⟩),rfl⟩

private theorem across (f : CNF Nat) (v : Nat) {r q : Clause Nat}
    (hr : r ∈ f.relabel home) (hq : q ∈ gadget v) :
    (support r ∩ support q).card ≤ 1 := by
  have sub : support r ∩ support q ⊆ {home v} := by
    intro x hx
    obtain ⟨w,_,eq⟩ := home_names hr (Finset.mem_inter.mp hx).1
    obtain ⟨k,hk,eq'⟩ := gadget_names hq (Finset.mem_inter.mp hx).2
    apply Finset.mem_singleton.mpr
    simp only [localName,home] at eq eq' ⊢
    omega
  simpa using Finset.card_le_card sub

private theorem separate {u v : Nat} (ne : u ≠ v) {r q : Clause Nat}
    (hr : r ∈ gadget u) (hq : q ∈ gadget v) : (support r ∩ support q).card ≤ 1 := by
  have empty : support r ∩ support q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨k,hk,eq⟩ := gadget_names hr (Finset.mem_inter.mp hw).1
    obtain ⟨j,hj,eq'⟩ := gadget_names hq (Finset.mem_inter.mp hw).2
    unfold localName home at eq eq'
    omega
  simp [empty]

theorem pad_linear {f : CNF Nat} (linear : HornPair.LinearThree f) :
    HornPair.LinearThree (pad f) := by
  have main := relabel_linear linear home_inj
  have block (v : Nat) : HornPair.LinearThree (gadget v) := relabel_linear table_linear (local_inj v)
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact main.1 r hr
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hr
      exact (block v).1 r inside
  · intro r hr q hq ne
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hq with hq | hq
    · exact main.2 r hr q hq ne
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hq
      exact across f v hr inside
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hr
      rw [Finset.inter_comm]
      exact across f v hq inside
    · obtain ⟨u,_,left⟩ := List.mem_flatMap.mp hr
      obtain ⟨v,_,right⟩ := List.mem_flatMap.mp hq
      by_cases same : u = v
      · subst v
        exact (block u).2 r left q right ne
      · exact separate same left right

private theorem clause_relabel_inj {name : Nat → Nat} (inj : Function.Injective name) :
    Function.Injective (Clause.relabel name) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  change (name x,a) = (name y,b) at eq
  obtain ⟨names,signs⟩ := Prod.mk.inj eq
  have same := inj names
  subst y
  subst b
  rfl

private theorem pad_names {f : CNF Nat} {w : Nat} (used : w ∈ (pad f).vars) :
    ∃ v ∈ f.distinctVars, ∃ k < 9, w = localName v k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  have hs : w ∈ support r := support_mem.mpr ⟨(w,b),hl,rfl⟩
  rcases List.mem_append.mp hr with main | extra
  · obtain ⟨v,hv,rfl⟩ := home_names main hs
    exact ⟨v,hv,0,by decide,by simp [localName]⟩
  · obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp extra
    exact ⟨v,hv,gadget_names inside hs⟩

theorem pad_dense (f : CNF Nat) : CNFPinHall.Dense (pad f) := by
  intro w used
  obtain ⟨v,hv,k,hk,rfl⟩ := pad_names used
  let source := table.toFinset.filter fun q => k ∈ support q
  have sub : (source.image (Clause.relabel (localName v))) ⊆
      (pad f).toFinset.filter (fun q => localName v k ∈ support q) := by
    intro q hq
    obtain ⟨row,hrow,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨listed,seen⟩ := Finset.mem_filter.mp hrow
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (List.mem_toFinset.mp listed)⟩)),?_⟩
    rw [support_relabel]
    exact Finset.mem_image.mpr ⟨k,seen,rfl⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (clause_relabel_inj (local_inj v)),table_degree hk] at bound
  exact bound

theorem pad_both_signs (f : CNF Nat) : PureSweep.BothSigns (pad f) := by
  intro w used b
  obtain ⟨v,hv,k,hk,rfl⟩ := pad_names used
  obtain ⟨r,hr,literal⟩ := table_signed hk b
  refine ⟨r.relabel (localName v),List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩),?_⟩
  exact List.mem_map_of_mem (f := Prod.map (localName v) id) literal

def lift (a : Nat → Bool) (x : Nat) : Bool := if x % 16 = 0 then a (x / 16) else true

private theorem lift_home (a : Nat → Bool) (v : Nat) : lift a (home v) = a v := by
  have modZero : home v % 16 = 0 := by unfold home; omega
  have divide : home v / 16 = v := by unfold home; omega
  simp [lift,modZero,divide]

theorem pad_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool, b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,eq,hb⟩
    have main : (f.relabel home).eval b = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp hb r (List.mem_append_left _ hr)
    rwa [CNF.eval_relabel,eq] at main
  · intro good
    have eq : lift a ∘ home = a := funext (lift_home a)
    refine ⟨lift a,eq,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with main | extra
    · have yes : (f.relabel home).eval (lift a) = true := by rwa [CNF.eval_relabel,eq]
      exact (CNF.eval_eq_true_iff ..).mp yes r main
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp extra
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show r ∈ gadget v from inside)
      obtain ⟨k,pos,small,literal⟩ := table_witness hq
      have tag : localName v k % 16 ≠ 0 := by unfold localName home; omega
      rw [Clause.eval_relabel]
      apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨(k,true),literal,by simp [lift,tag]⟩

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b ∘ home,(pad_pointwise f _).mp ⟨b,rfl,hb⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (pad_pointwise f a).mpr ha
    exact ⟨b,hb⟩

end CanonicalResidual.DenseLinearPadding
