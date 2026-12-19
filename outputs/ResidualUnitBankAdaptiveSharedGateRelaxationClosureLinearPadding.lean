import ResidualDenseLinearPaddingNative
import ResidualUnitBankAdaptiveSharedGateRelaxationClosureLinearBarrier

/-! A private linear ternary block supplies a complete primal graph with
positive and negative clauses whose assignments can be checked independently. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier.Padding

open Cslib.Logic.PL Finset DistinctSupports
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear support_relabel)
open DenseLinearPadding (home localName)

set_option maxHeartbeats 850000
set_option maxRecDepth 4000

def table : CNF Nat :=
  [[(0,true),(1,true),(2,true)],
   [(0,true),(3,false),(4,true)],
   [(0,true),(5,false),(6,true)],
   [(0,true),(7,false),(8,true)],
   [(0,true),(9,false),(10,true)],
   [(0,true),(11,false),(12,true)],
   [(0,true),(13,false),(14,true)],
   [(1,false),(3,false),(5,false)],
   [(1,false),(4,true),(6,true)],
   [(1,false),(7,false),(9,false)],
   [(1,false),(8,true),(10,true)],
   [(1,false),(11,false),(13,false)],
   [(1,false),(12,true),(14,true)],
   [(2,true),(3,false),(6,true)],
   [(2,true),(4,true),(5,false)],
   [(2,false),(7,false),(10,false)],
   [(2,true),(8,true),(9,false)],
   [(2,true),(11,false),(14,true)],
   [(2,true),(12,true),(13,false)],
   [(3,false),(7,false),(11,false)],
   [(3,true),(8,true),(12,true)],
   [(3,false),(9,false),(13,false)],
   [(3,false),(10,true),(14,true)],
   [(4,true),(7,false),(12,true)],
   [(4,false),(8,false),(11,false)],
   [(4,true),(9,false),(14,true)],
   [(4,true),(10,true),(13,false)],
   [(5,false),(7,false),(13,false)],
   [(5,false),(8,true),(14,true)],
   [(5,false),(9,false),(11,false)],
   [(5,false),(10,true),(12,true)],
   [(6,true),(7,false),(14,true)],
   [(6,true),(8,true),(13,false)],
   [(6,true),(9,false),(12,true)],
   [(6,true),(10,true),(11,false)]]

def bit (k : Nat) : Bool := k % 2 == 0

private theorem table_shape : ∀ r ∈ table,r.length = 3 ∧ (support r).card = 3 := by
  have ok : table.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)

theorem table_linear : HornPair.LinearThree table := by
  refine ⟨table_shape,?_⟩
  have ok : table.all (fun a => table.all (fun b =>
    decide (a = b ∨ ((support a) ∩ (support b)).card ≤ 1))) = true := by decide +kernel
  exact fun a ha b hb ne =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb)).resolve_left ne

private theorem table_range {r : Clause Nat} (listed : r ∈ table) {k : Nat} (used : k ∈ support r) : k < 15 := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp used
  have ok : table.all (fun r => r.all (fun l => decide (l.1 < 15))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok r listed) l hl)

private theorem table_witness {r : Clause Nat} (listed : r ∈ table) :
    ∃ k < 15,0 < k ∧ (k,bit k) ∈ r := by
  have ok : table.all (fun r => r.any (fun l => decide (0 < l.1 ∧ l.1 < 15 ∧ l.2 = bit l.1))) = true :=
    by decide +kernel
  obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok r listed)
  obtain ⟨first,within,sign⟩ := of_decide_eq_true good
  exact ⟨l.1,within,first,show (l.1,bit l.1) ∈ r from sign ▸ hl⟩

private theorem table_clique {j k : Nat} (hj : j < 15) (hk : k < 15) (diff : j ≠ k) :
    ∃ c ∈ table,j ∈ support c ∧ k ∈ support c := by
  have ok : (List.range 15).all (fun x => (List.range 15).all (fun y => x == y ||
    table.any (fun c => decide (x ∈ support c ∧ y ∈ support c)))) = true := by decide +kernel
  have answer := List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)
  rcases Bool.or_eq_true_iff.mp answer with same | yes
  · exact (diff (beq_iff_eq.mp same)).elim
  obtain ⟨c,hc,good⟩ := List.any_eq_true.mp yes
  exact ⟨c,hc,of_decide_eq_true good⟩

def gadget (v : Nat) : CNF Nat := table.relabel (localName v)
def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap gadget

theorem local_inj (v : Nat) : Function.Injective (localName v) :=
  fun _ _ h => Nat.add_left_cancel h

theorem home_inj : Function.Injective home := by
  intro u v h
  unfold home at h
  omega

theorem gadget_subset {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars) : gadget v ⊆ pad f :=
  fun _ hc => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,seen,hc⟩)

theorem gadget_names {v w : Nat} {r : Clause Nat} (hr : r ∈ gadget v)
    (hw : w ∈ support r) : ∃ k < 15,w = localName v k := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hw
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨k,table_range hq hk,rfl⟩

theorem gadget_clique {v j k : Nat} (hj : j < 15) (hk : k < 15) (different : j ≠ k) :
    ∃ r ∈ gadget v,localName v j ∈ support r ∧ localName v k ∈ support r := by
  obtain ⟨r,hr,left,right⟩ := table_clique hj hk different
  refine ⟨r.relabel (localName v),List.mem_map_of_mem hr,?_⟩
  rw [support_relabel]
  exact ⟨Finset.mem_image_of_mem _ left,Finset.mem_image_of_mem _ right⟩

private theorem home_names {f : CNF Nat} {w : Nat} {r : Clause Nat} (hr : r ∈ f.relabel home)
    (hw : w ∈ support r) : ∃ v ∈ f.distinctVars,w = home v := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hw
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨v,b⟩,hl,same⟩ := support_mem.mp hk
  change v = k at same
  subst v
  exact ⟨k,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,b,hl⟩),rfl⟩

theorem pad_names {f : CNF Nat} {w : Nat} (used : w ∈ (pad f).vars) :
    ∃ v ∈ f.distinctVars,∃ k < 15,w = localName v k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  have hs : w ∈ support r := support_mem.mpr ⟨(w,b),hl,rfl⟩
  rcases List.mem_append.mp hr with main | extra
  · obtain ⟨v,hv,rfl⟩ := home_names main hs
    exact ⟨v,hv,0,by decide,by simp [localName]⟩
  · obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp extra
    exact ⟨v,hv,gadget_names inside hs⟩

theorem private_row {f : CNF Nat} {r : Clause Nat} (used : r ∈ pad f)
    {v k : Nat} (first : 0 < k) (within : k < 15) (hit : localName v k ∈ support r) : r ∈ gadget v := by
  rcases List.mem_append.mp used with main | extra
  · obtain ⟨w,_,eq⟩ := home_names main hit
    unfold localName home at eq
    omega
  · obtain ⟨w,_,row⟩ := List.mem_flatMap.mp extra
    obtain ⟨j,hj,eq⟩ := gadget_names row hit
    have same : w = v := by unfold localName home at eq; omega
    exact same ▸ row

private theorem across (f : CNF Nat) (v : Nat) {r q : Clause Nat}
    (hr : r ∈ f.relabel home) (hq : q ∈ gadget v) : (support r ∩ support q).card ≤ 1 := by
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

theorem pad_linear {f : CNF Nat} (linear : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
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

def lift (a : Nat → Bool) (x : Nat) : Bool := if x % 16 = 0 then a (x / 16) else bit (x % 16)

private theorem lift_home (a : Nat → Bool) (v : Nat) : lift a (home v) = a v := by
  simp [lift,home,Nat.mul_comm]

private theorem lift_local (a : Nat → Bool) (v k : Nat) (positive : 0 < k) (small : k < 15) :
    lift a (localName v k) = bit k := by
  have hm : localName v k % 16 = k := by unfold localName home; omega
  simp [lift,hm,Nat.ne_of_gt positive]

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel] at model
    exact ⟨a ∘ home,model.1⟩
  · rintro ⟨a,model⟩
    refine ⟨lift a,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel]
    refine ⟨?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · have eq : lift a ∘ home = a := funext (lift_home a)
      rwa [eq]
    · intro r hr
      obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hr
      obtain ⟨c,fromTable,rfl⟩ := List.mem_map.mp inside
      obtain ⟨k,small,positive,hk⟩ := table_witness fromTable
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨(localName v k,bit k),
        List.mem_map_of_mem (f := Prod.map (localName v) id) hk,by simp [lift_local a v k positive small]⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier.Padding
