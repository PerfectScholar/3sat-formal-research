import ResidualBalancedComponents
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Bounds

/-! Test a whole boundary on the clause supports before enumerating assignments. -/
namespace CanonicalResidual.BatchSeparators

open Finset Cslib.Logic.PL Separator

def shadow (f : Key) (D : Finset Nat) : Key :=
  f.image fun c => c.filter fun l => l.1 ∉ D

theorem shadow_union (f g : Key) (D : Finset Nat) :
    shadow (f ∪ g) D = shadow f D ∪ shadow g D :=
  Finset.image_union _ _

theorem shadow_extend (f : Key) {D E : Finset Nat} (sub : D ⊆ E) :
    shadow (shadow f D) E = shadow f E := by
  unfold shadow
  rw [Finset.image_image]
  congr 1
  funext r
  ext l
  simp only [Function.comp_apply,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun used => h.2 (sub used)⟩,h.2⟩⟩

theorem vars_shadow (f : Key) (D : Finset Nat) : vars (shadow f D) = vars f \ D := by
  ext v
  constructor
  · intro used
    obtain ⟨row,known,s,literal⟩ := mem_vars.mp used
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp known
    obtain ⟨old,away⟩ := Finset.mem_filter.mp literal
    exact Finset.mem_sdiff.mpr ⟨mem_vars.mpr ⟨r,hr,s,old⟩,away⟩
  · intro used
    obtain ⟨old,away⟩ := Finset.mem_sdiff.mp used
    obtain ⟨r,hr,s,literal⟩ := mem_vars.mp old
    exact mem_vars.mpr ⟨_,Finset.mem_image.mpr ⟨r,hr,rfl⟩,s,Finset.mem_filter.mpr ⟨literal,away⟩⟩

def plan (D bits : Finset Nat) : Row :=
  D.image fun v => (v, decide (v ∈ bits))

theorem names_plan (D bits : Finset Nat) : Obligation.names (plan D bits) = D := by
  unfold Obligation.names plan
  rw [Finset.image_image]
  exact Finset.image_id

theorem plan_consistent (D bits : Finset Nat) : ¬ Tautological (plan D bits) := by
  rintro ⟨⟨v,s⟩,first,last⟩
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp first
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp last
  obtain ⟨rfl,firstBit⟩ := Prod.mk.inj ha
  obtain ⟨rfl,lastBit⟩ := Prod.mk.inj hb
  rw [firstBit] at lastBit
  cases s <;> contradiction

def residual (f : Key) (D bits : Finset Nat) : Key :=
  Phase.restrictPlan f (plan D bits)

theorem residual_mono {f g : Key} (sub : f ⊆ g) (D bits : Finset Nat) :
    residual f D bits ⊆ residual g D bits := by
  intro r found
  obtain ⟨row,seen,disj,eq⟩ := Phase.mem_restrictPlan.mp found
  exact Phase.mem_restrictPlan.mpr ⟨row,sub seen,disj,eq⟩

theorem residual_keeps {f : Key} {D bits : Finset Nat} {r : Row} (seen : r ∈ f)
    (away : ∀ l ∈ r, l.1 ∉ D) : r ∈ residual f D bits := by
  apply Phase.mem_restrictPlan.mpr
  refine ⟨r,seen,Finset.disjoint_left.mpr ?_,?_⟩
  · intro l old placed
    exact away l old (names_plan D bits ▸ Obligation.mem_names.mpr ⟨l.2,placed⟩)
  · rw [names_plan]
    exact Finset.filter_true_of_mem away

theorem residual_single (f : Key) (v : Nat) (b : Bool) :
    residual f {v} (if b then {v} else ∅) = restrict f v b := by
  have p : plan {v} (if b then {v} else ∅) = {(v,b)} := by cases b <;> simp [plan]
  unfold residual
  rw [p]
  ext r
  rw [Phase.mem_restrictPlan,mem_restrict]
  simp [Obligation.names,Finset.disjoint_singleton_right]

theorem residual_subset_shadow (f : Key) (D bits : Finset Nat) : residual f D bits ⊆ shadow f D := by
  intro r present
  obtain ⟨c,hc,_,eq⟩ := Phase.mem_restrictPlan.mp present
  exact Finset.mem_image.mpr ⟨c,hc,by simpa only [names_plan] using eq⟩

theorem vars_residual (f : Key) (D bits : Finset Nat) : vars (residual f D bits) ⊆ vars f \ D := by
  simpa only [residual,names_plan] using Phase.vars_restrictPlan f (plan D bits)

theorem sat_iff_assignments (f : Key) (D : Finset Nat) :
    Sat f ↔ ∃ bits ∈ D.powerset, Sat (residual f D bits) := by
  constructor
  · rintro ⟨a,model⟩
    let bits := D.filter fun v => a v = true
    have unchanged : Obligation.overwrite (plan D bits) a = a := by
      funext v
      by_cases used : v ∈ D
      · have lit : (v,a v) ∈ plan D bits := by
          apply Finset.mem_image.mpr
          refine ⟨v,used,Prod.ext rfl ?_⟩
          simp [bits,used]
        exact Obligation.overwrite_lit (plan_consistent D bits) lit a
      · simp [Obligation.overwrite,names_plan,used]
    exact ⟨bits,Finset.mem_powerset.mpr (Finset.filter_subset _ _),a,
      (Phase.holds_restrictPlan _ _ _ (plan_consistent D bits)).mpr (unchanged.symm ▸ model)⟩
  · rintro ⟨bits,_,a,model⟩
    exact ⟨_,(Phase.holds_restrictPlan _ _ _ (plan_consistent D bits)).mp model⟩

theorem active_mono {f g : Key} (sub : f ⊆ g) : vars f ⊆ vars g := by
  intro v used
  obtain ⟨r,found,s,lit⟩ := mem_vars.mp used
  exact mem_vars.mpr ⟨r,sub found,s,lit⟩

theorem component_mono {f g : Key} (sub : f ⊆ g) {v : Nat} (used : v ∈ vars f) :
    component f ∅ v ⊆ component g ∅ v := by
  apply component_least _ (component_seed g ∅ v)
  intro w hw
  obtain ⟨r,inPart,s,lit⟩ := mem_vars.mp hw
  obtain ⟨original,p,hp,inside⟩ := mem_touched.mp inPart
  exact Components.closed_at (active_mono sub used)
    (mem_vars.mpr ⟨r,mem_touched.mpr ⟨sub original,p,hp,inside⟩,s,lit⟩)

def Balanced (f : Key) (D : Finset Nat) : Prop :=
  ∀ S ∈ Components.blocks (shadow f D), 2*S.card ≤ (vars f).card

instance (f : Key) (D : Finset Nat) : Decidable (Balanced f D) := by
  unfold Balanced
  infer_instance

theorem child_half {f : Key} {D bits S : Finset Nat} (valid : Balanced f D)
    (listed : S ∈ Components.blocks (residual f D bits)) : 2*S.card ≤ (vars f).card := by
  obtain ⟨v,used,rfl⟩ := Finset.mem_image.mp listed
  have sub := residual_subset_shadow f D bits
  have parent : component (shadow f D) ∅ v ∈ Components.blocks (shadow f D) :=
    Finset.mem_image.mpr ⟨v,active_mono sub used,rfl⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card (component_mono sub used))).trans (valid _ parent)

def candidates (f : Key) (k : Nat) : List (Finset Nat) :=
  let names := (vars f).sort (· ≤ ·)
  (List.range k).flatMap fun i => (names.sublistsLen (i+1)).map List.toFinset

theorem candidate_spec {f : Key} {k : Nat} {D : Finset Nat} :
    D ∈ candidates f k ↔ D ⊆ vars f ∧ 0 < D.card ∧ D.card ≤ k := by
  constructor
  · intro found
    obtain ⟨i,ik,used⟩ := List.mem_flatMap.mp found
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    obtain ⟨part,len⟩ := List.mem_sublistsLen.mp hs
    have size := List.toFinset_card_of_nodup (part.nodup (Finset.sort_nodup _ _))
    exact ⟨fun v hv => (Finset.mem_sort _).mp (part.subset (List.mem_toFinset.mp hv)),
      by rw [size,len]; omega,by rw [size,len]; have := List.mem_range.mp ik; omega⟩
  · rintro ⟨sub,pos,limit⟩
    let names := (vars f).sort (· ≤ ·)
    let chosen := names.filter fun v => decide (v ∈ D)
    have same : chosen.toFinset = D := by
      ext v
      simp only [chosen,names,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    have part : List.Sublist chosen names := List.filter_sublist
    have size : chosen.length = D.card := (List.toFinset_card_of_nodup
      (part.nodup (Finset.sort_nodup _ _))).symm.trans (congrArg Finset.card same)
    have eq : chosen.length = (D.card-1)+1 := by omega
    exact List.mem_flatMap.mpr ⟨D.card-1,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨chosen,List.mem_sublistsLen.mpr ⟨part,eq⟩,same⟩⟩

theorem candidate_budget (f : Key) (k : Nat) :
    (candidates f k).length ≤ k*((vars f).card+1)^k := by
  simp only [candidates,List.length_flatMap,List.length_map,List.length_sublistsLen,Finset.length_sort]
  have bound (i : Nat) (used : i ∈ List.range k) :
      (vars f).card.choose (i+1) ≤ ((vars f).card+1)^k := by
    refine (Nat.choose_le_sub_pow _ _).trans ?_
    exact (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
      (Nat.pow_le_pow_right (by omega) (List.mem_range.mp used))
  simpa only [List.length_map,List.length_range,nsmul_eq_mul,Nat.cast_id] using
    List.sum_le_length_nsmul ((List.range k).map fun i => (vars f).card.choose (i+1))
      (((vars f).card+1)^k) (by intro a h; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact bound i hi)

def choose (f : Key) (k : Nat) : Option (Finset Nat) :=
  (candidates f k).find? fun D => decide (Balanced f D)

theorem choose_spec {f : Key} {k : Nat} {D : Finset Nat} (picked : choose f k = some D) :
    (D ⊆ vars f ∧ 0 < D.card ∧ D.card ≤ k) ∧ Balanced f D :=
  ⟨candidate_spec.mp (List.mem_of_find?_eq_some picked),
    of_decide_eq_true (List.find?_some (p := fun D => decide (Balanced f D)) picked)⟩

theorem choose_exists {f : Key} {D : Finset Nat} {k : Nat}
    (active : D ⊆ vars f) (pos : 0 < D.card) (small : D.card ≤ k) (valid : Balanced f D) :
    (choose f k).isSome := by
  cases status : choose f k with
  | none =>
    have denied := (List.find?_eq_none.mp status) D (candidate_spec.mpr ⟨active,pos,small⟩)
    simp [valid] at denied
  | some => rfl

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.sat_iff_assignments
#print axioms CanonicalResidual.BatchSeparators.child_half
#print axioms CanonicalResidual.BatchSeparators.candidate_budget
