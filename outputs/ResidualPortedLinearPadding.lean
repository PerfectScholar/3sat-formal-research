import ResidualDenseLinearPadding
import ResidualUniformAutarkyTwist

/-! A linearly supported template can be attached at every source variable. -/
namespace CanonicalResidual.PortedLinearPadding

open Cslib.Logic.PL Finset DistinctSupports
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding

def home (stride v : Nat) : Nat := stride * v
def address (stride v k : Nat) : Nat := home stride v + k
def block (stride : Nat) (t : CNF Nat) (v : Nat) : CNF Nat := t.relabel (address stride v)

def pad (stride : Nat) (t f : CNF Nat) : CNF Nat :=
  f.relabel (home stride) ++ f.distinctVars.flatMap (block stride t)

structure Template (stride : Nat) (table : CNF Nat) : Prop where
  positive : 0 < stride
  linear : HornPair.LinearThree table
  root : 0 ∈ table.vars
  range : ∀ k ∈ table.vars, k < stride
  dense : CNFPinHall.Dense table
  signs : UniformAutarky.MonochromaticOccurrences table

theorem decode {stride : Nat} (positive : 0 < stride) (v : Nat) {k : Nat} (small : k < stride) :
    address stride v k / stride = v ∧ address stride v k % stride = k := by
  simp [address,home,Nat.mul_add_div positive,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]

theorem address_eq {stride v w j k : Nat} (positive : 0 < stride) (hj : j < stride) (hk : k < stride)
    (same : address stride v j = address stride w k) : v = w ∧ j = k := by
  have l := decode positive v hj
  rw [same] at l
  have r := decode positive w hk
  exact ⟨l.1.symm.trans r.1,l.2.symm.trans r.2⟩

theorem home_eq {stride v : Nat} : home stride v = address stride v 0 := by simp [address]

private theorem home_inj {stride : Nat} (positive : 0 < stride) : Function.Injective (home stride) := by
  intro v w same
  rw [home_eq,home_eq] at same
  exact (address_eq positive positive positive same).1

private theorem address_inj (stride v : Nat) : Function.Injective (address stride v) :=
  fun _ _ h => Nat.add_left_cancel h

private theorem occurs {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {l : Literal Nat}
    (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

theorem block_mem {stride : Nat} {t f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars)
    {r : Clause Nat} (hr : r ∈ t) : r.relabel (address stride v) ∈ pad stride t f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩)

theorem block_var {stride : Nat} {t f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars)
    {k : Nat} (hk : k ∈ t.vars) : address stride v k ∈ (pad stride t f).vars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hk
  exact CNF.mem_vars.mpr ⟨_,block_mem hv hr,b,List.mem_map_of_mem (f := Prod.map (address stride v) id) hl⟩

private theorem core_name {stride : Nat} {f : CNF Nat} {v : Nat} {r : Clause Nat}
    (hr : r ∈ f.relabel (home stride)) (hv : v ∈ support r) :
    ∃ w ∈ f.distinctVars, v = home stride w := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hw
  exact ⟨l.1,CNF.mem_distinctVars.mpr (occurs hq hl),rfl⟩

private theorem block_name {stride root : Nat} {t : CNF Nat} {v : Nat} {r : Clause Nat}
    (hr : r ∈ block stride t root) (hv : v ∈ support r) :
    ∃ k ∈ t.vars, v = address stride root k := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hv
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hk
  exact ⟨l.1,occurs hq hl,rfl⟩

theorem var_origin {stride : Nat} {t f : CNF Nat} (shape : Template stride t) {v : Nat}
    (hv : v ∈ (pad stride t f).vars) :
    ∃ w ∈ f.distinctVars, ∃ k ∈ t.vars, v = address stride w k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  have hit : v ∈ support r := support_mem.mpr ⟨(v,b),hl,rfl⟩
  rcases List.mem_append.mp hr with old | extra
  · obtain ⟨w,hw,eq⟩ := core_name old hit
    exact ⟨w,hw,0,shape.root,eq.trans home_eq⟩
  · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp extra
    exact ⟨w,hw,block_name used hit⟩

theorem private_owner {stride : Nat} {t f : CNF Nat} (shape : Template stride t)
    {v k : Nat} (hk : k ∈ t.vars) (nonzero : k ≠ 0) {r : Clause Nat} (hr : r ∈ pad stride t f)
    {b : Bool} (hit : (address stride v k,b) ∈ r) :
    ∃ q ∈ t, r = q.relabel (address stride v) := by
  have present : address stride v k ∈ support r := support_mem.mpr ⟨_,hit,rfl⟩
  rcases List.mem_append.mp hr with old | extra
  · obtain ⟨w,_,same⟩ := core_name old present
    rw [home_eq] at same
    exact (nonzero (address_eq shape.positive (shape.range k hk) shape.positive same).2).elim
  · obtain ⟨w,_,used⟩ := List.mem_flatMap.mp extra
    obtain ⟨j,hj,same⟩ := block_name used present
    obtain rfl := (address_eq shape.positive (shape.range k hk) (shape.range j hj) same).1
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp used
    exact ⟨q,hq,eq.symm⟩

theorem linear {stride : Nat} {t f : CNF Nat} (shape : Template stride t)
    (source : HornPair.LinearThree f) : HornPair.LinearThree (pad stride t f) := by
  have core := relabel_linear source (home_inj shape.positive)
  have attached (v : Nat) : HornPair.LinearThree (block stride t v) :=
    relabel_linear shape.linear (address_inj stride v)
  have cross {r q : Clause Nat} (hr : r ∈ f.relabel (home stride)) {v : Nat}
      (hq : q ∈ block stride t v) : (support r ∩ support q).card ≤ 1 := by
    have sub : support r ∩ support q ⊆ {home stride v} := by
      intro w hw
      obtain ⟨u,_,left⟩ := core_name hr (Finset.mem_inter.mp hw).1
      obtain ⟨k,hk,right⟩ := block_name hq (Finset.mem_inter.mp hw).2
      rw [home_eq] at left
      have same := (address_eq shape.positive shape.positive (shape.range k hk) (left.symm.trans right)).1
      exact Finset.mem_singleton.mpr (by simpa only [same,← home_eq] using left)
    simpa using Finset.card_le_card sub
  have separated {r q : Clause Nat} {u v : Nat} (ne : u ≠ v) (hr : r ∈ block stride t u)
      (hq : q ∈ block stride t v) : (support r ∩ support q).card ≤ 1 := by
    have empty : support r ∩ support q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨j,hj,left⟩ := block_name hr (Finset.mem_inter.mp hw).1
      obtain ⟨k,hk,right⟩ := block_name hq (Finset.mem_inter.mp hw).2
      exact ne (address_eq shape.positive (shape.range j hj) (shape.range k hk) (left.symm.trans right)).1
    simp [empty]
  refine ⟨?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact core.1 r hr
    · obtain ⟨v,_,used⟩ := List.mem_flatMap.mp hr
      exact (attached v).1 r used
  · intro r hr q hq ne
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hq with hq | hq
    · exact core.2 r hr q hq ne
    · obtain ⟨_,_,used⟩ := List.mem_flatMap.mp hq
      exact cross hr used
    · obtain ⟨_,_,used⟩ := List.mem_flatMap.mp hr
      rw [Finset.inter_comm]
      exact cross hq used
    · obtain ⟨u,_,used⟩ := List.mem_flatMap.mp hr
      obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp hq
      by_cases eq : u = v
      · subst v
        exact (attached u).2 r used q seen ne
      · exact separated eq used seen

private theorem clause_inj {name : Nat → Nat} (inj : Function.Injective name) :
    Function.Injective (Clause.relabel name) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,b⟩ ⟨y,c⟩ eq
  change (name x,b) = (name y,c) at eq
  obtain ⟨label,sign⟩ := Prod.mk.inj eq
  exact Prod.ext (inj label) sign

theorem dense {stride : Nat} {t : CNF Nat} (shape : Template stride t) (f : CNF Nat) :
    CNFPinHall.Dense (pad stride t f) := by
  intro w hw
  obtain ⟨v,hv,k,hk,rfl⟩ := var_origin shape hw
  let localRows := t.toFinset.filter fun q => k ∈ support q
  have sub : (localRows.image (Clause.relabel (address stride v))) ⊆
      (pad stride t f).toFinset.filter (fun q => address stride v k ∈ support q) := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨used,hit⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (block_mem hv (List.mem_toFinset.mp used)),?_⟩
    rw [support_relabel]
    exact Finset.mem_image.mpr ⟨k,hit,rfl⟩
  have sizes := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (clause_inj (address_inj stride v))] at sizes
  exact (shape.dense k hk).trans sizes

theorem signs {stride : Nat} {t : CNF Nat} (shape : Template stride t) (f : CNF Nat) :
    UniformAutarky.MonochromaticOccurrences (pad stride t f) := by
  intro w hw b
  obtain ⟨v,hv,k,hk,rfl⟩ := var_origin shape hw
  obtain ⟨r,hr,hl,mono⟩ := shape.signs k hk b
  refine ⟨r.relabel (address stride v),block_mem hv hr,List.mem_map_of_mem (f := Prod.map _ id) hl,?_⟩
  intro l used
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp used
  exact mono m hm

theorem pointwise {stride : Nat} {t : CNF Nat} (shape : Template stride t)
    (model : Bool → Nat → Bool) (root : ∀ b, model b 0 = b) (valid : ∀ b, t.eval (model b) = true)
    (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool, w ∘ home stride = a ∧ (pad stride t f).eval w = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨w,eq,ok⟩
    have source : (f.relabel (home stride)).eval w = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp ok r (List.mem_append_left _ hr)
    rwa [CNF.eval_relabel,eq] at source
  · intro ok
    let w (x : Nat) := model (a (x / stride)) (x % stride)
    have on (v : Nat) {k : Nat} (hk : k < stride) : w (address stride v k) = model (a v) k := by
      obtain ⟨quo,rem⟩ := decode shape.positive v hk
      simp [w,quo,rem]
    have eq : w ∘ home stride = a := funext fun v => (by rw [Function.comp_apply,home_eq,on v shape.positive,root])
    refine ⟨w,eq,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with main | extra
    · have yes : (f.relabel (home stride)).eval w = true := by rwa [CNF.eval_relabel,eq]
      exact (CNF.eval_eq_true_iff ..).mp yes r main
    · obtain ⟨v,_,used⟩ := List.mem_flatMap.mp extra
      have yes : (block stride t v).eval w = true := by
        rw [block,CNF.eval_relabel]
        have same : t.eval (w ∘ address stride v) = t.eval (model (a v)) :=
          CNF.eval_congr (fun k hk => on v (shape.range k hk))
        exact same.trans (valid (a v))
      exact (CNF.eval_eq_true_iff ..).mp yes r used

end CanonicalResidual.PortedLinearPadding
