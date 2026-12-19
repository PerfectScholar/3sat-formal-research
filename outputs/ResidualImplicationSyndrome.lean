import ResidualParityMajorityCover
import Mathlib.Data.Finset.Max
import AffinePivotDefect

/-! A binary affine syndrome of rank k needs at most k generators of an implication-closed change. -/
namespace CanonicalResidual.ImplicationSyndrome

open ParityMajorityCover (BitField Vector)
open Module
open scoped BigOperators

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Implications (ι : Type) where
  path : ι → ι → Prop
  refl : ∀ i, path i i
  trans : ∀ {i j k}, path i j → path j k → path i k

def Closed (g : Implications ι) (M : Finset ι) : Prop :=
  ∀ v ∈ M, ∀ w, g.path v w → w ∈ M

noncomputable def cone (g : Implications ι) (i : ι) : Finset ι := by
  classical exact Finset.univ.filter (g.path i)

omit [DecidableEq ι] in
@[simp] theorem mem_cone {g : Implications ι} {i j : ι} : j ∈ cone g i ↔ g.path i j := by
  classical simp [cone]

noncomputable def closure (g : Implications ι) (s : Finset ι) : Finset ι := s.biUnion (cone g)

@[simp] theorem mem_closure {g : Implications ι} {s : Finset ι} {v : ι} :
    v ∈ closure g s ↔ ∃ u ∈ s, g.path u v := by simp [closure]

theorem closure_closed (g : Implications ι) (s : Finset ι) : Closed g (closure g s) := by
  intro v hv w h
  obtain ⟨u,hu,path⟩ := mem_closure.mp hv
  exact mem_closure.mpr ⟨u,hu,g.trans path h⟩

theorem closure_eq {g : Implications ι} {M : Finset ι} (closed : Closed g M) :
    closure g M = M := by
  ext v
  exact ⟨fun h => by
    obtain ⟨u,hu,reach⟩ := mem_closure.mp h
    exact closed u hu v reach,
    fun h => mem_closure.mpr ⟨v,h,g.refl v⟩⟩

def indicator (s : Finset ι) : Vector ι := fun i => if i ∈ s then 1 else 0

noncomputable def component (g : Implications ι) (u : ι) : Finset ι := by
  classical exact Finset.univ.filter (fun v => g.path u v ∧ g.path v u)

omit [DecidableEq ι] in
@[simp] theorem mem_component {g : Implications ι} {u v : ι} :
    v ∈ component g u ↔ g.path u v ∧ g.path v u := by
  classical simp [component]

private theorem minimal_generators {g : Implications ι} {M : Finset ι} (closed : Closed g M) :
    ∃ s ⊆ M, closure g s = M ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ g.path u v := by
  classical
  let choices := M.powerset.filter fun s => closure g s = M
  have existsOne : choices.Nonempty :=
    ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,closure_eq closed⟩⟩
  obtain ⟨s,hs,minimal⟩ := Finset.exists_min_image choices Finset.card existsOne
  obtain ⟨sub,gen⟩ := Finset.mem_filter.mp hs
  refine ⟨s,Finset.mem_powerset.mp sub,gen,?_⟩
  intro u hu v hv apart uv
  have still : closure g (s.erase v) = closure g s := by
    ext w
    simp only [mem_closure]
    constructor
    · rintro ⟨t,ht,tw⟩
      exact ⟨t,(Finset.mem_erase.mp ht).2,tw⟩
    · rintro ⟨t,ht,tw⟩
      by_cases tv : t = v
      · subst t
        exact ⟨u,Finset.mem_erase.mpr ⟨apart,hu⟩,g.trans uv tw⟩
      · exact ⟨t,Finset.mem_erase.mpr ⟨tv,ht⟩,tw⟩
  have fits : s.erase v ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp sub)),still.trans gen⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hv)) (minimal _ fits)

private theorem source {g : Implications ι} {s M : Finset ι}
    (gen : closure g s = M) (apart : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ g.path u v)
    {u x y : ι} (hu : u ∈ s) (hx : x ∈ M) (xy : g.path x y) (hy : y ∈ component g u) :
    x ∈ component g u := by
  obtain ⟨v,hv,vx⟩ := mem_closure.mp (gen.symm ▸ hx)
  have xu : g.path x u := g.trans xy (mem_component.mp hy).2
  have equal : v = u := by
    by_contra ne
    exact apart v hv u hu ne (g.trans vx xu)
  exact mem_component.mpr ⟨equal ▸ vx,xu⟩

omit [DecidableEq ι] in
private theorem different_components {g : Implications ι} {s : Finset ι}
    (apart : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ g.path u v)
    {u v x : ι} (hu : u ∈ s) (hv : v ∈ s) (ne : u ≠ v)
    (xu : x ∈ component g u) (xv : x ∈ component g v) : False :=
  apart u hu v hv ne (g.trans (mem_component.mp xu).1 (mem_component.mp xv).2)

private theorem short_minimum {g : Implications ι} {k : Nat}
    (observe : Vector ι →ₗ[BitField] Vector (Fin k)) (P : Finset ι → Prop)
    (down : ∀ {a b}, b ⊆ a → Closed g b → P a → P b)
    {M : Finset ι} (closed : Closed g M) (good : P M)
    (minimal : ∀ N ⊆ M, Closed g N → P N →
      observe (indicator N) = observe (indicator M) → M.card ≤ N.card) :
    ∃ s ⊆ M, closure g s = M ∧
      LinearIndependent BitField (fun u : ↥s => observe (indicator (component g u.val))) := by
  classical
  obtain ⟨s,sub,gen,apart⟩ := minimal_generators closed
  refine ⟨s,sub,gen,?_⟩
  let col (u : ↥s) := indicator (component g u.val)
  change LinearIndependent BitField (fun u : ↥s => observe (col u))
  by_contra dependent
  obtain ⟨coeff,kernel,u,active⟩ := Fintype.not_linearIndependent_iff.mp dependent
  let δ : Vector ι := ∑ j : ↥s, coeff j • col j
  have unseen : observe δ = 0 := by
    rw [show observe δ = ∑ j : ↥s, coeff j • observe (col j) from by
      simp only [δ,map_sum,map_smul]]
    exact kernel
  have value (v : ι) : δ v = ∑ j : ↥s, coeff j * indicator (component g j.val) v := by
    simp only [δ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
  have onComponent (j : ↥s) (v : ι) (hit : v ∈ component g j.val) : δ v = coeff j := by
    rw [value,Finset.sum_eq_single j]
    · simp [indicator,hit]
    · intro l _ other
      have outside : v ∉ component g l.val := fun ht =>
        different_components apart j.property l.property (fun h => other (Subtype.ext h.symm)) hit ht
      simp [indicator,outside]
    · simp
  have marked {v : ι} (h : δ v ≠ 0) : ∃ j : ↥s, v ∈ component g j.val ∧ coeff j ≠ 0 := by
    by_contra! no
    apply h
    rw [value]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hit : v ∈ component g j.val
    · rw [no j hit,zero_mul]
    · simp [indicator,hit]
  have stays {v : ι} (h : δ v ≠ 0) : v ∈ M := by
    obtain ⟨j,where',_⟩ := marked h
    exact closed _ (sub j.property) _ (mem_component.mp where').1
  let rest := M.filter fun v => δ v = 0
  have incl : rest ⊆ M := Finset.filter_subset _ _
  have stable : Closed g rest := by
    intro x hx y xy
    obtain ⟨inside,zero⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨closed _ inside _ xy,?_⟩
    by_contra nonzero
    obtain ⟨j,hy,nz⟩ := marked nonzero
    exact nz ((onComponent j x (source gen apart j.property inside xy hy)).symm.trans zero)
  have valueRest : indicator rest = indicator M - δ := by
    funext v
    change indicator rest v = indicator M v - δ v
    by_cases zero : δ v = 0
    · simp [indicator,rest,zero]
    · have one : δ v = 1 := (AffinePivotDefect.bit_cases _).resolve_left zero
      have inM := stays zero
      simp [indicator,rest,inM,one]
  have same : observe (indicator rest) = observe (indicator M) := by
    rw [valueRest,map_sub,unseen,sub_zero]
  have count := minimal rest incl stable (down incl stable good) same
  have strict : rest ⊂ M := by
    refine (Finset.ssubset_iff_subset_ne).mpr ⟨incl,?_⟩
    intro all
    have member : u.val ∈ rest := all.symm ▸ sub u.property
    have own : u.val ∈ component g u.val := mem_component.mpr ⟨g.refl _,g.refl _⟩
    exact active ((onComponent u u.val own).symm.trans (Finset.mem_filter.mp member).2)
  exact (Nat.not_le_of_lt (Finset.card_lt_card strict)) count

theorem independent_generators {g : Implications ι} {k : Nat}
    (observe : Vector ι →ₗ[BitField] Vector (Fin k)) (P : Finset ι → Prop)
    (down : ∀ {a b}, b ⊆ a → Closed g b → P a → P b)
    {M : Finset ι} (closed : Closed g M) (good : P M) :
    ∃ seeds ⊆ M, seeds.card ≤ k ∧
      closure g seeds ⊆ M ∧ P (closure g seeds) ∧
      observe (indicator (closure g seeds)) = observe (indicator M) ∧
      LinearIndependent BitField (fun u : ↥seeds => observe (indicator (component g u.val))) := by
  classical
  let choices := M.powerset.filter fun s => Closed g s ∧ P s ∧
    observe (indicator s) = observe (indicator M)
  have existsOne : choices.Nonempty :=
    ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,closed,good,rfl⟩⟩
  obtain ⟨N,ok,minimal⟩ := Finset.exists_min_image choices Finset.card existsOne
  obtain ⟨sub,stable,live,same⟩ := Finset.mem_filter.mp ok
  have incl := Finset.mem_powerset.mp sub
  have least (t) (ht : t ⊆ N) (tc : Closed g t) (lt : P t)
      (sig : observe (indicator t) = observe (indicator N)) : N.card ≤ t.card :=
    minimal t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans incl),tc,lt,sig.trans same⟩)
  obtain ⟨s,small,gen,indep⟩ := short_minimum observe P down stable live least
  have cap := indep.fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at cap
  exact ⟨s,small.trans incl,cap,gen.symm ▸ incl,gen.symm ▸ live,by rw [gen,same],indep⟩

theorem few_generators_in {g : Implications ι} {k : Nat}
    (observe : Vector ι →ₗ[BitField] Vector (Fin k)) (P : Finset ι → Prop)
    (down : ∀ {a b}, b ⊆ a → Closed g b → P a → P b)
    (seen : Finset ι) (ignores : ∀ t : Finset ι, (∀ u ∈ t, u ∉ seen) → observe (indicator t) = 0)
    {M : Finset ι} (closed : Closed g M) (good : P M) :
    ∃ seeds ⊆ seen, seeds.card ≤ k ∧ closure g seeds ⊆ M ∧ P (closure g seeds) ∧
      observe (indicator (closure g seeds)) = observe (indicator M) := by
  classical
  obtain ⟨s,_,cap,inside,live,same,indep⟩ := independent_generators observe P down closed good
  have visible (u : ↥s) : ∃ v ∈ component g u.val, v ∈ seen := by
    by_contra! missing
    exact (LinearIndependent.ne_zero u indep) (ignores _ missing)
  choose chooseV linked known using visible
  let target := Finset.univ.image chooseV
  have scope : target ⊆ seen := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    exact known u
  have count : target.card ≤ s.card := by
    have h := Finset.card_image_le (s := (Finset.univ : Finset ↥s)) (f := chooseV)
    rw [Finset.card_univ] at h
    exact h.trans_eq (Fintype.card_coe _)
  have sameClosure : closure g target = closure g s := by
    ext v
    simp only [mem_closure]
    constructor
    · rintro ⟨t,ht,path⟩
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.val,u.property,g.trans (mem_component.mp (linked u)).1 path⟩
    · rintro ⟨u,hu,path⟩
      let j : ↥s := ⟨u,hu⟩
      exact ⟨chooseV j,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩,
        g.trans (mem_component.mp (linked j)).2 path⟩
  exact ⟨target,scope,count.trans cap,sameClosure.symm ▸ inside,sameClosure.symm ▸ live,
    by rw [sameClosure,same]⟩

theorem few_generators {g : Implications ι} {k : Nat}
    (observe : Vector ι →ₗ[BitField] Vector (Fin k)) (P : Finset ι → Prop)
    (down : ∀ {a b}, b ⊆ a → Closed g b → P a → P b)
    {M : Finset ι} (closed : Closed g M) (good : P M) :
    ∃ seeds ⊆ M, seeds.card ≤ k ∧
      closure g seeds ⊆ M ∧ P (closure g seeds) ∧
      observe (indicator (closure g seeds)) = observe (indicator M) := by
  obtain ⟨s,scope,cap,inside,live,same,_⟩ := independent_generators observe P down closed good
  exact ⟨s,scope,cap,inside,live,same⟩

end CanonicalResidual.ImplicationSyndrome
