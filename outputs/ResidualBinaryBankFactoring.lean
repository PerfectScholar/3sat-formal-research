import ResidualBinaryBankHullNative
import ResidualIncidenceSaturatedNative

/-! Factor the branches through their strongest common binary consequences. -/
namespace CanonicalResidual.BinaryBankHull.Factoring

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 850000
set_option maxRecDepth 11000

abbrev Chart := List (CNF Nat × CNF Nat)
abbrev Output := CNF Nat × Banks

def widthOK (k : Nat) (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ k)

theorem width_exact (k : Nat) (f : CNF Nat) : widthOK k f = true ↔ ∀ r ∈ f,r.length ≤ k := by
  simp [widthOK,List.all_eq_true]

def consequences (pool f : CNF Nat) : CNF Nat := pool.filter fun r => JointPivot.implies (f,[r])

def table (pool : CNF Nat) (fs : Banks) : Chart := fs.map fun f => (f,consequences pool f)

def common (pool : CNF Nat) (ch : Chart) : CNF Nat :=
  pool.filter fun r => ch.all fun p => p.2.contains r

def unary (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length ≤ 1)

def passes (h : CNF Nat) (ch : Chart) : Bool :=
  ch.all fun p => JointPivot.implies (h ++ unary p.2,p.1)

def factor (fs : Banks) : Option Output :=
  if fs.all (widthOK 2) then
    let pool := catalogue fs
    let ch := table pool fs
    let h := common pool ch
    if passes h ch then some (h,ch.map fun p => unary p.2) else none
  else none

def CanFactor (fs : Banks) : Prop :=
  ∃ h : CNF Nat, (∀ r ∈ h,r.length ≤ 2) ∧ h.vars ⊆ names fs ∧
    ∀ f ∈ fs, ∃ us : CNF Nat, (∀ r ∈ us,r.length ≤ 1) ∧ us.vars ⊆ names fs ∧
      ∀ a : Nat → Bool, f.eval a = true ↔ (h ++ us).eval a = true

theorem common_eq_hull (fs : Banks) : common (catalogue fs) (table (catalogue fs) fs) = hull fs := by
  unfold common hull
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simp only [table,entails,List.all_map,List.all_eq_true,Function.comp_apply,consequences,List.contains_iff_mem,
    List.mem_filter,hr,true_and]

theorem common_dominates {fs : Banks} (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2)
    {h : CNF Nat} (thin : ∀ r ∈ h,r.length ≤ 2) (scope : h.vars ⊆ names fs)
    (forced : ∀ a : Nat → Bool, Models fs a → h.eval a = true) :
    h ⊆ hull fs := by
  intro r used
  apply List.mem_filter.mpr
  refine ⟨mem_catalogue.mpr ⟨thin r used,?_⟩,(entails_iff width r).mpr ?_⟩
  · intro l hl
    rcases l with ⟨v,b⟩
    exact scope (CNF.mem_vars.mpr ⟨r,used,b,hl⟩)
  · intro a model
    exact (CNF.eval_eq_true_iff ..).mp (forced a model) r used

private theorem branch_rows_sound {fs : Banks} {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2)
    {a : Nat → Bool} (model : f.eval a = true) :
    (unary (consequences (catalogue fs) f)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have entailed := (List.mem_filter.mp (List.mem_filter.mp used).1).2
  exact (CNF.eval_eq_true_iff ..).mp ((JointPivot.implies_spec f [r] thin).mp entailed a model)
    r List.mem_cons_self

private theorem unit_width (f : CNF Nat) : ∀ r ∈ unary f,r.length ≤ 1 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

private theorem unit_scope (fs : Banks) (f : CNF Nat) :
    (unary (consequences (catalogue fs) f)).vars ⊆ names fs := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  have inCatalogue := (List.mem_filter.mp (List.mem_filter.mp hr).1).1
  exact (mem_catalogue.mp inCatalogue).2 (v,b) hl

private theorem hull_scope (fs : Banks) : (hull fs).vars ⊆ names fs := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  exact (mem_catalogue.mp (List.mem_filter.mp hr).1).2 (v,b) hl

private theorem append_width {h u : CNF Nat} (thinH : ∀ r ∈ h,r.length ≤ 2)
    (thinU : ∀ r ∈ u,r.length ≤ 1) : ∀ r ∈ h++u,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with left | right
  · exact thinH r left
  · exact (thinU r right).trans (by decide)

theorem factoring_check {fs : Banks} (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    passes (hull fs) (table (catalogue fs) fs) = true ↔ CanFactor fs := by
  simp only [passes,table,List.all_map,List.all_eq_true]
  constructor
  · intro accepted
    refine ⟨hull fs,hull_width fs,hull_scope fs,?_⟩
    intro f used
    let us := unary (consequences (catalogue fs) f)
    refine ⟨us,unit_width _,unit_scope fs f,fun a => ?_⟩
    constructor
    · intro model
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨hull_forward width ⟨f,used,model⟩,branch_rows_sound (width f used) model⟩
    · exact (JointPivot.implies_spec _ _ (append_width (hull_width fs) (unit_width _))).mp
        (accepted f used) a
  · rintro ⟨h,thin,scope,meaning⟩ f used
    have entailsH (a : Nat → Bool) (model : Models fs a) : h.eval a = true := by
      obtain ⟨b,hb,sat⟩ := model
      obtain ⟨u,_,_,equiv⟩ := meaning b hb
      have both := (equiv a).mp sat
      rw [CNF.eval_append,Bool.and_eq_true] at both
      exact both.1
    have sub := common_dominates width thin scope entailsH
    obtain ⟨chosen,unit,vis,equiv⟩ := meaning f used
    have chosenRows : chosen ⊆ unary (consequences (catalogue fs) f) := by
      intro r hr
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_catalogue.mpr ⟨(unit r hr).trans (by decide),?_⟩,?_⟩,
        decide_eq_true (unit r hr)⟩
      · intro l hl
        rcases l with ⟨v,b⟩
        exact vis (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)
      · apply (JointPivot.implies_spec f [r] (width f used)).mpr
        intro a model
        have both := (equiv a).mp model
        rw [CNF.eval_append,Bool.and_eq_true] at both
        exact (CNF.eval_eq_true_iff ..).mpr fun row stored => by
          have same := List.mem_singleton.mp stored
          subst row
          exact (CNF.eval_eq_true_iff ..).mp both.2 r hr
    apply (JointPivot.implies_spec _ _ (append_width (hull_width fs) (unit_width _))).mpr
    intro a model
    rw [CNF.eval_append,Bool.and_eq_true] at model
    apply (equiv a).mpr
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model.1 r (sub hr)),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model.2 r (chosenRows hr))⟩

theorem factor_accepted {fs : Banks} (width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2) :
    (factor fs).isSome = true ↔ CanFactor fs := by
  have acceptable : fs.all (widthOK 2) = true :=
    List.all_eq_true.mpr fun h used => (width_exact 2 h).mpr (width h used)
  rw [factor,ite_eq_left acceptable]
  simp only [common_eq_hull]
  cases check : passes (hull fs) (table (catalogue fs) fs) <;>
    simp [check,← factoring_check width]

theorem factor_exact {fs : Banks} {out : Output} (found : factor fs = some out) :
    (∀ r ∈ out.1,r.length ≤ 2) ∧
    (∀ u ∈ out.2,∀ r ∈ u,r.length ≤ 1) ∧ out.2.length = fs.length ∧
    (∀ v ∈ out.1.vars,v ∈ names fs) ∧
    (∀ u ∈ out.2,u.vars ⊆ names fs) ∧
    ∀ a : Nat → Bool, Models fs a ↔ out.1.eval a = true ∧ Models out.2 a := by
  cases shape : fs.all (widthOK 2)
  · simp [factor,shape] at found
  · have width : ∀ f ∈ fs,∀ r ∈ f,r.length ≤ 2 :=
      fun f hf => (width_exact 2 f).mp (List.all_eq_true.mp shape f hf)
    have known := found
    rw [factor,ite_eq_left shape] at known
    simp only [common_eq_hull] at known
    cases checked : passes (hull fs) (table (catalogue fs) fs)
    · simp [checked] at known
    · simp only [checked,ite_true,Option.some.injEq] at known
      rw [← known]
      simp only [table,List.map_map,List.length_map]
      have unaryInfo {u : CNF Nat} (used : u ∈ fs.map (fun f => unary (consequences (catalogue fs) f))) :
          ∃ f ∈ fs, unary (consequences (catalogue fs) f) = u := List.mem_map.mp used
      refine ⟨hull_width fs,fun u hu => ?_,True.intro,fun _ h => hull_scope fs h,fun u hu => ?_,?_⟩
      · obtain ⟨f,_,rfl⟩ := unaryInfo hu
        exact unit_width _
      · obtain ⟨f,_,rfl⟩ := unaryInfo hu
        exact unit_scope fs f
      · intro a
        constructor
        · rintro ⟨f,hf,model⟩
          exact ⟨hull_forward width ⟨f,hf,model⟩,_,List.mem_map_of_mem (f := fun f => unary
            (consequences (catalogue fs) f)) hf,branch_rows_sound (width f hf) model⟩
        · rintro ⟨base,u,hu,model⟩
          obtain ⟨f,hf,rfl⟩ := unaryInfo hu
          simp only [passes,table,List.all_map,List.all_eq_true] at checked
          have valid := (JointPivot.implies_spec _ _
            (append_width (hull_width fs) (unit_width _))).mp (checked f hf)
          exact ⟨f,hf,valid a (by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨base,model⟩)⟩

end CanonicalResidual.BinaryBankHull.Factoring
