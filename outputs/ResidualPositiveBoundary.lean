import BinaryCoreBarrier
import ResidualScopeGuardPrivateNative

/-! Binary compilation of an explicit union of upward Boolean cubes. -/
namespace CanonicalResidual.PositiveBoundary

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (Fits PairTests MajorityClosed majority extendFromPairTests)
open SameScopeTrim (Names)

abbrev Packets := List Names

def names (fs : Packets) : Names := fs.flatten.dedup

def Holds (fs : Packets) (a : Nat → Bool) : Prop :=
  ∃ p ∈ fs, ∀ v ∈ p, a v = true

def corner (p : Names) (v : Nat) : Bool := p.contains v

def tri (x y z : Names) (v : Nat) : Bool :=
  majority (corner x v) (corner y v) (corner z v)

def covered (fs : Packets) (a : Nat → Bool) : Bool := fs.any fun p => p.all a

def closed (fs : Packets) : Bool :=
  fs.all fun x => fs.all fun y => fs.all fun z => covered fs (tri x y z)

def positiveRow (fs : Packets) (c : Clause Nat) : Bool :=
  c.all Prod.snd && fs.all fun p => c.any (fun l => p.contains l.1)

def hull (fs : Packets) : CNF Nat :=
  (BinaryCoreSummary.catalog (names fs)).filter (positiveRow fs)

def compile (fs : Packets) : Option (CNF Nat) :=
  if closed fs then some (hull fs) else none

set_option maxHeartbeats 1600000

theorem covered_exact (fs : Packets) (a : Nat → Bool) :
    covered fs a = true ↔ Holds fs a := by
  simp only [covered,Holds,List.any_eq_true,List.all_eq_true]

theorem closed_exact (fs : Packets) : closed fs = true ↔ MajorityClosed (Holds fs) := by
  simp only [closed,List.all_eq_true,covered_exact]
  constructor
  · intro test a b c qa qb qc
    obtain ⟨x,hx,ax⟩ := qa
    obtain ⟨y,hy,by_⟩ := qb
    obtain ⟨z,hz,cz⟩ := qc
    obtain ⟨p,hp,large⟩ := test x hx y hy z hz
    refine ⟨p,hp,?_⟩
    intro v inP
    have good := large v inP
    have fact (u w t l m n : Bool) (h : majority u w t = true)
        (l₁ : u = true → l = true) (m₁ : w = true → m = true) (n₁ : t = true → n = true) :
        majority l m n = true := by
      cases u <;> cases w <;> cases t <;> cases l <;> cases m <;> cases n <;>
        simp_all [majority]
    exact fact _ _ _ _ _ _ good
      (fun h => ax v (List.contains_iff_mem.mp h))
      (fun h => by_ v (List.contains_iff_mem.mp h))
      (fun h => cz v (List.contains_iff_mem.mp h))
  · intro yes x hx y hy z hz
    have supported {p : Names} (used : p ∈ fs) : Holds fs (corner p) :=
      ⟨p,used,fun _ hv => List.contains_iff_mem.mpr hv⟩
    exact yes _ _ _ (supported hx) (supported hy) (supported hz)

theorem hull_width (fs : Packets) : ∀ c ∈ hull fs,c.length ≤ 2 :=
  fun _ seen => ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp seen).1).1

theorem hull_scope (fs : Packets) : (hull fs).vars ⊆ names fs := by
  intro v live
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp live
  exact ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hc).1).2 (v,b) hb

theorem hull_sound {fs : Packets} {a : Nat → Bool} (model : Holds fs a) :
    (hull fs).eval a = true := by
  obtain ⟨p,hp,all⟩ := model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨pos,hits⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2
  obtain ⟨l,hl,uses⟩ := List.any_eq_true.mp (List.all_eq_true.mp hits p hp)
  have sign := List.all_eq_true.mp pos l hl
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(all _ (List.contains_iff_mem.mp uses)).trans sign.symm⟩

private theorem fits_mono {fs : Packets} {p : Names} (used : p ∈ fs) :
    p ⊆ names fs :=
  fun _ hv => List.mem_dedup.mpr (List.mem_flatten.mpr ⟨p,used,hv⟩)

theorem hull_exact {fs : Packets} (pass : closed fs = true) (a : Nat → Bool) :
    (hull fs).eval a = true ↔ Holds fs a := by
  refine ⟨fun sat => ?_,hull_sound⟩
  let targets := (names fs).map fun v => (v,a v)
  have facts {l : Literal Nat} (used : l ∈ targets) : l.1 ∈ names fs ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have tests : PairTests (Holds fs) targets := by
    intro check width sourced
    classical
    by_contra blocked
    let c : Clause Nat := (check.filter fun l => !l.2).map fun l => (l.1,true)
    have inCat : c ∈ BinaryCoreSummary.catalog (names fs) := by
      apply (BinaryCoreSummary.catalog_spec _ _).mpr
      refine ⟨by simpa [c] using (List.length_filter_le (fun l : Literal Nat => !l.2) check).trans width,?_⟩
      intro l used
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
      exact (facts (sourced _ (List.mem_filter.mp ht).1)).1
    have falseUnder : c.eval a = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
      obtain ⟨inCheck,negative⟩ := List.mem_filter.mp ht
      have bit := (facts (sourced _ inCheck)).2
      simp only [Bool.not_eq_true'] at negative
      exact Bool.false_ne_true (negative.symm.trans (bit.symm.trans value))
    have kept : positiveRow fs c = true := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
      · intro l hl
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
        rfl
      · intro p hp
        apply Bool.eq_true_of_not_eq_false
        intro denied
        have outside : ∀ l ∈ c, l.1 ∉ p := fun l hl hv =>
          List.any_eq_false.mp denied l hl (List.contains_iff_mem.mpr hv)
        let b (v : Nat) := a v || p.contains v
        apply blocked
        refine ⟨b,⟨p,hp,fun v hv => by simp [b,hv]⟩,?_⟩
        intro l hl
        have val := (facts (sourced l hl)).2
        cases bit : l.2
        · have avoid : l.1 ∉ p := outside (l.1,true) (List.mem_map_of_mem
            (List.mem_filter.mpr ⟨hl,by simp [bit]⟩))
          simp [b,val,bit,avoid]
        · simp [b,val,bit]
    have := (CNF.eval_eq_true_iff ..).mp sat c (List.mem_filter.mpr ⟨inCat,kept⟩)
    exact Bool.false_ne_true (falseUnder.symm.trans this)
  obtain ⟨b,⟨p,hp,all⟩,agrees⟩ := extendFromPairTests _ (closed_exact _ |>.mp pass) targets tests
  exact ⟨p,hp,fun v hv =>
    (agrees (v,a v) (List.mem_map_of_mem (fits_mono hp hv))).symm.trans (all v hv)⟩

theorem compile_exact {fs : Packets} {cnf : CNF Nat} (found : compile fs = some cnf) :
    (∀ c ∈ cnf,c.length ≤ 2) ∧ cnf.vars ⊆ names fs ∧
      ∀ a : Nat → Bool, cnf.eval a = true ↔ Holds fs a := by
  unfold compile at found
  split at found
  · rename_i pass
    obtain rfl := Option.some.inj found
    exact ⟨hull_width _,hull_scope _,hull_exact pass⟩
  · contradiction

theorem compile_domain (fs : Packets) : (compile fs).isSome = true ↔
    ∃ f : CNF Nat, (∀ c ∈ f,c.length ≤ 2) ∧ ∀ a : Nat → Bool, f.eval a = true ↔ Holds fs a := by
  constructor
  · intro can
    obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp can
    exact ⟨f,(compile_exact h).1,(compile_exact h).2.2⟩
  · rintro ⟨f,width,exactOn⟩
    have closed_ : MajorityClosed (Holds fs) := by
      intro a b c ha hb hc
      exact (exactOn _).mp (BinaryCoreSummary.widthTwo_majority f width _ _ _
        ((exactOn _).mpr ha) ((exactOn _).mpr hb) ((exactOn _).mpr hc))
    simp only [compile,(closed_exact fs).mpr closed_,ite_true,Option.isSome_some]

end CanonicalResidual.PositiveBoundary
