import ResidualSignedAttachments
import ResidualBinaryInterfaceConnectivity
import ResidualUniformAutarkyTwist

/-! Complete pair incidence can coexist with duplicate-free ternary constraints. -/
namespace CanonicalResidual.DenseCore

open Cslib.Logic.PL DistinctSupports
open SignedAttachments (attach address sourceName)
open SignedPropagationSubstitution (signedValue)

def shift (v : Nat) : Nat := v+1

def flip (v : Nat) : Bool := decide (v%6 = 0)

def pairSign (u v : Nat) : Bool :=
  !(decide (u/6 = v/6) && (flip u || flip v))

def link (u v : Nat) : Clause Nat :=
  [(0,pairSign u v),(shift (min u v),pairSign u v),(shift (max u v),pairSign u v)]

def core (f : CNF Nat) : CNF Nat := (PolarityChange.formula flip (attach f)).relabel shift

def links (ns : List Nat) : CNF Nat :=
  ns.flatMap fun u => (ns.filter fun v => decide (u < v)).map (link u)

def complete (f : CNF Nat) : CNF Nat :=
  (core f ++ links (attach f).distinctVars).dedup

def HasTwoRoots (f : CNF Nat) : Prop := ∃ u ∈ f.distinctVars, ∃ v ∈ f.distinctVars, u ≠ v

theorem shift_injective : Function.Injective shift := by
  intro u v h
  unfold shift at h
  omega

@[simp] theorem shift_ne_zero (v : Nat) : shift v ≠ 0 := by unfold shift; omega

@[simp] theorem address_div (v : Nat) (i : Fin 6) : address v i / 6 = v := by
  have within := i.isLt
  unfold address
  omega

theorem pairSign_comm (u v : Nat) : pairSign u v = pairSign v u := by
  simp [pairSign,eq_comm,Bool.or_comm]

theorem link_comm (u v : Nat) : link u v = link v u := by
  simp only [link,pairSign_comm u v,min_comm u v,max_comm u v]

theorem link_support (u v : Nat) : support (link u v) = {0,shift u,shift v} := by
  by_cases h : u ≤ v
  · simp [link,support_triple,min_eq_left h,max_eq_right h]
  · have ge : v ≤ u := by omega
    simp [link,support_triple,min_eq_right ge,max_eq_left ge,Finset.pair_comm]

theorem mem_link {u v w : Nat} {b : Bool} :
    (w,b) ∈ link u v ↔ b = pairSign u v ∧ (w = 0 ∨ w = shift u ∨ w = shift v) := by
  by_cases h : u ≤ v
  · simp [link,min_eq_left h,max_eq_right h]
    tauto
  · have ge : v ≤ u := by omega
    simp [link,min_eq_right ge,max_eq_left ge]
    tauto

theorem link_used {f : CNF Nat} {u v : Nat} (hu : u ∈ (attach f).vars)
    (hv : v ∈ (attach f).vars) (apart : u ≠ v) : link u v ∈ complete f := by
  have ordered (a b : Nat) (ha : a ∈ (attach f).vars) (hb : b ∈ (attach f).vars)
      (lt : a < b) : link a b ∈ complete f := by
    apply List.mem_dedup.mpr
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a,CNF.mem_distinctVars.mpr ha,List.mem_map_of_mem ?_⟩
    exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr hb,decide_eq_true lt⟩
  rcases lt_or_gt_of_ne apart with h | h
  · exact ordered u v hu hv h
  · rw [link_comm]
    exact ordered v u hv hu h

theorem core_used {f : CNF Nat} {r : Clause Nat} (hr : r ∈ core f) : r ∈ complete f :=
  List.mem_dedup.mpr (List.mem_append_left _ hr)

theorem row_cases {f : CNF Nat} {r : Clause Nat} (hr : r ∈ complete f) :
    r ∈ core f ∨ ∃ u ∈ (attach f).vars, ∃ v ∈ (attach f).vars, u < v ∧ r = link u v := by
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with old | fresh
  · exact Or.inl old
  · obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp fresh
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rest
    obtain ⟨vActive,lt⟩ := List.mem_filter.mp hv
    exact Or.inr ⟨u,CNF.mem_distinctVars.mp hu,v,CNF.mem_distinctVars.mp vActive,
      of_decide_eq_true lt,rfl⟩

theorem core_vars (f : CNF Nat) : (core f).vars = (attach f).vars.map shift := by
  rw [core,CNF.vars_relabel,PolarityChange.vars_formula]

theorem shift_occurs {f : CNF Nat} {u : Nat} (hu : u ∈ (attach f).vars) :
    shift u ∈ (complete f).vars := by
  have member : shift u ∈ (core f).vars := by rw [core_vars]; exact List.mem_map_of_mem hu
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp member
  exact CNF.mem_vars.mpr ⟨r,core_used hr,b,lit⟩

theorem variable_cases {f : CNF Nat} {w : Nat} (hw : w ∈ (complete f).vars) :
    w = 0 ∨ ∃ u ∈ (attach f).vars, w = shift u := by
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hw
  rcases row_cases hr with old | ⟨u,hu,v,hv,_,rfl⟩
  · have live : w ∈ (core f).vars := CNF.mem_vars.mpr ⟨r,old,b,used⟩
    rw [core_vars] at live
    obtain ⟨u,hu,same⟩ := List.mem_map.mp live
    exact Or.inr ⟨u,hu,same.symm⟩
  · rcases (mem_link.mp used).2 with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨u,hu,h⟩
    · exact Or.inr ⟨v,hv,h⟩

private theorem core_avoids_zero {f : CNF Nat} {r : Clause Nat} (hr : r ∈ core f) :
    0 ∉ support r := by
  intro has
  obtain ⟨l,hl,eq⟩ := support_mem.mp has
  have live : l.1 ∈ (core f).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩
  rw [core_vars] at live
  obtain ⟨u,_,hu⟩ := List.mem_map.mp live
  exact shift_ne_zero u (hu.trans eq)

private theorem link_three {u v : Nat} (h : u < v) :
    (link u v).length = 3 ∧ (support (link u v)).card = 3 := by
  refine ⟨rfl,?_⟩
  rw [link_support,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  · have apart : shift u ≠ shift v := fun eq => (Nat.ne_of_lt h) (shift_injective eq)
    simp [apart]
  · simp [Ne.symm (shift_ne_zero u),Ne.symm (shift_ne_zero v)]

private theorem link_support_injective {u v a b : Nat} (old : u < v) (new : a < b)
    (same : support (link u v) = support (link a b)) : u = a ∧ v = b := by
  rw [link_support,link_support] at same
  have uIn : shift u ∈ ({0,shift a,shift b} : Finset Nat) := same ▸ (by simp)
  have vIn : shift v ∈ ({0,shift a,shift b} : Finset Nat) := same ▸ (by simp)
  simp [shift_injective.eq_iff] at uIn vIn
  omega

theorem complete_distinct {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (complete f) := by
  have old : DistinctThree (core f) :=
    SupportBlindReduction.distinct_relabel _ shift_injective _
      (PolarityChange.shape_formula (SignedAttachments.attach_distinct shape) flip)
  have splitSupport {a b : Clause Nat} (oldA : a ∈ core f)
      {u v : Nat} (eq : b = link u v) : support a ≠ support b := by
    intro same
    apply core_avoids_zero oldA
    rw [same,eq,link_support]
    simp
  constructor
  · intro r hr
    rcases row_cases hr with h | ⟨_,_,_,_,before,rfl⟩
    · exact old.1 r h
    · exact link_three before
  · intro a ha b hb same
    rcases row_cases ha with h | ⟨u,_,v,_,lt,rfl⟩
    · rcases row_cases hb with j | ⟨u,_,v,_,lt,eq⟩
      · exact old.2 a h b j same
      · exact (splitSupport h eq same).elim
    · rcases row_cases hb with j | ⟨x,_,y,_,less,rfl⟩
      · exact (splitSupport j rfl same.symm).elim
      · obtain ⟨rfl,rfl⟩ := link_support_injective lt less same
        rfl

theorem complete_nodup (f : CNF Nat) : (complete f).Nodup := List.nodup_dedup _

end CanonicalResidual.DenseCore

#print axioms CanonicalResidual.DenseCore.complete_distinct
#print axioms CanonicalResidual.DenseCore.variable_cases
