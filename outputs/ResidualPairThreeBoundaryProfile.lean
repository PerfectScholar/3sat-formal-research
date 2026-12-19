import ResidualPhaseRelativeBorder
import CslibFrontier.Logics.Propositional.CNF.Eval

/-! The binary hull of a three-name table, supplemented only where the hull loses information. -/
namespace CanonicalResidual.PairProjection.ThreeBoundary

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder
  (Border Phase Distinct names phases mem_phases phaseOf patch phase_patch evalPhase evalTable
    evalTable_scope_eq evalTable_eq WidthTwo hull hull_width hull_keeps hull_dominates)

set_option maxHeartbeats 1400000

def assignment (e : Border) (s : Phase) : Nat → Bool := patch e (fun _ => false) s

def block (e : Border) (s : Phase) : Clause Nat :=
  [(e.1,!s.1),(e.2.1,!s.2.1),(e.2.2,!s.2.2)]

theorem block_scope {e : Border} {s : Phase} {l : Literal Nat} (h : l ∈ block e s) :
    l.1 ∈ names e := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [names]

theorem block_false (e : Border) (s : Phase) (a : Nat → Bool) :
    (block e s).eval a = false ↔ phaseOf e a = s := by
  rcases s with ⟨x,y,z⟩
  rw [Clause.eval_eq_false_iff]
  simp [block,phaseOf,Prod.mk.injEq]

def uncovered (e : Border) (positive : List Phase) : List Phase :=
  phases.filter fun s => !positive.contains s && evalTable e s (hull e positive)

theorem mem_uncovered {e : Border} {positive : List Phase} {s : Phase} :
    s ∈ uncovered e positive ↔ s ∉ positive ∧ evalTable e s (hull e positive) = true := by
  simp [uncovered,mem_phases,Bool.and_eq_true]

def compile (e : Border) (positive : List Phase) : CNF Nat :=
  hull e positive ++ (uncovered e positive).map (block e)

theorem compile_eval (e : Border) (positive : List Phase) (a : Nat → Bool) :
    (compile e positive).eval a = true ↔ phaseOf e a ∈ positive := by
  rw [compile,CNF.eval_append,Bool.and_eq_true,← evalTable_eq (hull_width e positive)]
  constructor
  · rintro ⟨inHull,guards⟩
    by_contra no
    have marked := mem_uncovered.mpr ⟨no,inHull⟩
    have checked := (CNF.eval_eq_true_iff ..).mp guards _ (List.mem_map_of_mem marked)
    rw [(block_false e (phaseOf e a) a).mpr rfl] at checked
    contradiction
  · intro yes
    refine ⟨hull_keeps yes,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    cases h : (block e s).eval a
    · have same := (block_false e s a).mp h
      exact ((mem_uncovered.mp hs).1 (same ▸ yes)).elim
    · rfl

theorem compile_shape {e : Border} {positive : List Phase} {r : Clause Nat}
    (used : r ∈ compile e positive) : r.length ≤ 3 ∧ ∀ l ∈ r,l.1 ∈ names e := by
  rcases List.mem_append.mp used with binary | residual
  · exact ⟨((hull_width e positive r binary).1).trans (by decide),(hull_width e positive r binary).2⟩
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp residual
    exact ⟨by rfl,fun _ hl => block_scope hl⟩

def wide (f : CNF Nat) : CNF Nat := f.filter fun r => decide (2 < r.length)

theorem compile_wide_count (e : Border) (positive : List Phase) :
    (wide (compile e positive)).length = (uncovered e positive).length := by
  have binary : wide (hull e positive) = [] := List.filter_eq_nil_iff.mpr
    (fun r hr => by simp [not_lt.mpr (hull_width e positive r hr).1])
  have residual : wide ((uncovered e positive).map (block e)) =
      (uncovered e positive).map (block e) := List.filter_eq_self.mpr (by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    simp [block])
  change (wide (hull e positive ++ (uncovered e positive).map (block e))).length = _
  rw [show ∀ g h : CNF Nat,wide (g ++ h) = wide g ++ wide h by
    intro g h; exact List.filter_append g h]
  simp [binary,residual]

theorem compile_binary_iff (e : Border) (positive : List Phase) :
    (∀ r ∈ compile e positive,r.length ≤ 2) ↔ uncovered e positive = [] := by
  constructor
  · intro width
    have empty : wide (compile e positive) = [] := List.filter_eq_nil_iff.mpr (fun r hr => by
      simp [not_lt.mpr (width r hr)])
    have h := compile_wide_count e positive
    rw [empty] at h
    exact List.length_eq_zero_iff.mp h.symm
  · intro empty r hr
    rw [compile,empty,List.map_nil,List.append_nil] at hr
    exact (hull_width e positive r hr).1

theorem assignment_phase {e : Border} (different : Distinct e) (s : Phase) :
    phaseOf e (assignment e s) = s := phase_patch different s _

theorem uncovered_length_le_four {e : Border} (different : Distinct e) (positive : List Phase) :
    (uncovered e positive).length ≤ 4 := by
  have injective : Set.InjOn Prod.snd ((uncovered e positive).toFinset : Set Phase) := by
    intro s hs t ht tail
    by_contra apart
    have hs' := mem_uncovered.mp (List.mem_toFinset.mp hs)
    have ht' := mem_uncovered.mp (List.mem_toFinset.mp ht)
    let c : Clause Nat := [(e.2.1,!s.2.1),(e.2.2,!s.2.2)]
    have width : WidthTwo e [c] := by
      intro r hr
      obtain rfl : r = c := List.mem_singleton.mp hr
      refine ⟨by rfl,?_⟩
      intro l hl
      simp only [c,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> simp [names]
    have bad (p : Phase) : evalTable e p [c] = false ↔ p.2 = s.2 := by
      have atAssign : evalTable e p [c] = CNF.eval (assignment e p) [c] := by
        simpa only [assignment_phase different] using evalTable_eq width (assignment e p)
      rw [atAssign]
      have coords := assignment_phase different p
      have y := congrArg (fun z : Phase => z.2.1) coords
      have z := congrArg (fun z : Phase => z.2.2) coords
      change assignment e p e.2.1 = p.2.1 at y
      change assignment e p e.2.2 = p.2.2 at z
      simp [CNF.eval_cons,c,y,z,← Prod.ext_iff]
    have keeps (p : Phase) (hp : p ∈ positive) : evalTable e p [c] = true := by
      apply Bool.eq_true_of_not_eq_false
      intro failed
      have same := (bad p).mp failed
      have sides : p = s ∨ p = t := by
        rcases p with ⟨x,u⟩
        rcases s with ⟨a,v⟩
        rcases t with ⟨b,w⟩
        change u = v at same
        change v = w at tail
        subst u
        subst w
        cases x <;> cases a <;> cases b <;> simp_all
      exact sides.elim (fun h => hs'.1 (h ▸ hp)) (fun h => ht'.1 (h ▸ hp))
    have contradiction := hull_dominates width keeps hs'.2
    rw [(bad s).mpr rfl] at contradiction
    cases contradiction
  have bound := Finset.card_le_card_of_injOn Prod.snd
    (s := (uncovered e positive).toFinset) (t := (Finset.univ : Finset (Bool × Bool)))
    (fun _ _ => Finset.mem_univ _) injective
  have noRepeat : (uncovered e positive).Nodup := (by decide : phases.Nodup).filter _
  rw [List.toFinset_card_of_nodup noRepeat] at bound
  exact bound.trans (by decide)

private theorem mem_block_at {e : Border} {a : Nat → Bool} {l : Literal Nat}
    (scope : l.1 ∈ names e) (fails : a l.1 = !l.2) : l ∈ block e (phaseOf e a) := by
  rcases l with ⟨v,b⟩
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at scope
  have sign : b = !a v := by cases b <;> simp_all
  rcases scope with rfl | rfl | rfl <;> simp [block,phaseOf,sign]

private theorem row_present_at_uncovered {e : Border} {positive : List Phase}
    {f : CNF Nat} (different : Distinct e)
    (scope : ∀ r ∈ f,∀ l ∈ r,l.1 ∈ names e)
    (exactly : ∀ a, f.eval a = true ↔ phaseOf e a ∈ positive)
    {s : Phase} (lost : s ∈ uncovered e positive) {r : Clause Nat} (hr : r ∈ f)
    (fails : r.eval (assignment e s) = false) : names e ⊆ r.map Prod.fst := by
  intro v hv
  by_contra absent
  let c : Clause Nat := (block e s).filter fun l => (r.map Prod.fst).contains l.1
  have within (l : Literal Nat) (hl : l ∈ c) : l.1 ∈ names e :=
    block_scope (List.mem_filter.mp hl).1
  have size : c.length ≤ 2 := by
    have shown : (v,!(assignment e s v)) ∈ block e s := by
      have known := mem_block_at (a := assignment e s) (l := (v,!(assignment e s v))) hv (by simp)
      simpa only [assignment_phase different] using known
    have short : c.length < (block e s).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,shown,by simp [absent]⟩
    simpa [block,Nat.lt_succ_iff] using short
  have contain : r ⊆ c := by
    intro l hl
    have sign := (Clause.eval_eq_false_iff ..).mp fails l hl
    have hb := mem_block_at (scope r hr l hl) sign
    rw [assignment_phase different s] at hb
    exact List.mem_filter.mpr ⟨hb,List.contains_iff_mem.mpr (List.mem_map_of_mem hl)⟩
  have width : WidthTwo e [c] := by
    intro d hd
    obtain rfl : d = c := List.mem_singleton.mp hd
    exact ⟨size,within⟩
  have keeps (p : Phase) (hp : p ∈ positive) : evalTable e p [c] = true := by
    have sat := (exactly (assignment e p)).mpr ((assignment_phase different p).symm ▸ hp)
    obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat r hr)
    have ok : c.eval (assignment e p) = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,contain hl,sign⟩
    rw [← assignment_phase different p,evalTable_eq width]
    simpa [CNF.eval_cons] using ok
  have covers := hull_dominates width keeps (mem_uncovered.mp lost).2
  rw [← assignment_phase different s,evalTable_eq width] at covers
  have impossible : c.eval (assignment e s) = false := (Clause.eval_eq_false_iff ..).mpr (fun l hl =>
    (Clause.eval_eq_false_iff ..).mp ((block_false ..).mpr (assignment_phase different s)) l
      (List.mem_filter.mp hl).1)
  simp [CNF.eval_cons,impossible] at covers

theorem wide_count_lower {e : Border} {positive : List Phase} {f : CNF Nat}
    (different : Distinct e) (scope : ∀ r ∈ f,∀ l ∈ r,l.1 ∈ names e)
    (exactly : ∀ a,f.eval a = true ↔ phaseOf e a ∈ positive) :
    (uncovered e positive).length ≤ (wide f).length := by
  classical
  have witness (s : Phase) (hs : s ∈ uncovered e positive) :
      ∃ r ∈ f,r.eval (assignment e s) = false := by
    by_contra! all
    have sat := (CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_not_eq_false (all r hr))
    exact (mem_uncovered.mp hs).1 (by simpa [assignment_phase different s] using (exactly _).mp sat)
  let selected (s : Phase) : Clause Nat :=
    if h : s ∈ uncovered e positive then (witness s h).choose else []
  have valid (s : Phase) (hs : s ∈ uncovered e positive) :
      selected s ∈ f ∧ (selected s).eval (assignment e s) = false := by
    simpa [selected,hs] using (witness s hs).choose_spec
  have support (s : Phase) (hs : s ∈ uncovered e positive) :
      names e ⊆ (selected s).map Prod.fst :=
    row_present_at_uncovered different scope exactly hs (valid s hs).1 (valid s hs).2
  have unique : (names e).Nodup := by
    rcases different with ⟨xy,xz,yz⟩
    simp [names,xy,xz,yz]
  have cap : (uncovered e positive).toFinset.card ≤ (wide f).toFinset.card := by
    refine Finset.card_le_card_of_injOn selected ?_ ?_
    · intro s hs
      have lost := List.mem_toFinset.mp hs
      have lower := unique.length_le_of_subset (support s lost)
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      simp only [names,List.length_cons,List.length_nil,List.length_map] at lower
      exact ⟨(valid s lost).1,decide_eq_true (by omega)⟩
    · intro s hs t ht same
      have lostS := List.mem_toFinset.mp hs
      have lostT := List.mem_toFinset.mp ht
      have agrees (v : Nat) (hv : v ∈ names e) : assignment e s v = assignment e t v := by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (support s lostS hv)
        exact ((Clause.eval_eq_false_iff ..).mp (valid s lostS).2 l hl).trans
          (((Clause.eval_eq_false_iff ..).mp (valid t lostT).2 l (same ▸ hl)).symm)
      have samePhase : phaseOf e (assignment e s) = phaseOf e (assignment e t) := by
        simpa [phaseOf] using And.intro (agrees e.1 (by simp [names]))
          (And.intro (agrees e.2.1 (by simp [names])) (agrees e.2.2 (by simp [names])))
      simpa [assignment_phase different] using samePhase
  have noRepeat : (uncovered e positive).Nodup := (by decide : phases.Nodup).filter _
  rw [List.toFinset_card_of_nodup noRepeat] at cap
  exact cap.trans (List.toFinset_card_le _)

end CanonicalResidual.PairProjection.ThreeBoundary
