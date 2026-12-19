import ResidualAffinePhaseMaskGramHullRun

/-! Recognize a weighted difference of two affine sets, with neither set
required to occur in the input table. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)

def Nested (outer inner : Equations) : Prop :=
  ∀ a : Assignment, inner.Holds a → outer.Holds a

def shell (outer inner : Equations) (w : Int) : Table := [(outer,w),(inner,-w)]

def negateTable (ts : Table) : Table := ts.map fun t => (t.1,-t.2)

def defect (p : Table × Entry) : Table := p.2 :: negateTable p.1

def withInner (p : (Table × Entry) × Equations) : Table :=
  defect p.1 ++ [(p.2,-p.1.2.2)]

def subtract (p : Table × Entry) : Option Table :=
  match Support.hull (defect p) with
  | none => some [p.2]
  | some inner =>
    if energy (withInner (p,inner)) = 0 then some (shell p.2.1 inner p.2.2) else none

def recognize (p : Table × Int) : Option Table :=
  (Support.hull p.1).elim (some []) fun outer => subtract (p.1,(outer,p.2))

theorem negateTable_value (ts : Table) (a : Assignment) :
    value a (negateTable ts) = -value a ts := by
  induction ts with
  | nil => simp [negateTable,value]
  | cons t ts ih =>
    change indicator t.1 a * -t.2 + value a (negateTable ts) =
      -(indicator t.1 a * t.2 + value a ts)
    rw [ih]
    ring

theorem shell_value (outer inner : Equations) (w : Int) (a : Assignment) :
    value a (shell outer inner w) = value a [(outer,w)] - value a [(inner,w)] := by
  simp only [shell,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  ring

theorem defect_value (p : Table × Entry) (a : Assignment) :
    value a (defect p) = value a [p.2] - value a p.1 := by
  change indicator p.2.1 a * p.2.2 + value a (negateTable p.1) = _
  rw [negateTable_value,value_single,sub_eq_add_neg]

theorem defect_scope {ts : Table} {outer : Equations} {w : Int} (closed : Support.Closed (ts,outer)) :
    Support.Closed (defect (ts,(outer,w)),outer) := by
  classical
  intro a nz
  by_contra outside
  have orig : value a ts = 0 := Classical.byContradiction fun ne => outside (closed a ne)
  exact nz (by rw [defect_value,orig]; simp [indicator,outside])

theorem inner_check (p : Table × Entry) (H : Equations) :
    energy (withInner (p,H)) = 0 ↔ ∀ a, value a (defect p) = value a [(H,p.2.2)] :=
  difference_exact (defect p) [(H,p.2.2)]

theorem subtract_value {p : Table × Entry} {out : Table}
    (hit : subtract p = some out) (a : Assignment) : value a out = value a p.1 := by
  cases h : Support.hull (defect p) with
  | none =>
    have eq : out = [p.2] := by simpa [subtract,h] using hit.symm
    have z := (Support.hull_none _).mp h a
    rw [defect_value,sub_eq_zero] at z
    rwa [eq]
  | some H =>
    by_cases v : energy (withInner (p,H)) = 0
    · have eq : out = shell p.2.1 H p.2.2 := by simpa [subtract,h,v] using hit.symm
      have law := (inner_check p H).mp v a
      rw [defect_value] at law
      rw [eq,shell_value,← law]
      simp only [value_single]
      ring
    · simp [subtract,h,v] at hit

theorem recognize_value {p : Table × Int} {out : Table}
    (hit : recognize p = some out) (a : Assignment) : value a out = value a p.1 := by
  cases h : Support.hull p.1 with
  | none =>
    have eq : out = [] := by simpa [recognize,h] using hit.symm
    rw [eq,(Support.hull_none _).mp h a]
    rfl
  | some H => exact subtract_value (by simpa [recognize,h] using hit) a

private theorem single_hull {ts : Table} {F H : Equations} {w : Int}
    (hullHit : Support.hull ts = some H) (law : ∀ a, value a ts = value a [(F,w)]) :
    ∀ a, value a ts = value a [(H,w)] := by
  classical
  have nw : w ≠ 0 := by
    intro z
    have zero : Support.hull ts = none := (Support.hull_none ts).mpr (fun a => by simp [law,z])
    rw [zero] at hullHit
    contradiction
  obtain ⟨contains,least,_⟩ := Support.hull_exact hullHit
  have closed : Support.Closed (ts,F) := by
    intro a nz
    by_contra fail
    exact nz (by simp [law,indicator,fail])
  intro a
  have eq : H.Holds a ↔ F.Holds a := ⟨least F closed a,fun on =>
    contains a (by simpa [law,indicator,on] using nw)⟩
  rw [law a]
  by_cases h : H.Holds a
  · simp [indicator,h,eq.mp h]
  · have other : ¬ F.Holds a := fun on => h (eq.mpr on)
    simp [indicator,h,other]

theorem recognize_complete {ts : Table} {A B : Equations} {w : Int}
    (nested : Nested A B) (law : ∀ a, value a ts = value a (shell A B w)) :
    ∃ out, recognize (ts,w) = some out := by
  classical
  cases h : Support.hull ts with
  | none => exact ⟨[],by simp [recognize,h]⟩
  | some H =>
    obtain ⟨covers,least,_⟩ := Support.hull_exact h
    have original : Support.Closed (ts,A) := by
      intro a nz
      by_contra no
      have noB : ¬ B.Holds a := fun on => no (nested a on)
      exact nz (by simp [law,shell_value,indicator,no,noB])
    have missing (a : Assignment) : value a (defect (ts,(H,w))) = value a [((B ++ H),w)] := by
      rw [defect_value]
      by_cases on : H.Holds a
      · have ha := least A original a on
        rw [law,shell_value]
        simp [indicator,on,ha,holds_append]
      · have z : value a ts = 0 := Classical.byContradiction fun ne => on (covers a ne)
        simp [z,indicator,on,holds_append]
    cases hh : Support.hull (defect (ts,(H,w))) with
    | none => exact ⟨[(H,w)],by simp [recognize,h,subtract,hh]⟩
    | some K =>
      have same := single_hull hh missing
      have z := (inner_check (ts,(H,w)) K).mpr same
      exact ⟨shell H K w,by simp [recognize,h,subtract,hh,z]⟩

theorem recognize_shape {p : Table × Int} {out : Table} (hit : recognize p = some out) :
    ∃ A B, Nested A B ∧ ∀ a, value a out = value a (shell A B p.2) := by
  classical
  cases h : Support.hull p.1 with
  | none =>
    have eq : out = [] := by simpa [recognize,h] using hit.symm
    exact ⟨[],[],fun _ x => x,fun a => by rw [eq,shell_value,sub_self]; rfl⟩
  | some H =>
    have hz : subtract (p.1,(H,p.2)) = some out := by simpa [recognize,h] using hit
    cases hh : Support.hull (defect (p.1,(H,p.2))) with
    | none =>
      let empty : Equations := [⟨[],true⟩]
      have eq : out = [(H,p.2)] := by simpa [subtract,hh] using hz.symm
      have dead (a : Assignment) : ¬ empty.Holds a := by
        simp [empty,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
      exact ⟨H,empty,fun a on => (dead a on).elim,fun a => by simp [eq,shell_value,indicator,dead a]⟩
    | some K =>
      have nk : Nested H K := (Support.hull_exact hh).2.1 H (defect_scope (Support.hull_exact h).1)
      by_cases z : energy (withInner ((p.1,(H,p.2)),K)) = 0
      · have eq : out = shell H K p.2 := by simpa [subtract,hh,z] using hz.symm
        exact ⟨H,K,nk,fun _ => by rw [eq]⟩
      · simp [subtract,hh,z] at hz

theorem recognizes_exactly (ts : Table) (w : Int) :
    (∃ out, recognize (ts,w) = some out) ↔
      ∃ A B, Nested A B ∧ ∀ a, value a ts = value a (shell A B w) := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨A,B,nested,law⟩ := recognize_shape h
    exact ⟨A,B,nested,fun a => (recognize_value h a).symm.trans (law a)⟩
  · rintro ⟨A,B,nested,law⟩
    exact recognize_complete nested law

theorem equal_hulls_refuse {ts : Table} {w : Int} {H K : Equations}
    (outer : Support.hull ts = some H) (inner : Support.hull (defect (ts,(H,w))) = some K)
    (same : ∀ a, H.Holds a ↔ K.Holds a) : recognize (ts,w) = none := by
  classical
  have notZero : ¬ ∀ a, value a ts = 0 := by
    intro zero
    rw [(Support.hull_none ts).mpr zero] at outer
    contradiction
  have test : energy (withInner ((ts,(H,w)),K)) ≠ 0 := by
    intro hit
    apply notZero
    intro a
    have e := (inner_check (ts,(H,w)) K).mp hit a
    rw [defect_value] at e
    have eq : value a [(K,w)] = value a [(H,w)] := by
      by_cases on : H.Holds a
      · simp [indicator,on,(same a).mp on]
      · have off : ¬ K.Holds a := fun k => on ((same a).mpr k)
        simp [indicator,on,off]
    change value a [(H,w)] - value a ts = value a [(K,w)] at e
    rw [eq] at e
    omega
  simp [recognize,subtract,outer,inner,test]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference
