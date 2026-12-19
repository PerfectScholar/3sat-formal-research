import ResidualAffineObservationRankPrivateGroupExteriorLowerSource
import ResidualScopeMomentBallNative
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Sparse defects for affine contexts with upward-closed witness requirements. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open CanonicalResidual.PinSummary.MomentBall (selections selections_exact selections_count)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

abbrev Field := ZMod 2
abbrev Assignment := Nat → Bool
abbrev Names := List Nat
abbrev Menus := List (List Names)
abbrev Problem := Equations × Menus

private def bit (b : Bool) : Field := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit]

private theorem bit_add (x y : Bool) : bit (x + y) = bit x + bit y := by
  cases x <;> cases y <;> decide

private theorem bit_sum (xs : List Bool) : bit xs.sum = (xs.map bit).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.sum_cons,List.map_cons,bit_add,ih]

private def coeff (vs : Names) (v : Nat) : Field :=
  (vs.map fun w => if v = w then (1 : Field) else 0).sum

private abbrev Word (F : Equations) := Fin F.length → Field

private def column (F : Equations) (v : Nat) : Word F := fun i => coeff F[i].vars v

private def atFinset (S : Finset Nat) : Assignment := fun v => !(decide (v ∈ S))

private theorem row_sum (vs : Names) (S : Finset Nat) :
    bit ((vs.map (atFinset S)).sum) =
      (vs.map fun _ => (1 : Field)).sum + ∑ v ∈ S, coeff vs v := by
  classical
  induction vs with
  | nil => simp [coeff,bit, Bool.zero_eq_false]
  | cons w vs ih =>
    have read : bit (atFinset S w) = 1 + ∑ v ∈ S, (if v = w then (1 : Field) else 0) := by
      rw [Finset.sum_ite_eq']
      by_cases h : w ∈ S
      · simpa [atFinset,bit,h] using (show (0 : Field) = 1 + 1 by decide)
      · simp [atFinset,bit,h]
    simp only [List.map_cons,List.sum_cons,bit_add,ih,read]
    have col (v : Nat) : coeff (w::vs) v = (if v = w then (1 : Field) else 0) + coeff vs v := rfl
    simp only [col,Finset.sum_add_distrib]
    abel

private theorem preserve_rows {F : Equations} {S T : Finset Nat}
    (same : (∑ v ∈ T, column F v) = ∑ v ∈ S, column F v)
    (holds : F.Holds (atFinset S)) : F.Holds (atFinset T) := by
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
  have coordinate := congrFun same i
  simp only [Finset.sum_apply,column] at coordinate
  change F[i] = e at hi
  rw [hi] at coordinate
  apply bit_injective

  rw [row_sum,coordinate,← row_sum]
  exact congrArg bit (holds e he)

private theorem sparsify (F : Equations) (S : Finset Nat) :
    ∃ T : Finset Nat, T ⊆ S ∧ T.card ≤ F.length ∧
      (∑ v ∈ T, column F v) = ∑ v ∈ S, column F v := by
  classical
  let U : Set (Word F) := column F '' (S : Set Nat)
  have inside : ∑ v ∈ S, column F v ∈ Submodule.span Field U :=
    Submodule.sum_mem _ fun v hv => Submodule.subset_span ⟨v,hv,rfl⟩
  obtain ⟨c,small,onU,eq⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp inside
  have bound : c.support.card ≤ F.length := small.trans <| by
    simpa using (Submodule.finrank_le (Submodule.span Field U))
  let rep : Word F → Nat := fun w =>
    if h : ∃ v ∈ S,column F v = w then h.choose else 0
  have represents (w : Word F) (hw : w ∈ c.support) :
      rep w ∈ S ∧ column F (rep w) = w := by
    have h : ∃ v ∈ S,column F v = w := onU hw
    simpa only [rep,dite_eq_left h] using h.choose_spec
  have injective : Set.InjOn rep (c.support : Set (Word F)) := by
    intro w hw x hx same
    exact ((represents w hw).2.symm.trans (congrArg (column F) same)).trans (represents x hx).2
  refine ⟨c.support.image rep, ?_, (Finset.card_image_le).trans bound, ?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (represents w hw).1
  · rw [Finset.sum_image injective,← eq]
    apply Finset.sum_congr rfl
    intro w hw
    rw [(represents w hw).2]
    have ones : c w = 1 := by
      have nonzero := Finsupp.mem_support_iff.mp hw
      have range := ZMod.val_lt (c w)
      apply (ZMod.val_injective 2)
      have nonzeroVal : (c w).val ≠ 0 := fun h => nonzero ((ZMod.val_eq_zero _).mp h)
      have val : (c w).val = 1 := by omega
      exact val.trans (show (1 : Field).val = 1 by decide).symm
    change w = c w • w
    rw [ones,one_smul]

def satisfied (p : Problem) (a : Assignment) : Prop :=
  p.1.Holds a ∧ ∀ menu ∈ p.2, ∃ term ∈ menu, ∀ v ∈ term, a v = true

def assignment (defects : Names) : Assignment := fun v => !(defects.contains v)

theorem bounded_defects {p : Problem} {a : Assignment} (model : satisfied p a) :
    ∃ defects : Names, defects ⊆ XORSAT.labels p.1 ∧ defects.length ≤ p.1.length ∧
      (∀ v ∈ defects, a v = false) ∧ satisfied p (assignment defects) := by
  classical
  let off := ((XORSAT.labels p.1).filter fun v => !a v).toFinset
  have tracked (v : Nat) (hv : v ∈ XORSAT.labels p.1) : atFinset off v = a v := by
    cases h : a v <;> simp [atFinset,off,h,hv]
  have initial : p.1.Holds (atFinset off) := by
    intro e he
    have values := List.map_congr_left (l := e.vars) fun v hv =>
      tracked v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
    change ((e.vars.map (atFinset off)).sum) = e.rhs
    rw [values]
    exact model.1 e he
  obtain ⟨small,sub,count,same⟩ := sparsify p.1 off
  have agreement : assignment small.toList = atFinset small := by
    funext v
    simp [assignment,atFinset]
  have fromOff (v : Nat) (hv : v ∈ small.toList) : v ∈ XORSAT.labels p.1 ∧ a v = false := by
    have found := sub (Finset.mem_toList.mp hv)
    simpa [off] using found
  refine ⟨small.toList,fun v hv => (fromOff v hv).1,by simpa using count,
    fun v hv => (fromOff v hv).2, ?_⟩
  refine ⟨agreement ▸ preserve_rows same initial, ?_⟩
  intro menu used
  obtain ⟨term,listed,allTrue⟩ := model.2 menu used
  refine ⟨term,listed,fun v hv => ?_⟩
  have outside : v ∉ small.toList := fun bad => Bool.noConfusion ((allTrue v hv).symm.trans (fromOff v bad).2)
  simp [assignment,outside]

def check (p : Problem) (defects : Names) : Bool :=
  p.1.all (fun e => ((e.vars.map (assignment defects)).sum == e.rhs)) &&
    p.2.all (fun menu => menu.any fun term => term.all (assignment defects))

theorem check_exact (p : Problem) (defects : Names) :
    check p defects = true ↔ satisfied p (assignment defects) := by
  simp [check,satisfied,AffineSystem.Holds,AffineEquation.Holds,List.all_eq_true,List.any_eq_true]

def solve (cap : Nat) (p : Problem) : Option Bool :=
  if p.1.length ≤ cap then
    some ((selections cap (XORSAT.labels p.1)).any (check p))
  else none

theorem solve_exact {cap : Nat} {p : Problem} {b : Bool} (hit : solve cap p = some b) :
    b = true ↔ ∃ a, satisfied p a := by
  by_cases within : p.1.length ≤ cap
  · simp only [solve,ite_eq_left within,Option.some.injEq] at hit
    rw [← hit,List.any_eq_true]
    constructor
    · rintro ⟨d,_,yes⟩
      exact ⟨assignment d,(check_exact ..).mp yes⟩
    · rintro ⟨a,valid⟩
      obtain ⟨d,inside,size,_,yes⟩ := bounded_defects valid
      exact ⟨d,(selections_exact ..).mpr ⟨size.trans within,inside⟩,(check_exact ..).mpr yes⟩
  · simp [solve,within] at hit

theorem solve_total {cap : Nat} {p : Problem} (within : p.1.length ≤ cap) :
    ∃ b, solve cap p = some b :=
  ⟨(selections cap (XORSAT.labels p.1)).any (check p),by simp [solve,within]⟩

theorem candidates_count (cap : Nat) (p : Problem) :
    (selections cap (XORSAT.labels p.1)).length = ((XORSAT.labels p.1).length+1)^cap :=
  selections_count ..

open Conditioned.Shared.Absorbed.PrivateGroupProjection (image image_exact)

def observed (m : Menus) : Names := m.flatten.flatten

theorem observed_contains {m : Menus} {menu : List Names} {term : Names} {v : Nat}
    (a : menu ∈ m) (b : term ∈ menu) (c : v ∈ term) : v ∈ observed m :=
  List.mem_flatten.mpr ⟨term,List.mem_flatten.mpr ⟨menu,a,b⟩,c⟩

def prepare (p : Problem) : Problem :=
  (AffineRelativeBasis.select [] (image p.1 (observed p.2)),p.2)

theorem prepare_exact (p : Problem) : (∃ a, satisfied (prepare p) a) ↔ ∃ a, satisfied p a := by
  have board (a : Assignment) : (prepare p).1.Holds a ↔
      ∃ b : Assignment, p.1.Holds b ∧ ∀ v ∈ observed p.2,b v = a v := by
    exact (AffineRelativeBasis.select_exact [] _ a (by simp [AffineSystem.Holds])).trans (image_exact ..)
  constructor
  · rintro ⟨a,ha,tests⟩
    obtain ⟨b,hb,agree⟩ := (board a).mp ha
    refine ⟨b,hb,fun menu hm => ?_⟩
    obtain ⟨term,ht,good⟩ := tests menu hm
    exact ⟨term,ht,fun v hv => (agree v (observed_contains hm ht hv)).trans (good v hv)⟩
  · rintro ⟨a,ha,tests⟩
    exact ⟨a,(board a).mpr ⟨a,ha,fun _ _ => rfl⟩,tests⟩

/-- Contract the visible affine board before checking its row cap. -/
def run (cap : Nat) (p : Problem) : Option Bool :=
  if XORSAT.solve p.1 then solve cap (prepare p) else some false

theorem run_exact {cap : Nat} {p : Problem} {b : Bool} (hit : run cap p = some b) :
    b = true ↔ ∃ a, satisfied p a := by
  by_cases live : XORSAT.solve p.1 = true
  · have result : solve cap (prepare p) = some b := by simpa [run,live] using hit
    exact (solve_exact result).trans (prepare_exact p)
  · have result : b = false := by simpa [run,live,eq_comm] using hit
    subst b
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨a,board,_⟩
    exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩)

theorem run_total {cap : Nat} {p : Problem} (within : (prepare p).1.length ≤ cap) :
    ∃ b, run cap p = some b := by
  by_cases live : XORSAT.solve p.1 = true
  · simpa [run,live] using (solve_total within)
  · exact ⟨false,by simp [run,live]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects
