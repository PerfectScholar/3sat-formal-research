import ResidualWideRelativeContextElimination
import ResidualWideRelativeHellyEliminationNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly.Controls

open Cslib.Logic.PL
open CompatibilityClosure (Domain)
open Entry.Exterior (Batch Report Ready)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def key (v : Fin 4) (c : Fin 3) : Nat := 3 * v.val + c.val

def join (mode : Fin 3) (u v : Fin 4) (a b : Fin 3) : Bool :=
  if mode = 2 then a != b
  else if mode == 1 && u == 0 && v == 3 then b == a+1
  else a == b

def frame (mode : Fin 3) : CNF Nat :=
  (List.finRange 4).flatMap fun u => ((List.finRange 4).filter (u < ·)).flatMap fun v =>
    (List.finRange 3).flatMap fun a =>
      ((List.finRange 3).filter fun b => !join mode u v a b).map fun b => [(key u a,false),(key v b,false)]

def names (v : Fin 4) : List Nat := (List.finRange 3).map (key v)

def oneHot (v : Fin 4) (c : Fin 3) (n : Nat) : Bool := n == key v c

def rows (v : Fin 4) : Domain :=
  (List.finRange 3).map fun c => (names v).map fun n => (n,oneHot v c n)

def report (mode : Fin 3) (v : Fin 4) : Report :=
  (names v,ProjectedPins.projection (frame mode) (names v),rows v)

def fixture (mode : Fin 3) : Batch := (frame mode,(List.finRange 4).map (report mode))

private theorem clause_shape {mode : Fin 3} {r : Clause Nat} (seen : r ∈ frame mode) :
    ∃ (u v : Fin 4) (a b : Fin 3),u < v ∧ r = [(key u a,false),(key v b,false)] := by
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,older,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact ⟨u,v,a,b,of_decide_eq_true (List.mem_filter.mp older).2,rfl⟩

theorem frame_binary (mode : Fin 3) : ProjectedPins.Binary (frame mode) := by
  intro r hr
  obtain ⟨u,v,a,b,_,rfl⟩ := clause_shape hr
  rfl

private theorem one_hot_model (mode : Fin 3) (w : Fin 4) (c : Fin 3) :
    (frame mode).eval (oneHot w c) = true := by
  rw [CNF.eval_eq_true_iff]
  intro r hr
  obtain ⟨u,v,a,b,ordered,rfl⟩ := clause_shape hr
  have lt : u.val < v.val := ordered
  have different : key u a ≠ key v b := by
    unfold key
    omega
  by_cases hu : key u a = key w c
  · have hv : key v b ≠ key w c := fun eq => different (hu.trans eq.symm)
    have no : oneHot w c (key v b) = false := beq_eq_false_iff_ne.mpr hv
    simp [Clause.eval_cons,Literal.eval,no]
  · have no : oneHot w c (key u a) = false := beq_eq_false_iff_ne.mpr hu
    simp [Clause.eval_cons,Literal.eval,no]

attribute [local irreducible] ProjectedPins.projection frame names in
theorem fixture_ready (mode : Fin 3) : Ready (fixture mode) := by
  refine ⟨frame_binary mode,?_⟩
  intro r hr
  change r ∈ (List.finRange 4).map (report mode) at hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
  simp only [fixture,report]
  refine ⟨fun _ => True.intro,?_⟩
  intro p hp
  unfold rows at hp
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
  exact (ProjectedPins.projection_exact (frame_binary mode) (names v) _).mpr
    ⟨oneHot v c,one_hot_model mode v c,rfl⟩

def compact (mode : Fin 3) : Batch :=
  (frame mode,(List.finRange 4).map fun v => (names v,[],rows v))

attribute [local irreducible] ProjectedPins.projection frame names in
theorem compact_answers (mode : Fin 3) :
    PairCompatibility.decide (fixture mode) = PairCompatibility.decide (compact mode) ∧
    Helly.decide (fixture mode) = Helly.decide (compact mode) := by
  simp only [PairCompatibility.decide,Helly.decide,fixture,report,compact,List.map_map,
    Function.comp_def,and_self]

theorem fixture_context_answer (mode : Fin 3) {b : Bool} (hit : Helly.decide (compact mode) = some b) :
    ContextElimination.decide 2 (fixture mode) = some b := by
  simp only [ContextElimination.decide,(compact_answers mode).2,hit,Option.orElse_some]

/-- info: (none, none, some true, some false) -/
#guard_msgs in
#eval (PairCompatibility.decide (compact 0),PairCompatibility.decide (compact 1),
  Helly.decide (compact 0),Helly.decide (compact 1))

def wideRow (c : Fin 4) : Clause Nat := [(c.val,true)]

def wideEntry (v : Fin 5) (c : Fin 4) : Endpoint := (v.val,wideRow c)

def wideJoin (mode : Fin 3) (x y : Fin 5 × Fin 4) : Bool :=
  if x.1 = y.1 then x.2 == y.2
  else if mode = 2 then x.2 != y.2
  else if mode == 1 && x.1 == 0 && y.1 == 4 then y.2 == x.2+1
  else if mode == 1 && x.1 == 4 && y.1 == 0 then x.2 == y.2+1
  else x.2 == y.2

def wideBoard (mode : Fin 3) : Board :=
  let vertices := (List.finRange 5).map fun v => (v.val,(List.finRange 4).map wideRow)
  let points := (List.finRange 5).flatMap fun v => (List.finRange 4).map (v,·)
  (vertices,points.flatMap fun x =>
    (points.filter (wideJoin mode x)).map fun y => (wideEntry x.1 x.2,wideEntry y.1 y.2))

def fingerprint (mode : Fin 3) :=
  let s := wideBoard mode
  ((s.1.length == 5 && s.1.all fun v => (liveRows s v).length == 4 && (neighbors s v).length == 4),
    s.1.all (recognizable s),
    inspect (PairCompatibility.close s),fromBoard s)

/-- info: [(true, true, none, some true), (true, true, none, some false), (true, false, none, none)] -/
#guard_msgs in
#eval (List.finRange 3).map fingerprint

theorem triple_support_but_no_common :
    (∀ a b c : Fin 4,∃ w : Fin 4,w ≠ a ∧ w ≠ b ∧ w ≠ c) ∧
    ¬ ∃ w : Fin 4,∀ c : Fin 4,w ≠ c := by
  exact ⟨by decide,fun ⟨w,avoid⟩ => avoid w rfl⟩

theorem five_cannot_use_four_distinct (color : Fin 5 → Fin 4)
    (different : ∀ u v : Fin 5,u < v → color u ≠ color v) : False := by
  have oneToOne : Function.Injective color := by
    intro u v equal
    rcases lt_trichotomy u v with forward | same | backward
    · exact (different u v forward equal).elim
    · exact same
    · exact (different v u backward equal.symm).elim
  have size := Fintype.card_le_of_injective color oneToOne
  simp at size

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly.Controls
