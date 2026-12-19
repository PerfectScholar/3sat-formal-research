import ResidualPhaseChoiceRepairSynthesis
import ResidualPhaseChoiceHellyFixture

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

open Cslib.Logic.PL
open ChoicePair (Domain Choice State offer allowed)
open BinaryAffine (Lit blocked)

private theorem reject_length (test : Bool) (r : Clause Nat) : (reject test r).length ≤ 1 := by
  cases test <;> simp [reject]

private theorem pairs_length (rel : ChoicePair.Relation) (i j : Indexed) :
    (pairs rel i j).length ≤ 4 := by
  have h00 := reject_length (!compatible rel i j false false) [(i.2,!false),(j.2,!false)]
  have h01 := reject_length (!compatible rel i j false true) [(i.2,!false),(j.2,!true)]
  have h10 := reject_length (!compatible rel i j true false) [(i.2,!true),(j.2,!false)]
  have h11 := reject_length (!compatible rel i j true true) [(i.2,!true),(j.2,!true)]
  simp only [pairs,binary,List.length_append]
  omega

private theorem flatMap_length_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    have first := bound head (by simp)
    have rest := ih (fun x hx => bound x (by simp [hx]))
    simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
      Nat.add_comm (tail.length * n)] using Nat.add_le_add first rest

theorem encode_length (rel : ChoicePair.Relation) (es : List Indexed) :
    (encode rel es).length ≤ es.length * (2 + es.length * 4) := by
  apply flatMap_length_bound
  intro i _
  have u0 := reject_length (slot i false).isNone [(i.2,!false)]
  have u1 := reject_length (slot i true).isNone [(i.2,!true)]
  have ps := flatMap_length_bound es (pairs rel i) 4 (fun j _ => pairs_length rel i j)
  simp only [List.length_append,unary]
  omega

private theorem of_audit {rel : ChoicePair.Relation} {es : List Indexed} {a : Nat → Bool}
    (all : es.all (fun i => (slot i (a i.2)).isSome &&
      es.all (fun j => compatible rel i j (a i.2) (a j.2))) = true) : SlotModel rel es a :=
  ⟨fun i hi => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i hi)).1,
    fun i hi => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i hi)).2⟩

namespace SecondCandidate

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def pivotClause : Clause Nat := [(0,true),(1,true),(2,true)]
def pivot : Domain := (pivotClause,0)
def swing : Domain := ([(7,true),(8,true),(9,true)],3)
def anchor : Clause Nat := [(10,true),(10,true),(10,true)]
def rows : CNF Nat := [pivotClause,[(3,true),(4,true),(4,true)],[(5,true),(6,true),(6,true)],swing.1,anchor]

def forbid (a b : Nat) : Clause Nat := [(a,false),(b,false)]
def core : CNF Nat := [forbid 0 3,forbid 1 5,forbid 2 7,forbid 8 10,forbid 4 4,forbid 6 6]
def formula : CNF Nat := core ++ rows
def raw : State := ChoicePair.start core rows
def after : State := ChoiceHelly.project raw pivot
def target : Choice := offer pivot (2,true)

private def pool : List Indexed := (entries raw.2 target after.1).zipIdx
private def use (k : Nat) : Bool :=
  (pool[k]?).any fun i => i.1.1 == offer swing (7,true)

theorem useful_second_candidate :
    candidates raw.2 target swing (7,true) = [offer swing (8,true),offer swing (9,true)] ∧
    allowed after.2 (offer swing (7,true)) (offer (anchor,4) (10,true)) = true ∧
    allowed after.2 (offer swing (8,true)) (offer (anchor,4) (10,true)) = false ∧
    allowed after.2 (offer swing (9,true)) (offer (anchor,4) (10,true)) = true := by
  decide +kernel

theorem synthesis_accepts : check raw.2 target after = true := by
  apply slots_of_check.mpr
  refine ⟨use,of_audit ?_⟩
  change pool.all _ = true
  decide +kernel

theorem pivot_comparison :
    ChoiceRepair.eligible raw pivot = false ∧ eligible raw pivot = true := by
  exact ⟨by decide +kernel,List.any_eq_true.mpr ⟨(2,true),by decide,synthesis_accepts⟩⟩

private def palette : List Lit := (List.range 11).map (·,true)

private theorem scope : ChoiceLeaf.Within palette rows := by
  have audit : rows.all (fun r => r.all palette.contains) = true := by decide +kernel
  exact fun r hr l hl => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp audit r hr) l hl)

private theorem agree (pins : List Lit) (_ : pins.length ≤ 2) (covered : pins ⊆ palette) :
    blocked (BinaryAffine.setup formula).2 pins = blocked core pins := by
  change blocked (BinaryAffine.summary (BinaryAffine.binaryCore formula)
    (BinaryAffine.boundary formula)) pins = _
  rw [show BinaryAffine.binaryCore formula = core by decide +kernel]
  apply ChoiceLeaf.negative_pairs_blocked (by
    intro r used
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩)
  · intro l hl
    have audit : palette.all (fun l => (BinaryAffine.boundary formula).contains (Unate.flip l)) = true := by
      decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp audit l (covered hl))
  · intro l hl
    have audit : palette.all Prod.snd = true := by decide +kernel
    exact List.all_eq_true.mp audit l (covered hl)

theorem formula_pivot_comparison :
    let s := ChoicePair.start (BinaryAffine.setup formula).2 (ChoicePath.remaining formula)
    ChoiceRepair.eligible s pivot = false ∧ pick s = some pivot := by
  have same : ChoicePath.remaining formula = rows := by decide +kernel
  dsimp only
  rw [same,ChoiceHelly.start_congr scope agree]
  refine ⟨pivot_comparison.1,?_⟩
  change raw.1.find? (eligible raw) = some pivot
  have first : raw.1.head? = some pivot := by decide +kernel
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp first
  rw [eq,List.find?_cons,pivot_comparison.2]

end SecondCandidate

namespace Triangle

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def rows : List Domain :=
  ((List.range 3).map ChoiceHelly.row).zipIdx

def state : State :=
  let options := ChoicePair.options rows
  (rows,options.flatMap fun a => ((options.filter fun b => a.2.1 % 3 != b.2.1 % 3).map (a,·)))

def rainbow (k : Nat) : Lit := (4*k,true)

theorem state_satisfiable : ChoicePair.Model state := by
  refine ⟨rainbow,?_⟩
  have audit : state.1.all (fun d => d.1.contains (rainbow d.2) &&
    state.1.all (fun e => d.2 == e.2 ||
      allowed state.2 (offer d (rainbow d.2)) (offer e (rainbow e.2)))) = true := by decide +kernel
  constructor
  · intro d hd
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit d hd)).1
  · intro d hd e he apart
    have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit d hd)).2 e he
    simpa [apart] using q

theorem synthesis_stuck : pick state = none := by decide +kernel

theorem older_guard_can_progress : (ChoiceHelly.pick state).isSome = true := by decide +kernel

end Triangle

end CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.encode_length
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.SecondCandidate.formula_pivot_comparison
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.Triangle.synthesis_stuck
