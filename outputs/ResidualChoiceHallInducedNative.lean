import ResidualChoiceHallInducedExact
import ResidualChoiceHallNative
import ResidualTransversalSeparateRowsNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev V := encVertex
private abbrev R := encList V
private abbrev Rs := encList R
private abbrev I := encList encUnary
private abbrev AtRow := encPair R encUnary
private abbrev E := encPair V V
private abbrev Es := encList E
private abbrev L := encOptionLabel
private abbrev Ls := encList L

private theorem indexed_poly : ComputableInPolyTime (fun p : Input × List Nat => indexed p.1 p.2)
    (encPair Q I) (encList AtRow) := by
  let input := encPair Q I
  let rows := (fst Q I).fst'.fst'
  let args := fst input AtRow
  let item := snd input AtRow
  exact filterWithInput (test := fun (p : Input × List Nat) (r : List Vertex × Nat) => p.2.contains r.2)
    ((zipIdx R).comp rows) (contains args.snd' item.snd')

set_option maxHeartbeats 1200000 in
theorem project_poly : ComputableInPolyTime (fun p : Input × List Nat => project p.1 p.2)
    (encPair Q I) Q := by
  have selected := (ComputableInPolyTime.map (fst R encUnary)).comp indexed_poly
  have withRows := (fst Q I).prod selected
  let board := encPair Q Rs
  let rows := snd Q Rs
  let live := (flatten V).comp rows
  let atEdge := fst board E
  let edge := snd board E
  have availableE := live.comp atEdge
  have keep := bool_and' (contains availableE edge.fst') (contains availableE edge.snd')
  have edges := filterWithInput
    (test := fun (p : Input × List (List Vertex)) (e : Vertex × Vertex) =>
      p.2.flatten.contains e.1 && p.2.flatten.contains e.2)
    (fst Q Rs).fst'.snd' keep
  let atTag := fst board L
  let tag := snd board L
  have labels := filterWithInput (test := fun (p : Input × List (List Vertex)) (c : OptionLabel) =>
    p.2.flatten.contains c.1) (fst Q Rs).snd' (contains (live.comp atTag) tag.fst')
  have result := ((rows.prod edges).prod labels).comp withRows
  exact result.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 1200000 in
theorem trim_poly : ComputableInPolyTime trim Q Q := by
  have result := project_poly.comp ((id' (encIn := Q)).prod fullCore_poly)
  exact result.of_enc_eq (fun _ => rfl)

def solveTrim (cap : Nat) (q : Input) : Option Bool := Deficit.solve cap (trim q)

theorem solveTrim_same {q : Input} (shape : Shape q) (cap : Nat) : solveTrim cap q = Deficit.solve cap q := by
  obtain ⟨m,largest⟩ := exists_maximum shape
  obtain ⟨m',largest'⟩ := exists_maximum (trim_shape shape)
  let d := q.1.1.length - m.colors.card
  have eq : (trim q).1.1.length - m'.colors.card = d := trim_keeps_deficit shape m largest m' largest'
  have left : measure (trim q) cap = if d ≤ cap then some d else none := by
    rw [measure_exact (trim_shape shape) m' largest',eq]
  have right : measure q cap = if d ≤ cap then some d else none := measure_exact shape m largest cap
  have small : Deficit.search (trim q) d = true ↔ HasTransversal (trim q).1 := by
    rw [← eq]
    exact Deficit.search_exact (trim_shape shape) m' largest'
  have same : Deficit.search (trim q) d = Deficit.search q d := Bool.eq_iff_iff.mpr
    (small.trans ((trim_exact shape).trans (Deficit.search_exact shape m largest).symm))
  by_cases bound : d ≤ cap <;> simp [solveTrim,Deficit.solve,left,right,bound,same]

theorem solveTrim_poly (cap : Nat) : ComputableInPolyTime (solveTrim cap) Q (encOption encBool) :=
  (Deficit.solve_poly cap).comp trim_poly

def fromThreeSAT (f : CNF Nat) : Input := trim (SeparateRows.fromThreeSAT f)

theorem fromThreeSAT_poly : ComputableInPolyTime fromThreeSAT encCNF Q :=
  trim_poly.comp SeparateRows.fromThreeSAT_poly

theorem fromThreeSAT_shape (f : CNF Nat) : Shape (fromThreeSAT f) ∧ SeparateRows.Separated (fromThreeSAT f) ∧
    CoreOnly (fromThreeSAT f) := by
  obtain ⟨shape,separated⟩ := SeparateRows.fromThreeSAT_shape f
  exact ⟨trim_shape shape,project_separated separated _,trim_core shape⟩

theorem fromThreeSAT_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ HasTransversal (fromThreeSAT f).1 :=
  (SeparateRows.fromThreeSAT_exact f).trans (trim_exact (SeparateRows.fromThreeSAT_shape f).1).symm

def Decision : Set Input := {q | (Shape q ∧ SeparateRows.Separated q ∧ CoreOnly q) ∧ HasTransversal q.1}

theorem decision_hard : NPHard Q Decision := by
  apply ThreeSAT_npHard.trans
  refine ⟨fromThreeSAT,fromThreeSAT_poly,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans ⟨fun h => ⟨fromThreeSAT_shape f,h⟩,And.right⟩

theorem P_eq_NP_of_core_decider (solve : Input → Bool)
    (poly : ComputableInPolyTime solve Q encBool)
    (exactOnCore : ∀ q, Shape q ∧ SeparateRows.Separated q ∧ CoreOnly q →
      (solve q = true ↔ HasTransversal q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ fromThreeSAT,poly.comp fromThreeSAT_poly,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans (exactOnCore _ (fromThreeSAT_shape f)).symm

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced
