import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundRowsNative
import ResidualBinarySaturationEntry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext

open SignedSharing (Form Triple rowHolds)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1600000

theorem rowFormula_width (pins : Ports.Ends) (t : Triple) :
    ∀ r ∈ GroundRows.rowFormula pins t, r.length ≤ 3 := by
  intro r used
  obtain ⟨base,original,rfl⟩ := List.mem_map.mp used
  have dedupShort : base.dedup.length ≤ base.length := (List.dedup_sublist _).length_le
  refine dedupShort.trans ?_
  unfold Anchors.rowResidual at original
  split at original
  · exact (List.not_mem_nil original).elim
  · obtain ⟨c,row,inside⟩ := List.mem_flatMap.mp original
    have size : c.length = 3 := by
      simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl | rfl <;> rfl
    unfold Anchors.clauseResidual at inside
    split at inside
    · exact (List.not_mem_nil inside).elim
    · obtain rfl := List.mem_singleton.mp inside
      exact (List.length_filter_le _ c).trans (Nat.le_of_eq size)

def formReport (pins : Ports.Ends) (t : Triple) : Option (CNF Nat) :=
  some (GroundRows.rowFormula pins t)

def compileAt (width cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  GroundRows.compileWithAt formReport width cap q candidates

def compile (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  compileAt 2 cap q candidates

theorem compileAt_spec {width cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (hit : compileAt width cap q candidates = some g) :
    (∀ r ∈ g,r.length ≤ max 3 width) ∧ (g.Satisfiable ↔ Pinned q) := by
  refine GroundRows.compileWithAt_spec (encode := formReport)
    ((by decide : 1 ≤ 3).trans (Nat.le_max_left ..)) (Nat.le_max_right ..) ?_ hit
  intro pins t sub found
  obtain rfl := (Option.some.inj found).symm
  exact ⟨fun r used => (rowFormula_width pins t r used).trans (Nat.le_max_left ..),
    GroundRows.rowFormula_exact pins t⟩

theorem compile_spec {cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (hit : compile cap q candidates = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ (g.Satisfiable ↔ Pinned q) :=
  compileAt_spec hit

def answer (f : CNF Nat) : Option Bool :=
  if Anchors.narrow f then some (TwoSAT.solve f) else LocalBinary.tryBinary f

theorem answer_sound {f : CNF Nat} {b : Bool} (hit : answer f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold answer at hit
  split at hit
  · rename_i narrow
    rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,
      and_iff_right (Anchors.narrow_exact.mp narrow)]
  · exact LocalBinary.binary_answer_correct f b hit

def solve (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compile cap q candidates).bind answer

def solveAt (width cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compileAt width cap q candidates).bind answer

theorem solveAt_sound {width cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solveAt width cap q candidates = some b) : b = true ↔ Pinned q := by
  cases seen : compileAt width cap q candidates with
  | none => simp [solveAt,seen] at hit
  | some f =>
    have result : answer f = some b := by simpa [solveAt,seen] using hit
    exact (answer_sound result).trans (compileAt_spec seen).2

theorem solve_sound {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solve cap q candidates = some b) : b = true ↔ Pinned q := by
  exact solveAt_sound (width := 2) hit

section
attribute [local irreducible] GroundRows.rowFormula GroundRows.rowReport Shared.layout boundaryNames

theorem compile_preserves_rowwise {cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (old : GroundRows.compile cap q candidates = some g) : compile cap q candidates = some g := by
  let d := Shared.layout q (boundaryNames q candidates)
  let tail := GroundRows.bodyReports cap d
  let grounds := d.2.2.1
  change Binary.assemble q.2 ((grounds.map (GroundRows.rowReport d.1)) ++ tail) = some g at old
  change Binary.assemble q.2 ((grounds.map (formReport d.1)) ++ tail) = some g
  have same : grounds.map (formReport d.1) = grounds.map (GroundRows.rowReport d.1) := by
    apply List.map_congr_left
    intro t used
    have registered : GroundRows.rowReport d.1 t ∈ grounds.map (GroundRows.rowReport d.1) ++ tail :=
      List.mem_append_left _ (List.mem_map_of_mem used)
    obtain ⟨f,found⟩ := Binary.assemble_present old registered
    unfold GroundRows.rowReport at found
    change (if Anchors.narrow (GroundRows.rowFormula d.1 t) then some (GroundRows.rowFormula d.1 t) else none) =
      some f at found
    split at found
    · rename_i narrow
      unfold formReport GroundRows.rowReport
      exact (ite_eq_left narrow).symm
    · cases found
  rw [same]
  exact old

theorem solve_preserves_rowwise {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (old : GroundRows.tryRows cap q candidates = some b) : solve cap q candidates = some b := by
  cases found : GroundRows.compile cap q candidates with
  | none => simp [GroundRows.tryRows,found] at old
  | some g =>
    have ready := compile_preserves_rowwise found
    have narrow := Anchors.narrow_exact.mpr (GroundRows.compile_spec found).1
    simpa [solve,ready,answer,narrow] using (show some (TwoSAT.solve g) = some b from
      by simpa [GroundRows.tryRows,found] using old)

end

section
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev T := SignedSharing.encTriple
private abbrev F := SignedSharing.encForm
private abbrev Q := encPair F E
private abbrev D := encPair E (encPair K (encPair F (encList F)))
private abbrev G := encOption encCNF
private abbrev L := encList G
private abbrev O := encOption B
private abbrev A := encPair U D
private abbrev X := encPair U (encPair Q K)

attribute [local irreducible] formReport GroundRows.rowFormula GroundRows.bodyReportsAt
  GroundRows.compileWithAt Shared.layout boundaryNames compileAt compile answer LocalBinary.tryBinary

theorem compileAt_poly (width : Nat) :
    ComputableInPolyTime (fun p : Nat × (Query × List Nat) => compileAt width p.1 p.2.1 p.2.2)
    X G := by
  let input := snd U (encPair Q K)
  have layout := Shared.layout_poly.comp (input.fst'.prod (boundaryNames_poly.comp input))
  let data := snd U D
  let fields := (fst A T).snd'
  let t := snd A T
  have report := (optionSome encCNF).comp (GroundRows.rowFormula_poly.comp (fields.fst'.prod t))
  have ground := mapWithInput (f := fun (p : Nat × Shared.Layout) t => some (GroundRows.rowFormula p.2.1 t))
    data.snd'.snd'.fst' report
  have all := listAppend' ground (GroundRows.bodyReportsAt_poly width)
  have join := Binary.assemble_poly.comp (input.fst'.snd'.prod
    (all.comp ((fst U (encPair Q K)).prod layout)))
  exact join.of_enc_eq (fun _ => by unfold compileAt GroundRows.compileWithAt formReport; rfl)

theorem compile_poly : ComputableInPolyTime (fun p : Nat × (Query × List Nat) => compile p.1 p.2.1 p.2.2)
    X G := (compileAt_poly 2).of_enc_eq (fun _ => by unfold compile; rfl)

theorem answer_poly : ComputableInPolyTime answer encCNF O := by
  exact (Anchors.narrow_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve)
    LocalBinary.tryBinary_poly).of_enc_eq (fun _ => by unfold answer; rfl)

theorem solve_poly : ComputableInPolyTime (fun p : Nat × (Query × List Nat) => solve p.1 p.2.1 p.2.2)
    X O := by
  exact (optionElimWithInput (body := fun (_ : Nat × (Query × List Nat)) f => answer f) compile_poly (const none)
    (answer_poly.comp (snd X encCNF))).of_enc_eq (fun p => by
      unfold solve
      cases compile p.1 p.2.1 p.2.2 <;> rfl)

theorem solveAt_poly (width : Nat) :
    ComputableInPolyTime (fun p : Nat × (Query × List Nat) => solveAt width p.1 p.2.1 p.2.2) X O := by
  exact (optionElimWithInput (body := fun (_ : Nat × (Query × List Nat)) f => answer f)
    (compileAt_poly width) (const none) (answer_poly.comp (snd X encCNF))).of_enc_eq (fun p => by
      unfold solveAt
      cases compileAt width p.1 p.2.1 p.2.2 <;> rfl)

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext
