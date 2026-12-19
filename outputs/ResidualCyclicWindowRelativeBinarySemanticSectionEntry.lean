import ResidualCyclicWindowRelativeBinarySemanticSectionNative
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleRepeatEntry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ScopeConsistency (Tables Models)
open FrameClosure (Rows)
open ScopeAffineSamples (visible)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open RelativeBinary (check emit labels visible_poly check_poly emit_poly labels_poly
  sourceFormula sourceBoard sourceBoard_sound)
open SharedSupport (preferred preferred_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1650000
set_option maxRecDepth 12000

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Ns := encList encNat
private abbrev Ws := encList (encList B)
private abbrev Ts := encList (encPair Ns Ws)
private abbrev P := encList (encPair Ns (encPair Ws F))
private abbrev V := encPair P Ns
private abbrev Q := encPair G V

def newAttempt (g : Rows) (p : RelativeBinary.Plan) (initial : List Nat) : Option Bool :=
  if check p initial then
    solveMixed 2 (g,(emit p (preferred p initial)).relabel visible)
  else none

theorem newAttempt_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (out : newAttempt (ProjectedAffine.guide ts) (RelativeBinary.prepare (ProjectedAffine.guide ts) ts) (labels ts) = some b) :
    b = true ↔ ∃ a,Models ts a := by
  unfold newAttempt at out
  split at out
  · rename_i hit
    have kept := SharedSupport.preferred_preserves hit
    refine (solveMixed_exact out).trans ⟨?_,?_⟩
    · rintro ⟨a,holds,sat⟩
      rw [CNF.eval_relabel] at sat
      exact ⟨a ∘ visible,(RelativeBinary.check_exact small kept a holds).mp sat⟩
    · rintro ⟨a,sat⟩
      obtain ⟨w,holds,same⟩ := ProjectedAffine.guide_accepts sat
      have agrees : w ∘ visible = a := funext same
      refine ⟨w,holds,?_⟩
      rw [CNF.eval_relabel]
      exact (RelativeBinary.check_exact small kept w holds).mpr (agrees.symm ▸ sat)
  · contradiction

def choose (g : Rows) (p : RelativeBinary.Plan) (initial : List Nat) : Option Bool :=
  (SharedSupport.choose g p initial).orElse (fun _ => newAttempt g p initial)

def finishBoard (ts : Tables) : Option Bool :=
  choose (ProjectedAffine.guide ts) (RelativeBinary.prepare (ProjectedAffine.guide ts) ts) (labels ts)

theorem finishBoard_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (out : finishBoard ts = some b) : b = true ↔ ∃ a,Models ts a :=
  orElse_sound (fun _ h => SharedSupport.finish_exact small h) (fun _ => newAttempt_exact small) out

theorem newAttempt_retains {g : Rows} {p : RelativeBinary.Plan} {initial : List Nat} {b : Bool}
    (old : SeparatorRank.TripleRepeat.newAttempt g p initial = some b) : newAttempt g p initial = some b := by
  dsimp only [SeparatorRank.TripleRepeat.newAttempt] at old
  dsimp only [newAttempt]
  split at old <;> split <;> try contradiction
  exact solveMixed_retains old

theorem finishBoard_retains {ts : Tables} {b : Bool} (old : SeparatorRank.TripleRepeat.finishBoard ts = some b) : finishBoard ts = some b := by
  let g := ProjectedAffine.guide ts
  let p := RelativeBinary.prepare g ts
  let ns := labels ts
  change SeparatorRank.TripleRepeat.choose g p ns = some b at old
  change choose g p ns = some b
  cases h : SharedSupport.choose g p ns with
  | none =>
    have go : SeparatorRank.TripleRepeat.newAttempt g p ns = some b := by simpa [SeparatorRank.TripleRepeat.choose,h] using old
    simpa [choose,h] using newAttempt_retains go
  | some a => simpa [SeparatorRank.TripleRepeat.choose,choose,h] using old

def solveTables (ts : Tables) : Option Bool := finishBoard (ProjectedAffine.close ts)

theorem solveTables_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (out : solveTables ts = some b) : b = true ↔ ∃ a,Models ts a :=
  (finishBoard_exact (ProjectedAffine.close_small small) out).trans (exists_congr (ProjectedAffine.close_exact ts))

attribute [local irreducible] solveMixed preferred emit check in
private theorem newAttempt_poly : ComputableInPolyTime
    (fun p : Rows × (RelativeBinary.Plan × List Nat) => newAttempt p.1 p.2.1 p.2.2) Q O := by
  let data := snd G V
  let selected := emit_poly.comp (data.fst'.prod (preferred_poly.comp data))
  let rows := (CNF.computableInPolyTime_relabel visible_poly).comp selected
  let run := (solveMixed_poly 2).comp ((fst G V).prod rows)
  exact (check_poly.comp data).ite run (const none)

attribute [local irreducible] newAttempt SharedSupport.choose in
theorem choose_poly :
    ComputableInPolyTime (fun p : Rows × (RelativeBinary.Plan × List Nat) => choose p.1 p.2.1 p.2.2) Q O :=
  orElse_poly SharedSupport.choose_poly newAttempt_poly

attribute [local irreducible] choose ProjectedAffine.guide RelativeBinary.prepare labels in
theorem finishBoard_poly : ComputableInPolyTime finishBoard Ts O := by
  have pair : ComputableInPolyTime (fun p : Rows × Tables => (p.1,(RelativeBinary.prepare p.1 p.2,labels p.2)))
      (encPair G Ts) Q :=
    (fst G Ts).prod (RelativeBinary.prepare_poly.prod (labels_poly.comp (snd G Ts)))
  have start : ComputableInPolyTime (fun ts : Tables => (ProjectedAffine.guide ts,ts)) Ts (encPair G Ts) :=
    ProjectedAffine.guide_poly.prod id'
  exact (choose_poly.comp pair).comp start

attribute [local irreducible] finishBoard ProjectedAffine.close in
theorem solveTables_poly : ComputableInPolyTime solveTables Ts O :=
  finishBoard_poly.comp ProjectedAffine.close_poly

def tryBoard (projected : Bool) (f : Formula) : Option Bool :=
  let input := sourceFormula projected f
  if input.all (fun r => decide (r.length ≤ 3)) then solveTables (sourceBoard projected input) else none

theorem tryBoard_exact {projected : Bool} {f : Formula} {b : Bool}
    (out : tryBoard projected f = some b) : b = true ↔ f.Satisfiable := by
  dsimp only [tryBoard] at out
  split at out
  · rename_i narrow
    have facts := sourceBoard_sound projected (fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr))
    have reduction : (sourceFormula projected f).Satisfiable ↔ f.Satisfiable := by
      cases projected
      · rfl
      · exact DegreeTwoBatch.settle_sat f
    exact ((solveTables_exact facts.1 out).trans facts.2).trans reduction
  · contradiction

theorem tryBoard_retains {projected : Bool} {f : Formula} {b : Bool}
    (old : SeparatorRank.TripleRepeat.tryBoard projected f = some b) : tryBoard projected f = some b := by
  dsimp only [SeparatorRank.TripleRepeat.tryBoard] at old
  dsimp only [tryBoard]
  split at old <;> split <;> try contradiction
  exact finishBoard_retains old

attribute [local irreducible] solveTables ProjectedScopeBoard.board ScopeConsistency.tables DegreeTwoBatch.settle in
theorem tryBoard_poly (projected : Bool) : ComputableInPolyTime (tryBoard projected) F O := by
  let width := computableInPolyTime_all_length_le 3
  cases projected
  · exact width.ite (solveTables_poly.comp ScopeConsistency.tables_poly) (const none)
  · exact (width.ite (solveTables_poly.comp ProjectedScopeBoard.board_poly) (const none)).comp
      DegreeTwoBatch.settle_poly

def solve (f : Formula) : Option Bool :=
  (ProjectedAffine.solve f).orElse (fun _ => (tryBoard false f).orElse (fun _ => tryBoard true f))

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ => ProjectedAffine.solve_exact)
    (fun _ => orElse_sound (fun _ => tryBoard_exact) (fun _ => tryBoard_exact)) out

attribute [local irreducible] ProjectedAffine.solve tryBoard in
theorem solve_poly : ComputableInPolyTime solve F O :=
  orElse_poly ProjectedAffine.solve_poly (orElse_poly (tryBoard_poly false) (tryBoard_poly true))

def relativeFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (solve (wireQuotient q)).orElse (fun _ => ProjectedScopeBoard.projectionFirst d q)
  else none

theorem relativeFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : relativeFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold relativeFirst at out
  split at out
  · rename_i distinct
    exact orElse_sound (fun _ h => (solve_exact h).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
      (fun _ => ProjectedScopeBoard.projectionFirst_exact) out
  · contradiction

attribute [local irreducible] solve ProjectedScopeBoard.projectionFirst in
theorem relativeFirst_poly (d : Nat) : ComputableInPolyTime (relativeFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly (solve_poly.comp wireQuotient_poly)
    (ProjectedScopeBoard.projectionFirst_poly d)) (const none)

#print axioms newAttempt_exact
#print axioms finishBoard_retains
#print axioms solveTables_poly
#print axioms tryBoard_retains
#print axioms solve_exact
#print axioms solve_poly
#print axioms relativeFirst_exact
#print axioms relativeFirst_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection
