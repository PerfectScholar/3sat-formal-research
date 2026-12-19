import ResidualColourSignedTwins

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedTwin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect erase)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev F := encPair H Es
private abbrev T := encPair H (encPair V V)
private abbrev A := encPair H N
private abbrev C := encPair F E
private abbrev K := encPair F N
private abbrev Q := encPair H Es
private abbrev O := encOption H
private abbrev S := encPair B H
private abbrev D := encOption B

set_option maxHeartbeats 1800000

theorem boundary_poly : ComputableInPolyTime readBoundary T F := Erase.erase_poly.prod table_poly

theorem same_poly : ComputableInPolyTime (fun q : Boundary × Edge => same q.1 q.2.1 q.2.2) C B := by
  let ctx := fst C N
  let name := snd C N
  let odd := ctx.fst'.fst'
  let even := odd.fst'.prod ctx.fst'.snd'
  let u := ctx.snd'.fst'.prod name
  let v := ctx.snd'.snd'.prod name
  let one := beq (adjacent_poly.comp (odd.prod u)) (adjacent_poly.comp (odd.prod v))
  let two := beq (adjacent_poly.comp (even.prod u)) (adjacent_poly.comp (even.prod v))
  exact allWithInput (test := fun (q : Boundary × Edge) v =>
    (adjacent q.1.1 q.2.1 v == adjacent q.1.1 q.2.2 v) &&
      (adjacent (equality q.1) q.2.1 v == adjacent (equality q.1) q.2.2 v))
    (fst F E).fst'.fst' (bool_and' one two)

theorem match_name_poly : ComputableInPolyTime (fun q : Boundary × Nat => matchName q.1 q.2) K (encOption N) := by
  let ctx := fst K N
  let v := snd K N
  let test := same_poly.comp (ctx.fst'.prod (v.prod ctx.snd'))
  exact findWithInput (test := fun (q : Boundary × Nat) v => same q.1 v q.2)
    (fst F N).fst'.fst' test

theorem rep_poly : ComputableInPolyTime (fun q : Boundary × Nat => rep q.1 q.2) K N := by
  let v := snd F N
  let part := (fst F N).fst'.fst'
  exact (contains part v).ite (optionGetDWithInput match_name_poly v) v

theorem book_poly : ComputableInPolyTime book T Es := by
  let P := encPair V F
  let v := snd P N
  let colour := rep_poly.comp ((fst P N).snd'.prod v)
  let rows := mapWithInput (f := fun (p : List Nat × Boundary) x => (x,rep p.2 x)) (fst V F) (v.prod colour)
  exact rows.comp ((fst H (encPair V V)).fst'.prod boundary_poly)

theorem lookup_poly : ComputableInPolyTime (fun q : List Edge × Nat => lookup q.1 q.2) (encPair Es N) N := by
  let I := encPair Es N
  let f := fst Es N
  let v := snd Es N
  let pred := beq (snd I E).fst' (fst I E).snd'
  let found := findWithInput (test := fun (q : List Edge × Nat) row => row.1 == q.2) f pred
  exact (optionGetDWithInput found (v.prod v)).snd'

theorem stable_name_poly :
    ComputableInPolyTime (fun q : List Edge × Nat => stableName q.1 q.2) (encPair Es N) B :=
  beq lookup_poly (snd Es N)

theorem emit_poly : ComputableInPolyTime emit Q H := by
  let base := fst H Es
  let same := stable_name_poly.comp ((fst Q N).snd'.prod (snd Q N))
  let remains := filterWithInput (test := fun (q : Graph × List Edge) x => stableName q.2 x) base.fst' same
  let data := (fst Q E).snd'
  let e := snd Q E
  let u := lookup_poly.comp (data.prod e.fst')
  let v := lookup_poly.comp (data.prod e.snd')
  let edges := mapWithInput (f := fun (q : Graph × List Edge) (e : Edge) => (lookup q.2 e.1,lookup q.2 e.2))
    base.snd' (u.prod v)
  exact remains.prod edges

theorem finish_poly : ComputableInPolyTime finish Q O := by
  let test := stable_name_poly.comp ((fst Q N).snd'.prod (snd Q N))
  let anyMoved := anyWithInput (test := fun (q : Graph × List Edge) x => !stableName q.2 x)
    (fst H Es).fst' (bool_not.comp test)
  exact anyMoved.ite ((optionSome H).comp (PairQuotient.normalize_poly.comp emit_poly)) (const (encOut := O) none)

theorem choose_poly : ComputableInPolyTime choose T O :=
  finish_poly.comp ((fst H (encPair V V)).prod book_poly)

theorem attempt_poly : ComputableInPolyTime attempt A O :=
  (shape_poly.ite choose_poly (const (encOut := O) none)).comp Erase.inspect_poly

theorem scan_poly : ComputableInPolyTime scan H O :=
  findSome_poly (offer := fun g seed => attempt (g,seed)) (fst V Es) attempt_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  let keep := (const (encIn := S) (encOut := B) true).prod (snd B H)
  let next := (const (encIn := encPair S H) (encOut := B) false).prod (snd S H)
  let move := optionElimWithInput (body := fun (_ : Stage) g => (false,g))
    (scan_poly.comp (snd B H)) keep next
  exact ((fst B H).ite id' move).of_enc_eq (fun s => by
    cases flag : s.1 <;> cases hit : scan s.2 <;> simp [advance,flag,hit])

private theorem stage_bound {g : Graph} {s : Stage} (within : Within g s.2) :
    (S s).length ≤ (S (false,(g.1,PairQuotient.pool g.1))).length := by
  have flags : ∀ x y : Bool, (B x).length = (B y).length := by decide
  have names := length_encList_sublist N within.1
  have edges := length_encList_sublist E within.2
  change (encNames s.2.1).length ≤ (encNames g.1).length at names
  change (encEdges s.2.2).length ≤ (encEdges (PairQuotient.pool g.1)).length at edges
  simp only [length_encPair]
  rw [flags s.1 false]
  omega

theorem execute_poly : ComputableInPolyTime execute H H := by
  let init := (const (encIn := H) (encOut := B) false).prod PairQuotient.normalize_poly
  let count := (length_list N).comp (fst V Es)
  let cap := (const (encIn := H) (encOut := B) false).prod
    ((fst V Es).prod (PairQuotient.pool_poly.comp (fst V Es)))
  have work := (iterateWith_spec (step := fun _ s => advance s) (id' (encIn := H)) count init
    (advance_poly.comp (snd H S)) (fun g _ (s : Stage) => Within g s.2)
    initial_within (fun _ _ _ _ next => advance_within next)
    (size := fun g => (S (false,(g.1,PairQuotient.pool g.1))).length) cap.polyBounded_length
    (fun _ _ _ _ within => stage_bound within)).1
  exact (snd B H).comp work

def reducedAnswer (g : Graph) : Option Bool :=
  (Feedback.Pair.answerGraph g).orElse fun _ => BalancedPort.evaluate g

theorem reduced_answer_exact {g : Graph} {b : Bool} (result : reducedAnswer g = some b) :
    b = true ↔ Colourable g 3 := by
  cases h : Feedback.Pair.answerGraph g with
  | none => exact BalancedPort.evaluate_exact (by simpa [reducedAnswer,h] using result)
  | some b' =>
    have eq : b' = b := by simpa [reducedAnswer,h] using result
    subst b
    exact Feedback.Pair.answer_graph_exact h

theorem reduced_answer_poly : ComputableInPolyTime reducedAnswer H D :=
  (optionElimWithInput (body := fun (_ : Graph) bit => some bit)
    Feedback.Pair.answer_graph_poly BalancedPort.evaluate_poly ((optionSome B).comp (snd H B))).of_enc_eq
    (fun g => by cases found : Feedback.Pair.answerGraph g <;> simp [reducedAnswer,found])

def decision (q : Graph × Graph) : Option Bool :=
  if q.2.1.length < q.1.1.length then reducedAnswer q.2 else none

def answerGraph (g : Graph) : Option Bool := decision (g,execute g)

theorem answer_graph_exact {g : Graph} {b : Bool} (result : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  unfold answerGraph decision at result
  split at result
  · exact (reduced_answer_exact result).trans (by rw [execute_eq]; exact run_exact g)
  · contradiction

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D := by
  let a := length_list_binary' (fst H H).fst'
  let b := length_list_binary' (snd H H).fst'
  let gate := (binary_lt' b a).ite (reduced_answer_poly.comp (snd H H)) (const (encOut := D) none)
  exact (gate.comp (id'.prod execute_poly)).of_enc_eq (fun g => by
    by_cases smaller : (execute g).1.length < g.1.length <;> simp [answerGraph,decision,smaller])

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Feedback.Pair.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Feedback.Pair.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Feedback.Pair.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Feedback.Pair.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Feedback.Pair.solve_cnf_poly cap) ((optionSome B).comp (snd encCNF B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedTwin
