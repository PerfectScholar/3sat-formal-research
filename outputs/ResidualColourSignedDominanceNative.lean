import ResidualColourSignedDominance

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedDominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open SignedTwin (Boundary equality)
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
private abbrev Q := encPair F V
private abbrev O := encOption H
private abbrev S := encPair B H
private abbrev D := encOption B

set_option maxHeartbeats 2000000

private theorem raw_even_poly :
    ComputableInPolyTime (fun q : Boundary × Edge => adjacent (equality q.1) q.2.1 q.2.2) C B :=
  adjacent_poly.comp (((fst F E).fst'.fst'.prod (fst F E).snd').prod (snd F E))

theorem closed_even_poly :
    ComputableInPolyTime (fun q : Boundary × Edge => closedEven q.1 q.2.1 q.2.2) C B :=
  bool_or' (beq (snd F E).fst' (snd F E).snd') raw_even_poly

theorem proper_even_poly :
    ComputableInPolyTime (fun q : Boundary × Edge => properEven q.1 q.2.1 q.2.2) C B :=
  bool_and' (bool_not.comp (beq (snd F E).fst' (snd F E).snd')) raw_even_poly

theorem covers_poly : ComputableInPolyTime (fun q : Boundary × Edge => covers q.1 q.2.1 q.2.2) C B := by
  let ctx := fst C N
  let name := snd C N
  let odd := ctx.fst'.fst'
  let a := ctx.snd'.fst'.prod name
  let c := ctx.snd'.snd'.prod name
  let requiredOdd := adjacent_poly.comp (odd.prod c)
  let offeredOdd := adjacent_poly.comp (odd.prod a)
  let requiredEven := proper_even_poly.comp (ctx.fst'.prod c)
  let offeredEven := closed_even_poly.comp (ctx.fst'.prod a)
  let scope := (fst F E).fst'.fst'
  let scan := allWithInput (test := fun (q : Boundary × Edge) v =>
    (!adjacent q.1.1 q.2.2 v || adjacent q.1.1 q.2.1 v) &&
      (!properEven q.1 q.2.2 v || closedEven q.1 q.2.1 v)) scope
    (bool_and' (bool_or' (bool_not.comp requiredOdd) offeredOdd) (bool_or' (bool_not.comp requiredEven) offeredEven))
  exact bool_and' (bool_and' (contains scope (snd F E).fst') (contains scope (snd F E).snd')) scan

theorem maximal_poly : ComputableInPolyTime (fun q : Boundary × Nat => maximal q.1 q.2) K B := by
  let q := fst K N
  let v := snd K N
  let b := q.fst'
  let x := q.snd'
  let can := covers_poly.comp (b.prod (v.prod x))
  let reverse := covers_poly.comp (b.prod (x.prod v))
  exact allWithInput (test := fun (q : Boundary × Nat) v => !covers q.1 v q.2 || covers q.1 q.2 v)
    (fst F N).fst'.fst' (bool_or' (bool_not.comp can) reverse)

theorem roots_poly : ComputableInPolyTime roots F V :=
  filterWithInput (test := maximal) (fst H Es).fst' maximal_poly

theorem first_above_poly :
    ComputableInPolyTime (fun q : (Boundary × List Nat) × Nat => firstAbove q.1.1 q.1.2 q.2)
      (encPair Q N) (encOption N) := by
  let I := encPair Q N
  let q := fst I N
  let v := snd I N
  let test := covers_poly.comp (q.fst'.fst'.prod (v.prod q.snd'))
  exact findWithInput (test := fun (s : (Boundary × List Nat) × Nat) v => covers s.1.1 v s.2)
    (fst Q N).snd' test

theorem rep_with_poly :
    ComputableInPolyTime (fun q : (Boundary × List Nat) × Nat => repWith q.1.1 q.1.2 q.2)
      (encPair Q N) N := by
  let names := (fst Q N).fst'.fst'.fst'
  let x := snd Q N
  exact (contains names x).ite (optionGetDWithInput first_above_poly x) x

theorem book_poly : ComputableInPolyTime book T Es := by
  let P := encPair V Q
  let x := snd P N
  let args := ((fst H (encPair V V)).fst').prod
    ((id'.prod roots_poly).comp SignedTwin.boundary_poly)
  let value := rep_with_poly.comp ((fst P N).snd'.prod x)
  let one := mapWithInput (f := fun (p : List Nat × (Boundary × List Nat)) x =>
    (x,repWith p.2.1 p.2.2 x)) (fst V Q) (x.prod value)
  exact one.comp args

theorem choose_poly : ComputableInPolyTime choose T O :=
  SignedTwin.finish_poly.comp ((fst H (encPair V V)).prod book_poly)

theorem attempt_poly : ComputableInPolyTime attempt A O :=
  (PairBank.shape_poly.ite choose_poly (const (encOut := O) none)).comp Erase.inspect_poly

theorem scan_poly : ComputableInPolyTime scan H O :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  let keep := (const (encIn := S) (encOut := B) true).prod (snd B H)
  let next := (const (encIn := encPair S H) (encOut := B) false).prod (snd S H)
  let move := optionElimWithInput (body := fun (_ : Stage) g => (false,g))
    (scan_poly.comp (snd B H)) keep next
  exact ((fst B H).ite id' move).of_enc_eq (fun s => by
    cases flag : s.1 <;> cases hit : scan s.2 <;> simp [advance,flag,hit])

private theorem stage_bound {g : Graph} {s : Stage} (within : SignedTwin.Within g s.2) :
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
    (advance_poly.comp (snd H S)) (fun g _ (s : Stage) => SignedTwin.Within g s.2)
    SignedTwin.initial_within (fun _ _ _ _ next => advance_within next)
    (size := fun g => (S (false,(g.1,PairQuotient.pool g.1))).length) cap.polyBounded_length
    (fun _ _ _ _ within => stage_bound within)).1
  exact (snd B H).comp work

def answerGraph (g : Graph) : Option Bool := SignedTwin.decision (g,execute g)

theorem answer_graph_exact {g : Graph} {b : Bool} (result : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  unfold answerGraph SignedTwin.decision at result
  split at result
  · exact (SignedTwin.reduced_answer_exact result).trans (by rw [execute_eq]; exact run_exact g)
  · contradiction

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D := by
  let a := length_list_binary' (fst H H).fst'
  let b := length_list_binary' (snd H H).fst'
  let gate := (binary_lt' b a).ite (SignedTwin.reduced_answer_poly.comp (snd H H)) (const (encOut := D) none)
  exact (gate.comp (id'.prod execute_poly)).of_enc_eq (fun g => by
    by_cases smaller : (execute g).1.length < g.1.length <;> simp [answerGraph,SignedTwin.decision,smaller])

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => SignedTwin.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact SignedTwin.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : SignedTwin.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (SignedTwin.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (SignedTwin.solve_cnf_poly cap) ((optionSome B).comp (snd encCNF B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.SignedDominance
