import ResidualColourPairSharedParity

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.SharedParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open SignedTwin (Boundary equality)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle encRows)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev A := encPair H N
private abbrev F := encPair H Es
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev U := encPair T O
private abbrev L := CanonicalResidual.BatchBinary.encLit
private abbrev R := CanonicalResidual.BatchBinary.encRow
private abbrev J := encPair V E
private abbrev Js := encList J
private abbrev K := encList V
private abbrev Cs := encList (encPair V O)
private abbrev Rs := encList (encPair E (encPair B B))
private abbrev D := encOption B

set_option maxHeartbeats 1900000

theorem pair_clauses_poly (different : Bool) : ComputableInPolyTime (pairClauses different) E C := by
  let x := fst N N
  let y := snd N N
  let tail (v : Bool) := cons' (y.prod (const (encOut := B) v)) (const (encOut := R) [])
  let positive := cons' (x.prod (const (encOut := B) true)) (tail different)
  let negative := cons' (x.prod (const (encOut := B) false)) (tail (!different))
  exact cons' positive (cons' negative (const (encOut := C) []))

theorem parity_cnf_poly : ComputableInPolyTime (fun q : Pattern × List Nat => parityCNF q.1 q.2) (encPair T V) C := by
  let W := encPair T V
  let pattern := fst T V
  let older := (snd V Es).comp (Erase.erase_poly.comp pattern)
  let table := table_poly.comp pattern
  let test := Feedback.both_poly.comp ((fst W E).snd'.prod (snd W E))
  let odd := filterWithInput (test := fun (s : Pattern × List Nat) e => Feedback.both s.2 e) older test
  let even := filterWithInput (test := fun (s : Pattern × List Nat) e => Feedback.both s.2 e) table test
  exact listAppend'
    (flatMapWithInput (f := fun (_ : Pattern × List Nat) e => pairClauses true e) odd
      ((pair_clauses_poly true).comp (snd W E)))
    (flatMapWithInput (f := fun (_ : Pattern × List Nat) e => pairClauses false e) even
      ((pair_clauses_poly false).comp (snd W E)))

theorem query_poly (different : Bool) :
    ComputableInPolyTime (fun q : Oracle × Edge => query q.1 q.2 different) (encPair O E) B := by
  let e := snd O E
  let a := e.fst'.prod (const (encOut := B) false)
  let b := e.snd'.prod (const (encOut := B) (!different))
  exact GuardImplicationTable.precedes_poly.comp ((fst O E).prod (a.prod b))

theorem key_of_poly : ComputableInPolyTime (fun q : List Nat × List Nat => keyOf q.1 q.2) (encPair V V) V :=
  filterWithInput (test := fun (q : List Nat × List Nat) v => q.2.contains v)
    (fst V V) (contains (fst (encPair V V) N).snd' (snd (encPair V V) N))

theorem request_poly : ComputableInPolyTime (fun q : (List Nat × GuardImplicationTable.Rows) × Edge =>
    request q.1.1 q.1.2 q.2) (encPair (encPair V encRows) E) J := by
  let Q := encPair V encRows
  let q := fst Q E
  let edge := snd Q E
  let one := edge.fst'.prod (const (encOut := B) false)
  let two := edge.snd'.prod (const (encOut := B) false)
  let lists := Feedback.Pair.combined_poly.comp (q.snd'.prod (one.prod two))
  exact (key_of_poly.comp (q.fst'.prod lists)).prod edge

theorem requests_poly : ComputableInPolyTime (fun q : Pattern × Oracle => requests q.1 q.2) U Js := by
  let Q := encPair V encRows
  let own := (fst V Es).comp (Erase.erase_poly.comp (fst T O))
  let pairs := PairQuotient.pool_poly.comp (fst V encRows)
  let make := mapWithInput (f := fun (q : List Nat × GuardImplicationTable.Rows) e => request q.1 q.2 e)
    pairs request_poly
  exact (make.comp (own.prod Feedback.Pair.book_poly)).of_enc_eq (fun _ => rfl)

theorem keys_poly : ComputableInPolyTime keys Js K :=
  (AutarkyProfile.dedup_poly V).comp (map (fst V E))

theorem cache_poly :
    ComputableInPolyTime (fun q : Pattern × List (List Nat) => cache q.1 q.2) (encPair T K) Cs := by
  let data := fst (encPair T K) V
  let k := snd (encPair T K) V
  let formula := parity_cnf_poly.comp (data.fst'.prod k)
  let entry := k.prod (GuardImplicationTable.build_poly.comp formula)
  exact mapWithInput (f := fun (q : Pattern × List (List Nat)) off =>
    (off,GuardImplicationTable.build (parityCNF q.1 off))) (snd T K) entry

theorem lookup_poly :
    ComputableInPolyTime (fun q : Cache × List Nat => lookup q.1 q.2) (encPair Cs V) O := by
  let X := encPair Cs V
  let Row := encPair V O
  let item := snd X Row
  let target := (fst X Row).snd'
  let found := findWithInput (test := fun (q : Cache × List Nat) r => r.1 == q.2)
    (fst Cs V) (beq item.fst' target)
  let default := (snd Cs V).prod (const (encOut := O) (false,[]))
  exact (optionGetDWithInput found default).snd'

theorem mark_poly : ComputableInPolyTime (fun q : (Boundary × (Oracle × Oracle)) × Edge =>
    mark q.1.1 q.1.2.1 q.1.2.2 q.2) (encPair (encPair F (encPair O O)) E) (encPair B B) := by
  let P := encPair F (encPair O O)
  let context := fst P E
  let e := snd P E
  let odd := context.fst'.fst'
  let even := odd.fst'.prod context.fst'.snd'
  let oracle := context.snd'.fst'.prod e
  let signs := context.snd'.snd'.prod e
  let noOn := LearnedSign.no_members_poly.comp oracle
  let noOff := LearnedSign.no_nonmembers_poly.comp oracle
  let oddKnown := adjacent_poly.comp (odd.prod e)
  let evenKnown := adjacent_poly.comp (even.prod e)
  let denyEquality := (query_poly false).comp signs
  let denyDifference := (query_poly true).comp signs
  exact (bool_or' oddKnown (bool_and' noOn (bool_or' noOff denyEquality))).prod
    (bool_or' (bool_or' evenKnown noOff) denyDifference)

theorem record_poly : ComputableInPolyTime (fun q : Boundary × (Oracle × (Cache × List Request)) =>
    record q.1 q.2.1 q.2.2.1 q.2.2.2) (encPair F (encPair O (encPair Cs Js))) Rs := by
  let P := encPair F (encPair O (encPair Cs Js))
  let q := fst P J
  let t := snd P J
  let tint := lookup_poly.comp (q.snd'.snd'.fst'.prod t.fst')
  let env := q.fst'.prod (q.snd'.fst'.prod tint)
  let tag := mark_poly.comp (env.prod t.snd')
  exact mapWithInput (f := fun (q : Boundary × (Oracle × (Cache × List Request))) t =>
    (t.2,mark q.1 q.2.1 (lookup q.2.2.1 t.1) t.2)) (snd F (encPair O (encPair Cs Js))).snd'.snd'
    (t.snd'.prod tag)

theorem rows_poly : ComputableInPolyTime (fun q : Pattern × Oracle => rows q.1 q.2) U Rs := by
  let q := fst U Js
  let list := snd U Js
  let unique := keys_poly.comp list
  let book := cache_poly.comp (q.fst'.prod unique)
  let boundary := SignedTwin.boundary_poly.comp q.fst'
  let inputs := boundary.prod (q.snd'.prod (book.prod list))
  exact (record_poly.comp (inputs.comp (id'.prod requests_poly))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] rows binary in
theorem learned_poly : ComputableInPolyTime learned T F := by
  let names := (fst V Es).comp Erase.erase_poly
  let aux := GuardImplicationTable.build_poly.comp binary_poly
  let data := rows_poly.comp (id'.prod aux)
  exact (LearnedSign.fill_poly.comp (names.prod data)).of_enc_eq (fun _ => rfl)

def book (p : Pattern) : List Edge :=
  let b := learned p
  let ps := SignedDominance.roots b
  p.1.1.map fun x => (x,SignedDominance.repWith b ps x)

def choose (p : Pattern) : Option Graph := SignedTwin.finish (p.1,book p)

def attempt (q : Graph × Nat) : Option Graph :=
  let p := inspect q
  if shape p then choose p else none

def scan (g : Graph) : Option Graph :=
  let h := PairQuotient.normalize g
  h.1.findSome? fun v => attempt (h,v)

def answerGraph (g : Graph) : Option Bool := (scan g).bind SignedTwin.reducedAnswer

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => SignedDominance.solveCNF cap f

theorem book_eq (p : Pattern) : book p = LearnedSign.book p := by
  simp only [book,LearnedSign.book,learned_eq]

theorem attempt_eq (q : Graph × Nat) : attempt q = LearnedSign.attempt q := by
  simp only [attempt,LearnedSign.attempt,choose,LearnedSign.choose,book_eq]

theorem scan_eq (g : Graph) : scan g = LearnedSign.scan g := by
  simp only [scan,LearnedSign.scan,attempt_eq]

theorem solve_cnf_eq (cap : Nat) (f : CNF Nat) : solveCNF cap f = LearnedSign.solveCNF cap f := by
  simp only [solveCNF,LearnedSign.solveCNF,answerGraph,LearnedSign.answerGraph,scan_eq]

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  rw [solve_cnf_eq] at result
  exact LearnedSign.solve_cnf_exact result

theorem book_poly : ComputableInPolyTime book T Es := by
  let Q := encPair F V
  let P := encPair V Q
  let x := snd P N
  let args := ((fst H (encPair V V)).fst').prod
    ((id'.prod SignedDominance.roots_poly).comp learned_poly)
  let value := SignedDominance.rep_with_poly.comp ((fst P N).snd'.prod x)
  let emit := mapWithInput (f := fun (p : List Nat × (Boundary × List Nat)) x =>
    (x,SignedDominance.repWith p.2.1 p.2.2 x)) (fst V Q) (x.prod value)
  exact (emit.comp args).of_enc_eq (fun _ => rfl)

theorem choose_poly : ComputableInPolyTime choose T (encOption H) :=
  SignedTwin.finish_poly.comp ((fst H (encPair V V)).prod book_poly)

theorem attempt_poly : ComputableInPolyTime attempt A (encOption H) :=
  (shape_poly.ite choose_poly (const (encOut := encOption H) none)).comp Erase.inspect_poly

theorem scan_poly : ComputableInPolyTime scan H (encOption H) :=
  (findSome_poly (offer := fun h v => attempt (h,v)) (fst V Es) attempt_poly).comp PairQuotient.normalize_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  (optionElimWithInput (body := fun (_ : Graph) out => SignedTwin.reducedAnswer out)
    scan_poly (const (encOut := D) none) (SignedTwin.reduced_answer_poly.comp (snd H H))).of_enc_eq
    (fun g => by cases found : scan g <;> simp [answerGraph,found])

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (SignedDominance.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.SharedParity
