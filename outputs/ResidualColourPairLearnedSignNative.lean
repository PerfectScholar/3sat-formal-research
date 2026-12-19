import ResidualColourPairLearnedQuotient

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open SignedTwin (Boundary equality)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle)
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
private abbrev X := XORSAT.encoding
private abbrev R := encPair E (encPair B B)
private abbrev Rs := encList R
private abbrev M := encPair F (encPair O X)
private abbrev P := encPair M E
private abbrev D := encOption B

set_option maxHeartbeats 1900000

theorem binary_poly : ComputableInPolyTime binary T C :=
  Feedback.Pair.premise_poly.comp (id'.prod Feedback.Pair.execute_poly)

theorem under_off_poly :
    ComputableInPolyTime (fun q : (Pattern × Oracle) × Edge => underOff q.1.1 q.1.2 q.2) (encPair U E) V := by
  let e := snd U E
  let b := fst U E
  let first := e.fst'.prod (const (encOut := B) false)
  let last := e.snd'.prod (const (encOut := B) false)
  exact listAppend' (Feedback.under_poly.comp (b.prod first)) (Feedback.under_poly.comp (b.prod last))

theorem parity_poly :
    ComputableInPolyTime (fun q : (Pattern × Oracle) × Edge => parity q.1.1 q.1.2 q.2) (encPair U E) X :=
  Feedback.system_poly.comp ((fst U E).fst'.prod under_off_poly)

theorem forbids_poly (different : Bool) :
    ComputableInPolyTime (fun q : XORSAT.System × Edge => forbids q.1 q.2 different) (encPair X E) B := by
  let add := cons' ((Feedback.equation_poly different).comp (snd X E)) (fst X E)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp add)

theorem no_members_poly :
    ComputableInPolyTime (fun q : Oracle × Edge => noMembers q.1 q.2) (encPair O E) B := by
  let e := snd O E
  let a := e.fst'.prod (const (encOut := B) true)
  let b := e.snd'.prod (const (encOut := B) false)
  exact GuardImplicationTable.precedes_poly.comp ((fst O E).prod (a.prod b))

theorem no_nonmembers_poly :
    ComputableInPolyTime (fun q : Oracle × Edge => noNonmembers q.1 q.2) (encPair O E) B := by
  let e := snd O E
  let a := e.fst'.prod (const (encOut := B) false)
  let b := e.snd'.prod (const (encOut := B) true)
  exact GuardImplicationTable.precedes_poly.comp ((fst O E).prod (a.prod b))

theorem mark_poly :
    ComputableInPolyTime (fun q : (Boundary × (Oracle × XORSAT.System)) × Edge =>
      mark q.1.1 q.1.2.1 q.1.2.2 q.2) P (encPair B B) := by
  let context := fst M E
  let e := snd M E
  let odd := context.fst'.fst'
  let even := odd.fst'.prod context.fst'.snd'
  let oracle := context.snd'.fst'.prod e
  let signs := context.snd'.snd'.prod e
  let bothOn := no_members_poly.comp oracle
  let bothOff := no_nonmembers_poly.comp oracle
  let forbidEven := (forbids_poly false).comp signs
  let forbidOdd := (forbids_poly true).comp signs
  let oddKnown := adjacent_poly.comp (odd.prod e)
  let evenKnown := adjacent_poly.comp (even.prod e)
  exact (bool_or' oddKnown (bool_and' bothOn (bool_or' bothOff forbidEven))).prod
    (bool_or' (bool_or' evenKnown bothOff) forbidOdd)

attribute [local irreducible] parity in
theorem flags_poly : ComputableInPolyTime
    (fun q : (Pattern × Oracle) × Edge => flags q.1.1 q.1.2 q.2) (encPair U E) (encPair B B) := by
  let q := fst U E
  let shadow := SignedTwin.boundary_poly.comp q.fst'
  let rem := q.snd'.prod parity_poly
  exact (mark_poly.comp ((shadow.prod rem).prod (snd U E))).of_enc_eq (fun _ => rfl)

theorem rows_poly : ComputableInPolyTime (fun q : Pattern × Oracle => rows q.1 q.2) U Rs := by
  let names := (fst V Es).comp (Erase.erase_poly.comp (fst T O))
  let pairs := PairQuotient.pool_poly.comp names
  exact mapWithInput (f := fun (q : Pattern × Oracle) e => (e,flags q.1 q.2 e)) pairs
    ((snd U E).prod flags_poly)

theorem odd_list_poly : ComputableInPolyTime oddList Rs Es :=
  (map (fst E (encPair B B))).comp (filter (snd E (encPair B B)).fst')

theorem even_list_poly : ComputableInPolyTime evenList Rs Es :=
  (map (fst E (encPair B B))).comp (filter (snd E (encPair B B)).snd')

theorem fill_poly : ComputableInPolyTime (fun q : List Nat × Rows => fill q.1 q.2) (encPair V Rs) F := by
  let rs := snd V Rs
  exact ((fst V Rs).prod (odd_list_poly.comp rs)).prod (even_list_poly.comp rs)

attribute [local irreducible] rows binary in
theorem learned_poly : ComputableInPolyTime learned T F := by
  let sites := (fst V Es).comp Erase.erase_poly
  let table := GuardImplicationTable.build_poly.comp binary_poly
  let data := rows_poly.comp (id'.prod table)
  exact (fill_poly.comp (sites.prod data)).of_enc_eq (fun _ => rfl)

theorem book_poly : ComputableInPolyTime book T Es := by
  let Q := encPair F V
  let P := encPair V Q
  let x := snd P N
  let args := ((fst H (encPair V V)).fst').prod
    ((id'.prod SignedDominance.roots_poly).comp learned_poly)
  let value := SignedDominance.rep_with_poly.comp ((fst P N).snd'.prod x)
  let emit := mapWithInput (f := fun (p : List Nat × (Boundary × List Nat)) x =>
    (x,SignedDominance.repWith p.2.1 p.2.2 x)) (fst V Q) (x.prod value)
  exact emit.comp args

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

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => SignedDominance.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact SignedDominance.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : SignedDominance.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (SignedDominance.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (SignedDominance.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign
