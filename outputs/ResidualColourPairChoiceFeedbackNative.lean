import ResidualColourPairChoiceFeedback

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect erase)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle build precedes)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev A := encPair H N
private abbrev L := CanonicalResidual.BatchBinary.encLit
private abbrev R := CanonicalResidual.BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev Q := encPair T O
private abbrev W := encPair T V
private abbrev J := encPair Q L
private abbrev S := encPair T R
private abbrev Z := encPair B R
private abbrev F := encPair T C
private abbrev D := encOption B
private abbrev X := XORSAT.encoding

set_option maxHeartbeats 2000000

theorem both_poly : ComputableInPolyTime (fun p : List Nat × Edge => both p.1 p.2) (encPair V E) B := by
  let vs := fst V E
  let e := snd V E
  exact bool_and' (contains vs e.fst') (contains vs e.snd')

theorem equation_poly (odd : Bool) : ComputableInPolyTime (equation odd) E (encAffineEquation N) :=
  encAffineEquation_mk_polyTime N (cons' (fst N N) (cons' (snd N N) (const (encOut := V) [])))
    (const (encOut := B) odd)

theorem system_poly : ComputableInPolyTime (fun p : Pattern × List Nat => system p.1 p.2) W X := by
  let base := fst T V
  let edges := (snd V Es).comp (Erase.erase_poly.comp base)
  let pairs := table_poly.comp base
  let test := both_poly.comp ((fst W E).snd'.prod (snd W E))
  let odd := filterWithInput (test := fun (p : Pattern × List Nat) e => both p.2 e) edges test
  let even := filterWithInput (test := fun (p : Pattern × List Nat) e => both p.2 e) pairs test
  exact listAppend' ((map (equation_poly true)).comp odd) ((map (equation_poly false)).comp even)

theorem clashes_poly : ComputableInPolyTime (fun p : Pattern × List Nat => clashes p.1 p.2) W B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp system_poly)

theorem under_poly : ComputableInPolyTime
    (fun p : (Pattern × Oracle) × Lit => under p.1.1 p.1.2 p.2) J V := by
  let names := (fst V Es).comp (Erase.erase_poly.comp (fst Q L).fst')
  let ctx := fst J N
  let target := (snd J N).prod (const (encOut := B) false)
  let test := GuardImplicationTable.precedes_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.prod target))
  exact filterWithInput (test := fun (p : (Pattern × Oracle) × Lit) v => precedes p.1.2 p.2 (v,false))
    names test

theorem always_poly : ComputableInPolyTime (fun p : Pattern × Oracle => always p.1 p.2) Q V := by
  let names := (fst V Es).comp (Erase.erase_poly.comp (fst T O))
  let test := (forced_poly false).comp ((fst Q N).snd'.prod (snd Q N))
  exact filterWithInput (test := fun (p : Pattern × Oracle) v => forced p.2 v false) names test

theorem trial_poly : ComputableInPolyTime (fun p : (Pattern × Oracle) × Lit => trial p.1.1 p.1.2 p.2) J B :=
  (clashes_poly.comp ((fst Q L).fst'.prod under_poly)).of_enc_eq (fun _ => rfl)

theorem dead_poly : ComputableInPolyTime (fun p : Pattern × Oracle => dead p.1 p.2) Q B :=
  (bool_or' (snd T O).fst' (clashes_poly.comp ((fst T O).prod always_poly))).of_enc_eq (fun _ => rfl)

theorem pool_poly : ComputableInPolyTime pool T R := by
  let v := snd T N
  let first := v.prod (const (encOut := B) false)
  let last := v.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : Pattern) u => [(u,false),(u,true)])
    ((fst V Es).comp Erase.erase_poly) (cons' first (cons' last (const (encOut := R) [])))

theorem augment_poly : ComputableInPolyTime (fun q : Pattern × Clause Nat => augment q.1 q.2) S C := by
  let neg := (fst N B).prod (bool_not.comp (snd N B))
  let unit := cons' neg (const (encOut := R) [])
  exact listAppend' (frame_poly.comp (fst T R)) ((map unit).comp (snd T R))

theorem tick_poly : ComputableInPolyTime (fun q : Pattern × Clause Nat => tick q.1 q.2) S R := by
  let K := encPair S O
  let current := (fst S O).snd'
  let catalogue := pool_poly.comp (fst S O).fst'
  let here := fst K L
  let l := snd K L
  let known := contains here.fst'.snd' l
  let probe := trial_poly.comp (((here.fst'.fst').prod here.snd').prod l)
  let collect := filterWithInput (test := fun (q : (Pattern × Clause Nat) × Oracle) l =>
    q.1.2.contains l || trial q.1.1 q.2 l) catalogue (bool_or' known probe)
  let global := dead_poly.comp ((fst S O).fst'.prod (snd S O))
  let evolve := (global.ite catalogue collect).comp (id'.prod (GuardImplicationTable.build_poly.comp augment_poly))
  exact (beq (snd T R) (pool_poly.comp (fst T R))).ite (snd T R) evolve

theorem advance_poly : ComputableInPolyTime (fun p : Pattern × State => advance p.1 p.2) (encPair T Z) Z := by
  let old := (snd T Z).snd'
  let updated := tick_poly.comp ((fst T Z).prod old)
  let test := (beq (snd R R) (fst R R)).prod (snd R R)
  exact ((snd T Z).fst'.ite (snd T Z) (test.comp (old.prod updated))).of_enc_eq (fun _ => rfl)

theorem execute_poly : ComputableInPolyTime execute T R := by
  have size := pool_poly.polyBounded_length
  have grows (p : Pattern) (s : State) : (Z (advance p s)).length ≤ (Z s).length + (R (pool p)).length := by
    by_cases done : s.1 = true
    · simp [advance,done]
    · have len := length_encList_sublist L (tick_sublist p s.2)
      change (R (tick p s.2)).length ≤ (R (pool p)).length at len
      have flags : ∀ x y : Bool, (B x).length = (B y).length := by decide
      rw [advance,ite_eq_right done]
      simp only [length_encPair]
      rw [flags (tick p s.2 == s.2) s.1]
      omega
  exact (snd B R).comp (iterateWith_of_bounded_growth (step := advance) (id' (encIn := T))
    ((length_list L).comp pool_poly) (const (encOut := Z) (false,[])) advance_poly size grows)

theorem assignment_outside_poly : ComputableInPolyTime
    (fun p : Pattern × CNF Nat => outside p.1 (TwoSAT.assignment p.2)) F V := by
  let names := (fst V Es).comp (Erase.erase_poly.comp (fst T C))
  let a := TwoSAT.computableInPolyTime_assignment.comp ((fst F N).snd'.prod (snd F N))
  exact filterWithInput (test := fun (p : Pattern × CNF Nat) v => !TwoSAT.assignment p.2 v)
    names (bool_not.comp a)

theorem finish_poly : ComputableInPolyTime (fun p : Pattern × CNF Nat => finish p.1 p.2) F D := by
  let deadCheck := dead_poly.comp ((fst T C).prod (GuardImplicationTable.build_poly.comp (snd T C)))
  let sys := system_poly.comp ((fst T C).prod assignment_outside_poly)
  let sat := XORSAT.computableInPolyTime_solve.comp sys
  exact deadCheck.ite (const (encOut := D) (some false))
    (sat.ite (const (encOut := D) (some true)) (const (encOut := D) none))

theorem attempt_poly : ComputableInPolyTime attempt A D := by
  let all := augment_poly.comp (id'.prod execute_poly)
  let finish := finish_poly.comp (id'.prod all)
  exact (shape_poly.ite finish (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Choice.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Choice.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Choice.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Choice.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Choice.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback
