import ResidualChoiceReservationRank
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationRank

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev M := encPair encUnary encOptionLabel
private abbrev E := encPair M M
private abbrev ES := encList E
private abbrev EC := encPair encUnary BatchBinary.encLit
private abbrev Row := encList EC
private abbrev Rows := encList Row
private abbrev Ids := encList encUnary
private abbrev Query := (Input × Pair) × Nat
private abbrev encQuery := encPair (encPair Q E) encUnary

private theorem spare_poly : ComputableInPolyTime spare encUnary EC :=
  (const 0).prod (unary_to_binary.prod (const true))

private theorem spares_poly : ComputableInPolyTime spares encUnary Row :=
  (ComputableInPolyTime.map spare_poly).comp ComputableInPolyTime.range

theorem planProbe_poly : ComputableInPolyTime (fun p : (Input × Plan) × Nat => planProbe p.1.1 p.1.2 p.2)
    (encPair (encPair Q ES) encUnary) encBool := by
  let original := reserved_poly.comp (fst (encPair Q ES) encUnary)
  let quota := snd (encPair Q ES) encUnary
  let board := encPair Row Rows
  let arg := fst board Row
  let row := snd board Row
  have add := listAppend' arg.fst' row
  have pad := mapWithInput (f := fun (p : List SemanticSupport.ChoiceMatching.Choice ×
    SemanticSupport.ChoiceMatching.Lists) row => p.1 ++ row) (snd Row Rows) add
  have built := pad.comp ((spares_poly.comp quota).prod original)
  exact SemanticSupport.ChoiceMatching.decideMatch_poly.comp built

set_option maxHeartbeats 1500000 in
theorem probe_poly : ComputableInPolyTime (fun p : Query => probe p.1.1 p.1.2 p.2) encQuery encBool := by
  let data := fst (encPair Q E) encUnary
  let one := cons' data.snd' (const (encOut := ES) [])
  exact planProbe_poly.comp ((data.fst'.prod one).prod (snd (encPair Q E) encUnary))

private theorem candidates_query_poly :
    ComputableInPolyTime (fun p : Input × Nat => HallProbe.candidates p.1 p.2) (encPair Q encUnary) ES := by
  let data := encPair Ids ES
  let inside := (fst data E).fst'
  let pair := snd data E
  have keep := bool_and' (contains inside pair.fst'.fst') (contains inside pair.snd'.fst')
  have filter := filterWithInput (test := fun (p : List Nat × List Pair) e =>
    p.1.contains e.1.1 && p.1.contains e.2.1) (snd Ids ES) keep
  exact filter.comp (HallProbe.core_query_poly.prod (pool_poly.comp (fst Q encUnary)))

/-- The filter is uniform even with a variable unary deficit, before any reservation search. -/
theorem viable_query_poly : ComputableInPolyTime (fun p : Input × Nat => viable p.1 p.2)
    (encPair Q encUnary) ES := by
  let args := fst (encPair Q encUnary) E
  let pair := snd (encPair Q encUnary) E
  have limit := unary_sub' args.snd' (const 1)
  have test := probe_poly.comp ((args.fst'.prod pair).prod limit)
  exact filterWithInput (test := fun (p : Input × Nat) e => probe p.1 e (p.2-1)) candidates_query_poly test

set_option maxHeartbeats 1000000 in
theorem viable_poly (d : Nat) : ComputableInPolyTime (fun q => viable q d) Q ES := by
  have run := viable_query_poly.comp ((id' (encIn := Q)).prod (const (encOut := encUnary) d))
  exact run.of_enc_eq (fun _ => rfl)

theorem search_poly (d : Nat) : ComputableInPolyTime (fun q => search q d) Q encBool := by
  by_cases small : d = 1
  · have scan := anyWithInput (test := fun q e => probe q e 0) (HallProbe.candidates_poly d)
      (probe_poly.comp ((id' (encIn := encPair Q E)).prod (const 0)))
    exact scan.of_enc_eq (fun q => by simp [search,small])
  · have run := (searchWith_poly d).comp (id'.prod (viable_poly d))
    exact run.of_enc_eq (fun q => by simp [search,small])

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption encBool) := measured_poly cap search_poly

def solveTrimmed (cap : Nat) (q : Input) : Option Bool := solve cap (HallProbe.Induced.trim q)

theorem solveTrimmed_same {q : Input} (shape : Shape q) (cap : Nat) : solveTrimmed cap q = Deficit.solve cap q :=
  (solve_same (HallProbe.Induced.trim_shape shape) cap).trans (HallProbe.Induced.solveTrim_same shape cap)

theorem solveTrimmed_poly (cap : Nat) : ComputableInPolyTime (solveTrimmed cap) Q (encOption encBool) :=
  (solve_poly cap).comp HallProbe.Induced.trim_poly

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationRank
