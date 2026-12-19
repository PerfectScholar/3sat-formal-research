import ResidualChoiceHallSearch
import ResidualChoiceDeficitNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ChoiceMatching (Lists decideMatch decideMatch_poly)

private abbrev Q := ClassRelaxation.encInput
private abbrev V := encVertex
private abbrev Row := encList (encPair encUnary BatchBinary.encLit)
private abbrev Rows := encList Row
private abbrev EP := encPair (encPair encUnary encOptionLabel) (encPair encUnary encOptionLabel)
private abbrev Es := encList EP
private abbrev Ids := encList encUnary

theorem core_query_poly : ComputableInPolyTime (fun p : Input × Nat => core p.1 p.2)
    (encPair Q encUnary) Ids := by
  let board := encPair Rows encUnary
  let data := fst board encUnary
  let index := snd board encUnary
  have ticketRow := cons' (ticket_poly.comp data.snd') (const [])
  have copy := listSetWithInput Row data.fst' index ticketRow
  have values := unary_range' ((length_list Row).comp (fst Rows encUnary))
  have scan := filterWithInput (test := fun (r : Lists × Nat) j => decideMatch (r.1.set j [ticket r.2]))
    values (decideMatch_poly.comp copy)
  let d := snd Q encUnary
  have count := unary_sub' d (const 1)
  have base := (padded_poly.prod (snd Q encUnary)).comp ((fst Q encUnary).prod count)
  have program := (beq d (const 0)).ite (const (encOut := Ids) []) (scan.comp base)
  exact program.of_enc_eq (fun p => by
    by_cases h : p.2 = 0
    · simp [core,h]
    · simp [core,h,padded,Function.comp_def]
      rfl)

theorem core_poly (d : Nat) : ComputableInPolyTime (fun q => core q d) Q Ids :=
  core_query_poly.comp (id'.prod (const d))

theorem fullCore_poly : ComputableInPolyTime fullCore Q Ids := by
  let blocks := (fst (encInstance V) (encList encOptionLabel)).fst'
  have bound := (length_list (encList V)).comp blocks
  have d := measure_query_poly.comp (id'.prod bound)
  have picked := optionMapWithInput (f := core) d core_query_poly
  exact optionGetDWithInput picked (const [])

theorem candidates_poly (d : Nat) : ComputableInPolyTime (fun q => candidates q d) Q Es := by
  let data := encPair Ids Es
  let active := (fst data EP).fst'
  let pair := snd data EP
  have keep := bool_and' (contains active pair.fst'.fst') (contains active pair.snd'.fst')
  have filter := filterWithInput (test := fun (p : List Nat × List Pair) e => p.1.contains e.1.1 && p.1.contains e.2.1)
    (snd Ids Es) keep
  exact filter.comp ((core_poly d).prod pool_poly)

theorem search_poly (d : Nat) : ComputableInPolyTime (fun q => search q d) Q encBool :=
  (searchWith_poly d).comp (id'.prod (candidates_poly d))

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption encBool) :=
  measured_poly cap search_poly

def solveThreeSAT (cap : Nat) (f : CNF Nat) : Option Bool := solve cap (ClassRelaxation.fromThreeSAT f)

theorem solveThreeSAT_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveThreeSAT cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solve_exact (ClassRelaxation.fromThreeSAT_shape f) answer).trans (ClassRelaxation.fromThreeSAT_exact f).symm

theorem solveThreeSAT_poly (cap : Nat) : ComputableInPolyTime (solveThreeSAT cap) encCNF (encOption encBool) :=
  (solve_poly cap).comp ClassRelaxation.fromThreeSAT_poly

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe
