import ResidualColourPairChoiceFold
import ResidualColourPairBankNative
import ResidualColourPairQuotientNative
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect erase)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle build)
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
private abbrev P := encOption E
private abbrev J := encOption H
private abbrev S := encOption J
private abbrev D := encOption B

set_option maxHeartbeats 1100000

theorem active_poly : ComputableInPolyTime active T Es :=
  filterWithInput (test := fun (p : Pattern) (e : Edge) => adjacent (erase p) e.1 e.2) table_poly
    (adjacent_poly.comp ((Erase.erase_poly.comp (fst T E)).prod (snd T E)))

theorem row_poly (b : Bool) : ComputableInPolyTime (row b) E R := by
  let sign := const (encIn := E) (encOut := B) b
  exact cons' ((fst N N).prod sign) (cons' ((snd N N).prod sign) (const (encOut := R) []))

theorem frame_poly : ComputableInPolyTime frame T C :=
  listAppend' ((map (row_poly false)).comp ((snd V Es).comp Erase.erase_poly))
    ((map (row_poly true)).comp active_poly)

theorem forced_poly (b : Bool) : ComputableInPolyTime (fun p : Oracle × Nat => forced p.1 p.2 b)
      (encPair O N) B := by
  let name := snd O N
  let no := name.prod (const (encOut := B) (!b))
  let yes := name.prod (const (encOut := B) b)
  exact GuardImplicationTable.precedes_poly.comp ((fst O N).prod (no.prod yes))

theorem first_pair_poly : ComputableInPolyTime firstPair V P := by
  let size := length_list_binary' (id' (encIn := V))
  let two := binary_le' (const (encOut := N) 2) size
  let first := ComputableInPolyTime.headD (encA := N) (encL := V) 0
  let next := first.comp (listTail N)
  exact (two.ite ((optionSome E).comp (first.prod next)) (const (encOut := P) none)).of_enc_eq
    (fun xs => by
      cases xs with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest => simp [firstPair])

theorem selected_poly : ComputableInPolyTime (fun p : Pattern × Oracle => selected p.1 p.2) Q V := by
  let test := (forced_poly true).comp ((fst Q N).snd'.prod (snd Q N))
  let names := (fst V Es).comp (Erase.erase_poly.comp (fst T O))
  exact (AutarkyProfile.dedup_poly N).comp
    (filterWithInput (test := fun (p : Pattern × Oracle) v => forced p.2 v true) names test)

theorem same_rest_poly : ComputableInPolyTime (fun p : Oracle × Edge => sameRest p.1 p.2)
    (encPair O E) B := by
  let o := fst O E
  let e := snd O E
  exact bool_and' ((forced_poly false).comp (o.prod e.fst')) ((forced_poly false).comp (o.prod e.snd'))

theorem pick_poly : ComputableInPolyTime (fun p : Pattern × Oracle => pick p.1 p.2) Q P := by
  let candidate := first_pair_poly.comp selected_poly
  let fallback := findWithInput (test := fun (p : Pattern × Oracle) e => sameRest p.2 e)
    (table_poly.comp (fst T O)) (same_rest_poly.comp ((fst Q E).snd'.prod (snd Q E)))
  exact (optionElimWithInput (body := fun (_ : Pattern × Oracle) e => some e) candidate fallback
    ((optionSome E).comp (snd Q E))).of_enc_eq
    (fun p => by
      simp only [Function.comp_apply]
      cases found : firstPair (selected p.1 p.2) <;> simp [pick,found])

theorem apply_table_poly : ComputableInPolyTime (fun p : Pattern × Oracle => applyTable p.1 p.2) Q S := by
  let graph := (fst Q E).fst'.fst'
  let merge := PairQuotient.identify_poly.comp (graph.prod (snd Q E))
  let out := optionMapWithInput (f := fun (p : Pattern × Oracle) e => some (PairQuotient.identify p.1.1 e))
    pick_poly ((optionSome H).comp merge)
  exact (snd T O).fst'.ite (const (encOut := S) (some none)) out

theorem attempt_poly : ComputableInPolyTime attempt A S := by
  let project := apply_table_poly.comp (id'.prod (GuardImplicationTable.build_poly.comp frame_poly))
  exact (shape_poly.ite project (const (encOut := S) none)).comp Erase.inspect_poly

theorem scope_poly : ComputableInPolyTime scope H H :=
  induce_poly.comp (id'.prod (fst V Es))

theorem scan_poly : ComputableInPolyTime scan H S :=
  (findSome_poly (offer := fun g s => attempt (g,s)) (fst V Es) attempt_poly).comp scope_poly

def interpret (out : Option Graph) : Option Bool :=
  out.elim (some false) BalancedPort.evaluate

def answerGraph (g : Graph) : Option Bool := (scan g).bind interpret

theorem interpret_exact {out : Option Graph} {b : Bool} (result : interpret out = some b) :
    b = true ↔ PairQuotient.Feasible out := by
  cases out with
  | none =>
    obtain rfl := Option.some.inj result
    simp [PairQuotient.Feasible]
  | some g => exact BalancedPort.evaluate_exact result

theorem answer_graph_exact {g : Graph} {b : Bool} (result : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases found : scan g with
  | none => simp [answerGraph,found] at result
  | some out =>
    have answer : interpret out = some b := by simpa only [answerGraph,found,Option.bind_some] using result
    exact (interpret_exact answer).trans (scan_exact found)

theorem interpret_poly : ComputableInPolyTime interpret J D :=
  (optionElimWithInput (body := fun (_ : Option Graph) g => BalancedPort.evaluate g)
    (id' (encIn := J)) (const (encOut := D) (some false)) (BalancedPort.evaluate_poly.comp (snd J H))).of_enc_eq
    (fun s => by cases s <;> rfl)

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  (optionElimWithInput (body := fun (_ : Graph) out => interpret out)
    scan_poly (const (encOut := D) none) (interpret_poly.comp (snd H J))).of_enc_eq
    (fun g => by cases found : scan g <;> simp [answerGraph,found])

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => PairBank.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact PairBank.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : PairBank.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (PairBank.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (PairBank.solve_cnf_poly cap) ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice
