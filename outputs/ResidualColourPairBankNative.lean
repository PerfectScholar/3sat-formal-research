import ResidualColourPairBankModels
import ResidualColourTerminalPaddingEntry

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Erase (Pattern inspect erase outsideNeighbours)
open PairBoundary (seen)

private abbrev N := encName
private abbrev V := encNames
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev B := encBool
private abbrev A := encPair H N
private abbrev T := encPair H (encPair V V)
private abbrev U := encPair T N
private abbrev O := encOption H
private abbrev D := encOption B

set_option maxHeartbeats 900000

private theorem shape_cell_poly :
    ComputableInPolyTime (fun p : Pattern × Nat =>
      !p.1.2.1.contains p.2 && p.1.2.2.all (fun y => !adjacent p.1.1 p.2 y) &&
        decide ((outsideNeighbours p.1 p.2).length ≤ 2)) U B := by
  let frame := fst T N
  let own := bool_not.comp (contains frame.snd'.fst' (snd T N))
  let q := fst U N
  let pair := q.snd'.prod (snd U N)
  let no := bool_not.comp (adjacent_poly.comp (q.fst'.fst'.prod pair))
  let independent := allWithInput (test := fun (p : Pattern × Nat) y => !adjacent p.1.1 p.2 y)
    frame.snd'.snd' no
  let number := length_list_binary' Erase.outside_neighbours_poly
  exact bool_and' (bool_and' own independent) (binary_le' number (const (encOut := N) 2))

theorem shape_poly : ComputableInPolyTime shape T B :=
  allWithInput (test := fun (p : Pattern) x =>
    !p.2.1.contains x && p.2.2.all (fun y => !adjacent p.1 x y) &&
      decide ((outsideNeighbours p x).length ≤ 2)) (snd H (encPair V V)).snd' shape_cell_poly

theorem canon_poly : ComputableInPolyTime canon E E :=
  ((binary_le' (fst N N) (snd N N)).ite id' ((snd N N).prod (fst N N))).of_enc_eq
    (fun e => by by_cases order : e.1 ≤ e.2 <;> simp [canon,order])

theorem pair_of_poly : ComputableInPolyTime pairOf V (encOption E) := by
  let len := length_list_binary' (id' (encIn := V))
  let matchPair := beq len (const (encOut := N) 2)
  let first := ComputableInPolyTime.headD (encA := N) (encL := V) 0
  let second := first.comp (listTail N)
  let yes := (optionSome E).comp (canon_poly.comp (first.prod second))
  exact (matchPair.ite yes (const (encOut := encOption E) none)).of_enc_eq (fun l => by
    cases l with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons y rest =>
        cases rest <;> rfl)

private theorem flat_map_option {α β : Type} (f : α → Option β) (xs : List α) :
    xs.flatMap (fun a => (f a).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : f a <;> simp [List.flatMap_cons,h,ih]

theorem table_poly : ComputableInPolyTime table T Es := by
  let select := optionElimWithInput
    (body := fun (_ : Pattern × Nat) e => [e])
    (pair_of_poly.comp Erase.outside_neighbours_poly) (const (encOut := Es) [])
    (cons' (snd U E) (const (encOut := Es) []))
  have emit : ComputableInPolyTime (fun p : Pattern × Nat =>
      (pairOf (outsideNeighbours p.1 p.2)).toList) U Es := by
    exact select.of_enc_eq fun p => by
      simp only [Function.comp_apply]
      cases pairOf (outsideNeighbours p.1 p.2) <;> rfl
  have flat := flatMapWithInput (f := fun p c => (pairOf (outsideNeighbours p c)).toList)
    (snd H (encPair V V)).snd' emit
  exact ((AutarkyProfile.dedup_poly E).comp flat).of_enc_eq
    (fun p => by rw [table,Function.comp_apply,flat_map_option])

private theorem seen_poly : ComputableInPolyTime (fun p : Edge × Nat => seen p.1 p.2)
    (encPair E N) B := by
  let v := snd E N
  let pair := fst E N
  exact bool_or' (beq v pair.fst') (beq v pair.snd')

theorem star_poly : ComputableInPolyTime star Es B := by
  let q := fst (encPair Es E) E
  let end1 := (seen_poly.comp ((snd (encPair Es E) E).prod q.snd'.fst'))
  let end2 := (seen_poly.comp ((snd (encPair Es E) E).prod q.snd'.snd'))
  let allFirst := allWithInput (test := fun (input : List Edge × Edge) e => seen e input.2.1)
    (fst Es E) end1
  let allSecond := allWithInput (test := fun (input : List Edge × Edge) e => seen e input.2.2)
    (fst Es E) end2
  exact (optionElimWithInput
    (body := fun (xs : List Edge) e => xs.all (fun r => seen r e.1) || xs.all (fun r => seen r e.2))
    (listHead?WithInput (id' (encIn := Es))) (const (encOut := B) true)
    (bool_or' allFirst allSecond)).of_enc_eq (fun xs => by cases xs <;> rfl)

theorem neutral_poly : ComputableInPolyTime neutral Es B :=
  bool_or' (binary_le' (length_list_binary' (id' (encIn := Es))) (const (encOut := N) 2)) star_poly

theorem project_poly : ComputableInPolyTime project T O :=
  (bool_and' shape_poly (neutral_poly.comp table_poly)).ite
    ((optionSome H).comp Erase.erase_poly) (const (encOut := O) none)

theorem attempt_poly : ComputableInPolyTime attempt A O := project_poly.comp Erase.inspect_poly

theorem scan_poly : ComputableInPolyTime scan H O :=
  findSome_poly (offer := fun g h => attempt (g,h)) (fst V Es) attempt_poly

def answerGraph (g : Graph) : Option Bool := (scan g).bind BalancedPort.evaluate

theorem answer_graph_exact {g : Graph} {b : Bool} (result : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases found : scan g with
  | none => simp [answerGraph,found] at result
  | some out =>
    have reduced : BalancedPort.evaluate out = some b := by
      simpa only [answerGraph,found,Option.bind_some] using result
    exact (BalancedPort.evaluate_exact reduced).trans (scan_exact found)

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  (optionElimWithInput (body := fun (_ : Graph) out => BalancedPort.evaluate out)
    scan_poly (const (encOut := D) none) (BalancedPort.evaluate_poly.comp (snd H H))).of_enc_eq
    (fun g => by cases found : scan g <;> simp [answerGraph,found])

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Erase.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Erase.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Erase.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Erase.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Erase.solve_cnf_poly cap) ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank
