import ResidualCNFParityEliminationMatchingDeficitSolver

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ConflictTransversal
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit

set_option maxHeartbeats 3400000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encVertex
private abbrev A := encPair U L
private abbrev T := encPair A A
private abbrev Ts := encList T
private abbrev E := encPair V L
private abbrev Es := encList E
private abbrev Axis := encList (encList V)
private abbrev Graph := encInstance V
private abbrev Colour := encSum N V
private abbrev Entry := encPair V Colour
private abbrev Entries := encList Entry
private abbrev Q := ClassRelaxation.encInput
private abbrev S := encPair XORSAT.encoding C
private abbrev P := encParityCNF
private abbrev O := encOption B

theorem siteChoice_poly : ComputableInPolyTime siteChoice E A :=
  ((fst V L).fst').prod (snd V L)

theorem siteEdges_poly : ComputableInPolyTime (fun p : CNF Nat × List Site => siteEdges p.1 p.2)
    (encPair C Es) (encList (encPair V V)) := by
  let K := encPair C Es
  let context := fst (encPair K E) E
  let a := context.snd'
  let b := snd (encPair K E) E
  let edge := ChoiceMatching.conflict_poly.comp
    ((context.fst'.fst'.prod (siteChoice_poly.comp a)).prod (siteChoice_poly.comp b))
  let near := filterWithInput
    (test := fun (p : (CNF Nat × List Site) × Site) t => ChoiceMatching.conflict p.1.1 (siteChoice p.2) (siteChoice t))
    (fst K E).snd' edge
  let add := mapWithInput (f := fun (p : (CNF Nat × List Site) × Site) t => (p.2.1,t.1))
    near (a.fst'.prod b.fst')
  exact flatMapWithInput (snd C Es) add

theorem entries_poly : ComputableInPolyTime (fun p : List Site × List ChoiceMatching.Tag => entries p.1 p.2)
    (encPair Es Ts) Entries := by
  let p := fst E T
  let q := snd E T
  let colour := (sumInl N V).comp q.snd'.snd'.fst'
  exact (map (p.fst'.prod colour)).comp (ComputableInPolyTime.zip E T)

theorem widthCheck_poly : ComputableInPolyTime widthCheck C B :=
  allWithInput id' ((unary_le' (length_list L) (const 3)).comp (snd C R))

theorem checkThreePerLabel_poly : ComputableInPolyTime checkThreePerLabel Ts B := by
  let p := fst (encPair Ts T) T
  let q := snd (encPair Ts T) T
  let keep := beq q.snd' p.snd'.snd'
  let fibre := filterWithInput (test := fun (p : List ChoiceMatching.Tag × ChoiceMatching.Tag) q => q.2 == p.2.2)
    (fst Ts T) keep
  exact allWithInput id' (unary_le' ((length_list T).comp fibre) (const 3))

theorem compile_poly : ComputableInPolyTime compile S (encOption Q) := by
  let table := snd XORSAT.encoding C
  let rows := choices_poly
  let ss := computableInPolyTime_sites.comp rows
  let add := ChoiceMatching.tags_poly.comp (table.prod ((map siteChoice_poly).comp ss))
  let guarded := bool_and' (bool_and' (widthCheck_poly.comp rows)
    (respectsConflicts_poly.comp (table.prod add))) (checkThreePerLabel_poly.comp add)
  let graph : ComputableInPolyTime
      (fun s : Board => (blocks (choices s),siteEdges s.2 (sites (choices s)))) S Graph :=
    (computableInPolyTime_blocks.comp rows).prod (siteEdges_poly.comp (table.prod ss))
  let compiled := graph.prod (entries_poly.comp (ss.prod add))
  exact guarded.ite ((optionSome Q).comp compiled) (const none)

theorem deficitProbe_poly (k : Nat) : ComputableInPolyTime (deficitProbe k) P O := by
  have answer := optionElimWithInput (body := fun (_ : Board) q => ReservationPrefixes.solveTrimmed k q)
    compile_poly (const (encOut := O) none) ((ReservationPrefixes.solveTrimmed_poly k).comp (snd S Q))
  have bindAnswer : ComputableInPolyTime (fun s : Board => (compile s).bind (ReservationPrefixes.solveTrimmed k)) S O :=
    answer.of_enc_eq (fun s => by cases compile s <;> rfl)
  have guarded := ready_poly.ite bindAnswer (const (encOut := O) none)
  exact shapeCheck_poly.ite (guarded.comp Fundamental.prepare_poly) (const none)

def runWithDeficit (deficitCap fallbackCap : Nat) (f : ParityCNF) : Option Bool :=
  (deficitProbe deficitCap f).orElse (fun _ => runWithComponents fallbackCap f)

theorem runWithDeficit_poly (deficitCap fallbackCap : Nat) :
    ComputableInPolyTime (runWithDeficit deficitCap fallbackCap) P O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (deficitProbe_poly deficitCap) (runWithComponents_poly fallbackCap)

theorem runWithDeficit_exact {deficitCap fallbackCap : Nat} {f : ParityCNF} {b : Bool}
    (answer : runWithDeficit deficitCap fallbackCap f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  cases h : deficitProbe deficitCap f with
  | none => exact runWithComponents_exact (by simpa [runWithDeficit,h] using answer)
  | some v =>
    have eq : v = b := by simpa [runWithDeficit,h] using answer
    exact eq ▸ deficitProbe_sound h

theorem runWithDeficit_extends {deficitCap fallbackCap : Nat} {f : ParityCNF} {b : Bool}
    (old : runWithComponents fallbackCap f = some b) : runWithDeficit deficitCap fallbackCap f = some b := by
  cases h : deficitProbe deficitCap f with
  | none => simpa [runWithDeficit,h] using old
  | some v =>
    have eq : v = b := Bool.eq_iff_iff.mpr ((deficitProbe_sound h).trans (runWithComponents_exact old).symm)
    simp [runWithDeficit,h,eq]

def solveThreeSATAtDeficit (k : Nat) (f : CNF Nat) : Option Bool :=
  deficitProbe k (boundedImage f)

theorem solveThreeSATAtDeficit_exact {k : Nat} {f : CNF Nat} {b : Bool}
    (answer : solveThreeSATAtDeficit k f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (deficitProbe_sound answer).trans (boundedImage_exact f)

theorem solveThreeSATAtDeficit_poly (k : Nat) :
    ComputableInPolyTime (solveThreeSATAtDeficit k) C O :=
  (deficitProbe_poly k).comp boundedImage_poly

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
