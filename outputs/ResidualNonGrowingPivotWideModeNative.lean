import ResidualNonGrowingPivotWideModeGlue
import ResidualNonGrowingPivotThreeTableNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination (encParityLiteral encParityRow encParityCNF)
open ParityElimination.WidthTwo.SupportForest.Cycles
open ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring (linkedCheck linked_check_poly)

set_option maxHeartbeats 1950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev E := encPair P P
private abbrev G := encList E
private abbrev NS := encList N
private abbrev J := encPair G NS
private abbrev JS := encList J
private abbrev X := XORSAT.encoding
private abbrev O := encOption B
private abbrev K := encPair N N
private abbrev A := encList K
private abbrev F := encPair NS N
private abbrev Q := encPair A F
private abbrev H := encPair (encPair X A) F
private abbrev PB := encParityCNF
private abbrev PR := encParityRow

private theorem edge_poly : ComputableInPolyTime edge (encAffineEquation N) K := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := encAffineEquation N))
  let first := headD (encA := N) (encL := NS) 0
  let next := tail (encA := N) (encL := NS)
  exact (first.prod (first.comp next)).comp vars

private theorem graph_poly : ComputableInPolyTime graph X A := map edge_poly

theorem root_poly : ComputableInPolyTime
    (fun p : Arcs × (List Nat × Nat) => root p.1 p.2.1 p.2.2) Q (encOption N) := by
  let data := fst Q N
  let other := snd Q N
  let args := data.fst'.prod (data.snd'.snd'.prod other)
  exact findWithInput (test := fun (p : Arcs × (List Nat × Nat)) r =>
    linkedCheck p.1 (p.2.2,r)) (snd A F).fst' (linked_check_poly.comp args)

private theorem label_poly : ComputableInPolyTime
    (fun p : XORSAT.System × (Nat × Nat) => label p.1 p.2) (encPair X K) B := by
  let link := difference_poly.comp ((snd X K).prod (const (encOut := B) true))
  exact XORSAT.computableInPolyTime_solve.comp (cons' link (fst X K))

private theorem row_poly : ComputableInPolyTime
    (fun p : (XORSAT.System × Arcs) × (List Nat × Nat) => row p.1.1 p.1.2 p.2.1 p.2.2)
    H PB := by
  let request := (fst (encPair X A) F).snd'.prod (snd (encPair X A) F)
  let result := root_poly.comp request
  let data := fst H N
  let v := data.snd'.snd'
  let r := snd H N
  let bit := label_poly.comp (data.fst'.fst'.prod (v.prod r))
  let short := cons' v (cons' r (const []))
  let emit := cons' (cons' (short.prod bit) (const (encOut := PR) [])) (const (encOut := PB) [])
  let body := (beq v r).ite (const (encOut := PB) []) emit
  exact optionElimWithInput (body := fun (p : (XORSAT.System × Arcs) × (List Nat × Nat)) r =>
    if p.2.2 == r then [] else [[([p.2.2,r],label p.1.1 (p.2.2,r))]])
    result (const []) body

theorem output_poly : ComputableInPolyTime
    (fun p : XORSAT.System × List Nat => output p.1 p.2) (encPair X NS) PB := by
  let S := encPair X NS
  let T := encPair (encPair X A) NS
  let data := fst T N
  let item := snd T N
  let read := data.fst'.prod (data.snd'.prod item)
  let cache := ((fst X NS).prod (graph_poly.comp (fst X NS))).prod (snd X NS)
  have compileRows := flatMapWithInput (f := fun (p : (XORSAT.System × Arcs) × List Nat) x =>
    row p.1.1 p.1.2 p.2 x) (snd (encPair X A) NS) (row_poly.comp read)
  exact (XORSAT.computableInPolyTime_solve.comp (fst X NS)).ite (compileRows.comp cache)
    (const ([[]] : ParityElimination.ParityCNF))

theorem merge_poly : ComputableInPolyTime
    (fun p : ParityElimination.ParityCNF × ParityElimination.ParityCNF => merge p.1 p.2)
    (encPair PB PB) PB := by
  let IO := encPair PB PB
  let Row := encPair PR PB
  let data := fst Row PR
  let q := snd Row PR
  have appendRow := listAppend' data.fst' q
  have each := mapWithInput (f := fun (p : List ParityElimination.ParityLiteral ×
      ParityElimination.ParityCNF) q => p.1 ++ q) (snd PR PB) appendRow
  let ctx := fst IO PR
  let r := snd IO PR
  exact flatMapWithInput (f := fun (p : ParityElimination.ParityCNF ×
    ParityElimination.ParityCNF) r => p.2.map (r ++ ·)) (fst PB PB)
    (each.comp (r.prod ctx.snd'))

theorem summary_poly : ComputableInPolyTime
    (fun p : Bank × List Nat => summary p.1 p.2) J PB := by
  let stem := fst G NS
  let ports := snd G NS
  let project (b : Bool) := output_poly.comp (((fiber_poly b).comp stem).prod ports)
  exact merge_poly.comp ((project true).prod (project false))

theorem localSummary_poly : ComputableInPolyTime localSummary J PB := by
  let size := (length_list N).comp (snd G NS)
  have small := unary_le' size (const (encOut := U) 3)
  exact (small.ite ThreeTable.localSummary_poly summary_poly).of_enc_eq (fun p => by
    by_cases fit : p.2.length ≤ 3 <;> simp [localSummary,fit])

theorem joined_poly : ComputableInPolyTime joined JS PB :=
  flatMapWithInput (f := fun (_ : List Ported) p => localSummary p) id'
    (localSummary_poly.comp (snd JS J))

theorem solve_poly : ComputableInPolyTime solve G O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    ((Contraction.run_poly 1).comp (joined_poly.comp interfaces_poly)) Interfaces.solve_poly

private theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × Bank => finish p.1 p.2)
    (encPair C G) O := by
  let W := encPair C G
  let data := fst W B
  let win := snd W B
  let covers := covered_poly.comp ((encode_poly.comp data.snd').prod data.fst')
  let yes := covers.ite (const (encOut := O) (some true)) (const none)
  let body := win.ite yes (const (some false))
  exact optionElimWithInput (body := fun (p : CNF Nat × Bank) v =>
    if v then if covered (encode p.2) p.1 then some true else none else some false)
    (solve_poly.comp (snd C G)) (const none) body

attribute [local irreducible] finish extract in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O := by
  unfold attemptCNF
  exact finish_poly.comp ((id' (encIn := C)).prod extract_poly)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide
