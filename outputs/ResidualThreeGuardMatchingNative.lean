import ResidualThreeGuardMatchingRecognition

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut
open Distributed (Network encNetwork)
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

set_option maxHeartbeats 700000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev NS := encList N
private abbrev B := encBool
private abbrev P := encPair L R
private abbrev PS := encList P
private abbrev Q := encPair C NS
private abbrev NR := encPair NS R
private abbrev O := encOption C

private theorem exposed_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => exposed p.1 p.2) NR R :=
  filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd NS R) (contains (fst NR L).fst' (snd NR L).fst')

private theorem interior_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => interior p.1 p.2) NR R :=
  filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => !(p.1.contains l.1))
    (snd NS R) (bool_not.comp (contains (fst NR L).fst' (snd NR L).fst'))

private theorem atIndex (k : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD k (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const k) (0,false))

theorem packet_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => packet p.1 p.2) NR P :=
  ((atIndex 0).comp exposed_poly).prod interior_poly

private theorem rowOK_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => rowOK p.1 p.2) NR B := by
  have lengthIs (n : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.length == n) R B :=
    beq (length_list L) (const n)
  let x := (atIndex 0).comp interior_poly
  let y := (atIndex 1).comp interior_poly
  exact bool_and' (bool_and' ((lengthIs 1).comp exposed_poly) ((lengthIs 2).comp interior_poly))
    (bool_not.comp (beq x.fst' y.fst'))

private theorem selectRow_poly : ComputableInPolyTime (fun p : Query × Clause Nat => (p.1.2,p.2))
    (encPair Q R) NR := ((snd C NS).comp (fst Q R)).prod (snd Q R)

attribute [local irreducible] packet in
theorem packets_poly : ComputableInPolyTime packets Q PS := by
  have row := packet_poly.comp selectRow_poly
  exact mapWithInput (f := fun (q : Query) r => packet q.2 r) (fst C NS) row

attribute [local irreducible] rowOK in
private theorem rowsOK_poly : ComputableInPolyTime rowsOK Q B := by
  have row := rowOK_poly.comp selectRow_poly
  exact allWithInput (test := fun (q : Query) r => rowOK q.2 r) (fst C NS) row

private theorem pairOK_poly : ComputableInPolyTime (fun p : Packet × Packet => pairOK p.1 p.2) (encPair P P) B := by
  let input := encPair P P
  let l := fst P P
  let r := snd P P
  let ctx := encPair input L
  let right := (fst input L).snd'.snd'
  let name := (fst ctx L).snd'.fst'
  let test := beq (snd ctx L).fst' name
  have touches : ComputableInPolyTime (fun w : (Packet × Packet) × Literal Nat =>
      CommonPivot.touches w.2.1 w.1.2.2) ctx B :=
    anyWithInput (test := fun (p : (Packet × Packet) × Literal Nat) (w : Literal Nat) => w.1 == p.2.1)
      right test
  have overlap := anyWithInput (test := fun (p : Packet × Packet) l => CommonPivot.touches l.1 p.2.2)
    l.snd' touches
  exact bool_or' (bool_or' (bool_not.comp (beq l.fst' r.fst')) (beq l.snd' r.snd')) (bool_not.comp overlap)

private theorem matched_poly : ComputableInPolyTime matched PS B := by
  let args := encPair PS P
  let read := pairOK_poly.comp ((fst args P).snd'.prod (snd args P))
  have inner := allWithInput (test := fun (p : List Packet × Packet) q => pairOK p.2 q) (fst PS P) read
  exact allWithInput (test := fun (ps : List Packet) p => ps.all (pairOK p)) id' inner

private theorem guards_poly : ComputableInPolyTime guards PS R :=
  (AutarkyProfile.dedup_poly L).comp (map (fst L R))

private theorem bounded_poly : ComputableInPolyTime bounded PS B := by
  have test : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B := by fun_prop
  exact test.comp guards_poly

theorem summary_poly : ComputableInPolyTime summary PS C := by
  let core := TwoSAT.computableInPolyTime_solve.comp (map (snd L R))
  exact core.ite (const []) (cons' guards_poly (const []))

attribute [local irreducible] summary bounded matched in
theorem projectReady_poly : ComputableInPolyTime projectReady (encPair B PS) O := by
  let ps := snd B PS
  let check := bool_and' (bool_and' (fst B PS) (bounded_poly.comp ps)) (matched_poly.comp ps)
  exact (check.ite ((optionSome C).comp (summary_poly.comp ps)) (const none)).of_enc_eq (fun _ => rfl)

theorem project_poly : ComputableInPolyTime project Q O :=
  projectReady_poly.comp (rowsOK_poly.prod packets_poly)

private theorem reports_poly : ComputableInPolyTime reports encNetwork (encList O) :=
  mapWithInput (f := fun (p : Network) f => project (f,Distributed.boundary p f))
    (snd C (encList C)) (project_poly.comp ((snd encNetwork C).prod Distributed.boundary_poly))

private theorem assemble_poly : ComputableInPolyTime assemble (encPair C (encList O)) O := by
  let input := encPair C (encList O)
  let all := allWithInput (test := fun (_ : CNF Nat × List (Option (CNF Nat))) o => o.isSome)
    (snd C (encList O)) (optionIsSome (snd input O))
  have get : ComputableInPolyTime (fun p : (CNF Nat × List (Option (CNF Nat))) × Option (CNF Nat) => p.2.getD [])
      (encPair input O) C := optionGetDWithInput (snd input O) (const [])
  let summaries := flatMapWithInput (f := fun (_ : CNF Nat × List (Option (CNF Nat))) o => o.getD [])
    (snd C (encList O)) get
  let output := (optionSome C).comp (listAppend' (fst C (encList O)) summaries)
  exact all.ite output (const none)

theorem compile_poly : ComputableInPolyTime compile encNetwork O :=
  assemble_poly.comp ((fst C (encList C)).prod reports_poly)

attribute [local irreducible] compile Star.solve in
theorem solve_poly : ComputableInPolyTime solve encNetwork (encOption B) := by
  exact (optionElimWithInput (body := fun (_ : Network) f => Star.solve f)
    compile_poly (const none) (Star.solve_poly.comp (snd encNetwork C))).of_enc_eq (fun p => by
      cases h : compile p <;> simp [solve,h])

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
