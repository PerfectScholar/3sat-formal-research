import ResidualFanoRectangleTwoPort

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows)
open PhaseJoin.Cofactor

set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev O := encOption B
private abbrev E := encPair R O
private abbrev EE := encList E
private abbrev T := encPair C K
private abbrev OC := encOption C
private abbrev OO := encList OC
private abbrev Y := encPair C OO

theorem patterns_poly : ComputableInPolyTime patterns K C := by
  let length := length_list N
  let name (j : Nat) : ComputableInPolyTime (fun xs : List Nat => xs.getD j 0) K N :=
    (listGetD (encA := N) 0).comp ((id' (encIn := K)).prod (const (encOut := U) j))
  let unit (b : Bool) := cons' ((name 0).prod (const (encOut := B) b)) (const ([] : Clause Nat))
  let pair (a b : Bool) :=
    cons' ((name 0).prod (const (encOut := B) a))
      (cons' ((name 1).prod (const (encOut := B) b)) (const ([] : Clause Nat)))
  let y := cons' (unit false) (cons' (unit true) (const (encOut := C) []))
  let xy := cons' (pair false false) (cons' (pair false true)
    (cons' (pair true false) (cons' (pair true true) (const (encOut := C) []))))
  have machine := (beq length (const 2)).ite xy ((beq length (const 1)).ite y (const [[]]))
  exact machine.of_enc_eq (fun xs => by
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> rfl)

theorem withPins_poly : ComputableInPolyTime withPins (encPair C R) C := by
  have single : ComputableInPolyTime (fun l : Literal Nat => [l]) L R :=
    cons' id' (const [])
  exact listAppend' ((map single).comp (snd C R)) (fst C R)

theorem report_poly : ComputableInPolyTime report T EE := by
  let q := fst T R
  let p := snd T R
  let outcome := Compose.localSolve_poly.comp (withPins_poly.comp (q.fst'.prod p))
  have input := patterns_poly.comp (snd C K)
  exact mapWithInput (f := fun (q : Task) p => (p,Compose.localSolve (withPins (q.1,p)))) input (p.prod outcome)

private theorem block_poly : ComputableInPolyTime block R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem finish_poly : ComputableInPolyTime finish EE OC := by
  let e := snd EE E
  let on := optionIsSome e.snd'
  have yes := allWithInput (test := fun (_ : List Entry) e => e.2.isSome) id' on
  have denied := filterWithInput (test := fun (_ : List Entry) e => e.2 == some false) id'
    (beq e.snd' (const (some false)))
  let emitted := ((map (block_poly.comp (fst R O))).comp denied)
  exact yes.ite ((optionSome C).comp emitted) (const none)

theorem summary_poly : ComputableInPolyTime summary T OC := by
  let gate := unary_le' ((length_list N).comp (snd C K)) (const 2)
  exact (gate.ite (finish_poly.comp report_poly) (const none)).of_enc_eq (fun q => by
    by_cases h : q.2.length ≤ 2 <;> simp [summary,h])

theorem hidden_poly : ComputableInPolyTime hidden C T := by
  let vars := CNF.computableInPolyTime_distinctVars N
  let f := fst C N
  let x := snd C N
  let off := bool_not.comp (contains (ScopedParallelProjection.binaryScope_poly.comp f) x)
  exact id'.prod (filterWithInput (test := fun f v => !(visible f).contains v) vars off)

theorem parts_poly : ComputableInPolyTime parts C (encList K) :=
  TwoTerminal.SignedIncidence.Components.discover_poly.comp hidden_poly

theorem header_poly : ComputableInPolyTime header C C := Trim.header_poly.comp hidden_poly

theorem task_poly : ComputableInPolyTime (fun p : CNF Nat × Names => task p.1 p.2) T T := by
  let rows := TwoTerminal.localRows_poly
  let original := (fst T N).fst'
  let pool := ScopedParallelProjection.binaryScope_poly.comp original
  let v := snd T N
  let names := (CNF.computableInPolyTime_distinctVars N).comp rows
  exact rows.prod (filterWithInput (test := fun (p : CNF Nat × Names) x => (visible p.1).contains x)
    names (contains pool v))

theorem assemble_poly : ComputableInPolyTime assemble Y OC := by
  let table := snd C OO
  have complete := allWithInput (test := fun (_ : Results) out => out.isSome) table
    (optionIsSome (snd Y OC))
  have get : ComputableInPolyTime (fun p : Option (CNF Nat) => p.getD []) OC C :=
    optionGetDWithInput id' (const [])
  let collected := listAppend' (fst C OO) ((NAE.listFlatMap_poly get).comp table)
  exact complete.ite ((optionSome C).comp collected) (const none)

theorem prepare_poly : ComputableInPolyTime prepare C OC :=
  assemble_poly.comp (header_poly.prod
    (mapWithInput (f := fun f s => summary (task f s)) parts_poly (summary_poly.comp task_poly)))

theorem decideBinary_poly : ComputableInPolyTime decideBinary C O := by
  have gate : ComputableInPolyTime BinaryInterface.widthCheck C B := computableInPolyTime_all_length_le 2
  exact gate.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem run_poly : ComputableInPolyTime run C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => decideBinary g) prepare_poly (const none)
    (decideBinary_poly.comp (snd C C))

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort
