import ModThreeDenseNative
import ResidualImplicationSyndromeScaffoldCounting

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple triple edges)
open ModThreeDense (F encElem encRow encWord encInput encSystem)

set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encElem
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair N (encPair N N)
private abbrev Ts := encList T

private theorem triple_poly : ComputableInPolyTime triple R T := by
  have read (n : Nat) :
      ComputableInPolyTime (fun r : Clause Nat => r.getD n (0,false)) R L := by
    simp_rw [List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const n) (0,false)
  exact (read 0).fst'.prod ((read 1).fst'.prod (read 2).fst')

private theorem edges_poly : ComputableInPolyTime edges T C := by
  let x := fst N (encPair N N)
  let y := (snd N (encPair N N)).fst'
  let z := (snd N (encPair N N)).snd'
  let negative {m : Triple → Nat} (p : ComputableInPolyTime m T N) :=
    p.prod (const (encOut := B) false)
  let pair {a b : Triple → Nat} (p : ComputableInPolyTime a T N) (q : ComputableInPolyTime b T N) :=
    cons' (negative p) (cons' (negative q) (const (encOut := R) []))
  exact cons' (pair x y) (cons' (pair x z) (cons' (pair y z) (const [])))

private theorem confirmed_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => confirmed p.1 p.2) (encPair C R) B := by
  let ctx := encPair C R
  let sign := allWithInput (test := fun (_ : CNF Nat × Clause Nat) l => l.2) (snd C R) (snd ctx L).snd'
  let want := edges_poly.comp (triple_poly.comp (snd C R))
  let read := contains (fst ctx R).fst' (snd ctx R)
  let ordinary := allWithInput (test := fun (p : CNF Nat × Clause Nat) r => p.1.contains r) want read
  exact bool_and' (bool_and' sign AffineCertificate.eligible_poly) ordinary

theorem recover_poly : ComputableInPolyTime recover C Ts := by
  let kept := filterWithInput (test := confirmed) (id' (encIn := C)) confirmed_poly
  exact (AutarkyProfile.dedup_poly T).comp ((map triple_poly).comp kept)

private theorem names_poly : ComputableInPolyTime Barrier.names T V := by
  let x := fst N (encPair N N)
  let rest := snd N (encPair N N)
  exact cons' x (cons' rest.fst' (cons' rest.snd' (const [])))

private theorem columns_poly : ComputableInPolyTime columns Ts V :=
  (AutarkyProfile.dedup_poly N).comp ((flatten N).comp (map names_poly))

theorem collectColumns_poly : ComputableInPolyTime columns Ts V := columns_poly

private theorem coefficient_poly : ComputableInPolyTime
    (fun p : Triple × Nat => coefficient p.1 p.2) (encPair T N) E := by
  let t := fst T N
  let v := snd T N
  let bit {m : Triple × Nat → Nat} (x : ComputableInPolyTime m (encPair T N) N) :=
    (beq x v).ite' (const (encOut := E) 1) (const (encOut := E) 0)
  let add : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encPair E E) E :=
    ComputableInPolyTime.of_finite _
  let x := bit t.fst'
  let y := bit t.snd'.fst'
  let z := bit t.snd'.snd'
  let total := add.comp ((add.comp (x.prod y)).prod z)
  exact total.of_enc_eq (fun _ => by simp [coefficient,indicator,Function.comp_apply])

private theorem row_poly :
    ComputableInPolyTime (fun p : List Nat × Triple => (⟨p.1.map (coefficient p.2),1⟩ : ModThreeDense.Row))
      (encPair V T) encRow := by
  let ctx := encPair V T
  let each := coefficient_poly.comp ((fst ctx N).snd'.prod (snd ctx N))
  let emit := mapWithInput (f := fun (p : List Nat × Triple) v => coefficient p.2 v) (fst V T) each
  exact ModThreeDense.rowMk_poly.comp (emit.prod (const 1))

theorem compile_poly : ComputableInPolyTime compile Ts encInput := by
  let ctx := encPair V Ts
  let each := row_poly.comp ((fst ctx T).fst'.prod (snd ctx T))
  let rows := mapWithInput (f := fun (p : List Nat × List Triple) t =>
    (⟨p.1.map (coefficient t),1⟩ : ModThreeDense.Row)) (snd V Ts) each
  let width := (length_list N).comp (fst V Ts)
  exact (ModThreeDense.inputMk_poly.comp (width.prod rows)).comp (columns_poly.prod (id' (encIn := Ts)))

theorem compatible_poly : ComputableInPolyTime compatible Ts B := ModThreeDense.decide_poly.comp compile_poly

theorem reject_poly : ComputableInPolyTime reject C B := bool_not.comp (compatible_poly.comp recover_poly)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C (encOption B) :=
  reject_poly.ite' (const (some false)) (Periods.decideCNF_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
