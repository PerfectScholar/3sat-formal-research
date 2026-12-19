import ModThreeResidueLayoutExact
import ModThreeResidueReadoutsNative
import ModThreePairMasksParallelPivotNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Peel (owners reads)
open PlanePivot (tail)

private abbrev U := encUnary
private abbrev N := encNat
private abbrev E := encElem
private abbrev B := encBool
private abbrev W := encWord
private abbrev Ws := encList W
private abbrev Ns := encList U
private abbrev R := encRow
private abbrev Rs := encPair R R
private abbrev S := encSystem
private abbrev I := encPair U S
private abbrev J := encPair S U
private abbrev K := encPair S Ns
private abbrev P := ResiduePairs.encEntry
private abbrev T := ResiduePairs.encBan
private abbrev Ts := ResiduePairs.encState
private abbrev Q := ResidueReadouts.encInput

set_option maxHeartbeats 2900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private theorem axes_poly :
    ComputableInPolyTime (fun p : System × Nat => axes p.1 p.2) J Rs := by
  let os := Peel.owners_poly
  let first := (headD (encA := R) zeroRow).comp os
  let last := (headD (encA := R) zeroRow).comp ((listTail R).comp os)
  exact first.prod last

theorem separate_poly :
    ComputableInPolyTime (fun p : Word × Word => separate p.1 p.2) (encPair W W) B := by
  let P' := encPair E E
  have test : ComputableInPolyTime (fun z : F × F => z.1 == 0 || z.2 == 0) P' B := .of_finite _
  exact allWithInput (test := fun (_ : Word × Word) (z : F × F) => z.1 == 0 || z.2 == 0)
    (zip E E) (test.comp (snd (encPair W W) P'))

private theorem nonempty_poly : ComputableInPolyTime (fun w : Word => w.any (· != 0)) W B := by
  have live : ComputableInPolyTime (fun a : F => a != 0) E B := .of_finite _
  exact anyWithInput (test := fun (_ : Word) c => c != 0) id'
    (live.comp (snd W E))

private theorem tail_poly :
    ComputableInPolyTime (fun p : Nat × Row => tail p.1 p.2) (encPair U R) W :=
  listSetWithInput E ParallelPivot.scaled_poly (fst U R) (const 0)

theorem bothTails_poly :
    ComputableInPolyTime (fun p : System × Nat =>
      (tail p.2 (axes p.1 p.2).1,tail p.2 (axes p.1 p.2).2)) J (encPair W W) := by
  let q := fst J Rs
  let r := snd J Rs
  let first := tail_poly.comp (q.snd'.prod r.fst')
  let second := tail_poly.comp (q.snd'.prod r.snd')
  exact (first.prod second).comp (id'.prod axes_poly)

theorem candidate_poly : ComputableInPolyTime (fun p : System × Nat => candidate p.1 p.2) J B := by
  let Ww := encPair W W
  let d := snd J Ww
  let first := nonempty_poly.comp d.fst'
  let last := nonempty_poly.comp d.snd'
  let apart := separate_poly.comp d
  let count := beq ((length_list R).comp (Peel.owners_poly.comp (fst J Ww))) (const 2)
  exact (bool_and' (bool_and' (bool_and' count first) last) apart).comp (id'.prod bothTails_poly)

theorem pivots_poly : ComputableInPolyTime (fun p : Nat × System => pivots p.1 p.2) I Ns := by
  let check := candidate_poly.comp ((fst I U).snd'.prod (snd I U))
  exact filterWithInput (test := fun (p : Nat × System) j => candidate p.2 j)
    (unary_range' (fst U S)) check

theorem reads_poly : ComputableInPolyTime (fun p : Row × Nat => reads p.1 p.2)
    (encPair R U) B := by
  let x := listGetDWithInput (rowCoeffs_poly.comp (fst R U)) (snd R U) 0
  exact bne x (const 0)

theorem covered_poly :
    ComputableInPolyTime (fun p : System × List Nat => covered p.1 p.2) K B := by
  let A := encPair K R
  let x := fst A U
  let incident := filterWithInput (test := fun (p : (System × List Nat) × Row) j => reads p.2 j)
    (fst K R).snd' (reads_poly.comp (x.snd'.prod (snd A U)))
  exact allWithInput (test := fun (p : System × List Nat) r => (p.2.filter (reads r)).length == 1)
    (fst S Ns) (beq ((length_list U).comp incident) (const 1))

theorem blockList_poly :
    ComputableInPolyTime (fun p : System × List Nat => blockList p.1 p.2) K Ws := by
  let x := bothTails_poly.comp ((fst K U).fst'.prod (snd K U))
  let two := cons' x.fst' (cons' x.snd' (const []))
  let forms := flatMapWithInput
    (f := fun (p : System × List Nat) j => [tail j (axes p.1 j).1,tail j (axes p.1 j).2])
    (snd S Ns) two
  exact (CanonicalResidual.AutarkyProfile.dedup_poly W).comp forms

theorem disjoint_poly : ComputableInPolyTime disjoint Ws B := by
  let C := encPair Ws W
  let first := (fst C W).snd'
  let last := snd C W
  let check := bool_or' (beq first last) (separate_poly.comp (first.prod last))
  let inner := allWithInput (test := fun (p : List Word × Word) v => p.2 == v || separate p.2 v)
    (fst Ws W) check
  exact allWithInput (test := fun (xs : List Word) u => xs.all (fun v => u == v || separate u v)) id' inner

private theorem pole_poly :
    ComputableInPolyTime (fun p : Nat × Row => ParallelPivot.pole p.1 p.2) (encPair U R) E := by
  let c := listGetDWithInput (rowCoeffs_poly.comp (snd U R)) (fst U R) 0
  have product : ComputableInPolyTime (fun p : F × F => p.1 * (p.2+2)) (encPair E E) E := .of_finite _
  exact product.comp (c.prod (rowRhs_poly.comp (snd U R)))

private theorem idx_agrees (xs : List Word) (w : Word) :
    @List.idxOf Word instBEqOfDecidableEq w xs = xs.idxOf w := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

private theorem endpoint_poly :
    ComputableInPolyTime (fun p : List Word × (Nat × Row) => endpoint p.1 p.2.1 p.2.2)
      (encPair Ws (encPair U R)) P := by
  let r := snd Ws (encPair U R)
  let ws := fst Ws (encPair U R)
  let wanted := tail_poly.comp r
  let key := unary_to_binary.comp ((idxOf W).comp (ws.prod wanted))
  exact (key.prod (pole_poly.comp r)).of_enc_eq (fun p => by
    simp only [endpoint,Function.comp_apply,idx_agrees])

theorem links_poly :
    ComputableInPolyTime (fun p : (System × List Nat) × List Word => links p.1.1 p.1.2 p.2)
      (encPair K Ws) Ts := by
  let x := fst (encPair K Ws) U
  let j := snd (encPair K Ws) U
  let ax := axes_poly.comp (x.fst'.fst'.prod j)
  let first := endpoint_poly.comp (x.snd'.prod (j.prod ax.fst'))
  let last := endpoint_poly.comp (x.snd'.prod (j.prod ax.snd'))
  exact mapWithInput (f := fun (p : (System × List Nat) × List Word) j => packet p.1.1 p.2 j)
    (fst K Ws).snd' (first.prod last)

theorem scan_poly : ComputableInPolyTime (fun p : Nat × System => scan p.1 p.2) I (encOption Q) := by
  let base := (snd U S).prod pivots_poly
  let data := (id'.prod blockList_poly).comp base
  let good := bool_and' (covered_poly.comp (fst K Ws)) (disjoint_poly.comp (snd K Ws))
  let result := (snd K Ws).prod links_poly
  exact (good.ite ((optionSome Q).comp result) (const none)).comp data

theorem solve_poly : ComputableInPolyTime (fun p : Nat × System => solve p.1 p.2)
    I (encOption B) := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) q => ResidueReadouts.solve q)
    scan_poly (const none) (ResidueReadouts.solve_poly.comp (snd I Q))
  exact run.of_enc_eq (fun p => by cases h : scan p.1 p.2 <;> simp [solve,h])

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout
