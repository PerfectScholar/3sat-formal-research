import ResidualCyclicWindowTransfer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 22500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev Q := encPair N (encPair N (encPair N N))
private abbrev Qs := encList Q
private abbrev S := encPair B (encPair B B)
private abbrev Ss := encList S
private abbrev M := encPair S S
private abbrev T := encList M
private abbrev Ts := encList T

private theorem name_at_poly : ComputableInPolyTime (fun p : List Nat × Nat => nameAt p.1 p.2)
    (encPair Ns U) N := by
  let os := fst Ns U
  let i := unary_mod' (snd Ns U) ((length_list N).comp os)
  exact listGetDWithInput os i 0

private theorem bag_at_poly : ComputableInPolyTime (fun p : List Nat × Nat => bagAt p.1 p.2)
    (encPair Ns U) Q := by
  let atIndex (j : Nat) := name_at_poly.comp
    ((fst Ns U).prod (unary_add' (snd Ns U) (const j)))
  exact (atIndex 0).prod ((atIndex 1).prod ((atIndex 2).prod (atIndex 3)))

theorem bags_poly : ComputableInPolyTime bags Ns Qs :=
  mapWithInput (f := bagAt) ((range.comp (length_list N))) bag_at_poly

theorem names_poly : ComputableInPolyTime names Q Ns := by
  let A := encPair N N
  let Bq := encPair N A
  let x := fst N Bq
  let rest := snd N Bq
  exact cons' x (cons' rest.fst' (cons' rest.snd'.fst' (cons' rest.snd'.snd' (const []))))

private theorem contained_poly : ComputableInPolyTime (fun p : Bag × Clause Nat => contained p.1 p.2)
    (encPair Q R) B := by
  let A := encPair Q R
  let fields := names_poly.comp (fst A L).fst'
  let lit := (snd A L).fst'
  exact allWithInput (test := fun (p : Bag × Clause Nat) l => (names p.1).contains l.1)
    (snd Q R) (contains fields lit)

private theorem inside_poly : ComputableInPolyTime (fun p : Formula × Bag => inside p.1 p.2)
    (encPair C Q) C := by
  let A := encPair C Q
  let test := contained_poly.comp ((fst A R).snd'.prod (snd A R))
  exact filterWithInput (test := fun (p : Formula × Bag) r => contained p.2 r) (fst C Q) test

theorem valuation_poly : ComputableInPolyTime
    (fun p : (Bag × State × State) × Nat => valuation p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair Q M) N) B := by
  let A := encPair Q M
  let v := snd A N
  let bag := (fst A N).fst'
  let pair := (fst A N).snd'
  let left := pair.fst'
  let right := pair.snd'
  let compute := (decide_eq' v bag.fst').ite left.fst'
    ((decide_eq' v bag.snd'.fst').ite left.snd'.fst'
      ((decide_eq' v bag.snd'.snd'.fst').ite left.snd'.snd'
        ((decide_eq' v bag.snd'.snd'.snd').ite right.snd'.snd' (const false))))
  exact compute.of_enc_eq (fun _ => by simp only [valuation,decide_eq_true_eq])

private theorem row_eval_poly : ComputableInPolyTime
    (fun q : (Bag × State × State) × Clause Nat => q.2.eval (valuation q.1.1 q.1.2.1 q.1.2.2))
    (encPair (encPair Q M) R) B := by
  let A := encPair Q M
  let D := encPair A R
  let l := snd D L
  let value := valuation_poly.comp ((fst D L).fst'.prod l.fst')
  let litTest := beq (encA := encPair D L) (encB := B)
    (left := fun p => valuation p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1) (right := fun p => p.2.2) value l.snd'
  exact anyWithInput
    (test := fun (q : (Bag × State × State) × Clause Nat) l => valuation q.1.1 q.1.2.1 q.1.2.2 l.1 == l.2)
    (snd A R) litTest

private theorem transition_poly : ComputableInPolyTime
    (fun p : (Formula × Bag) × (State × State) => transition p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair C Q) M) B := by
  let F := encPair C Q
  let D := encPair F M
  let pair := snd F M
  let left := pair.fst'
  let right := pair.snd'
  let jobs := inside_poly.comp (fst F M)
  let atRow := row_eval_poly.comp
    (((fst D R).fst'.snd'.prod (fst D R).snd').prod (snd D R))
  let good := allWithInput
    (test := fun (p : (Formula × Bag) × (State × State)) r => r.eval (valuation p.1.2 p.2.1 p.2.2))
    jobs atRow
  exact bool_and' (bool_and' (beq left.snd'.fst' right.fst') (beq left.snd'.snd' right.snd'.fst')) good

theorem table_poly : ComputableInPolyTime (fun p : Formula × Bag => table p.1 p.2) (encPair C Q) T := by
  unfold table
  exact filterWithInput (test := fun (p : Formula × Bag) (m : State × State) => transition p.1 p.2 m.1 m.2)
    (const (encIn := encPair C Q) (encOut := T) moves) transition_poly

private theorem preimage_poly : ComputableInPolyTime preimage (encPair T Ss) Ss := by
  let A := encPair T Ss
  let outer := encPair A S
  let q := fst outer S
  let a := q.snd'
  let b := snd outer S
  let edge := contains (q.fst'.fst') (a.prod b)
  let someNext := anyWithInput (test := fun (p : (Table × List State) × State) b => p.1.1.contains (p.2,b))
    (fst A S).snd' edge
  exact filterWithInput (test := fun (p : Table × List State) a => p.2.any (fun b => p.1.contains (a,b)))
    (const states) someNext

private theorem follows_poly : ComputableInPolyTime (fun p : List Table × State => follows p.1 p.2)
    (encPair Ts S) B := by
  let A := encPair Ts S
  have final : ComputableInPolyTime
      (fun p : List Table × State => p.1.reverse.foldl (fun seen t => preimage (t,seen)) [p.2]) A Ss := by
    apply foldl_of_bounded_growth
      (listReverseWithInput (fst Ts S)) (cons' (snd Ts S) (const []))
      (preimage_poly.comp ((snd Ss T).prod (fst Ss T)))
    intro seen t
    exact (length_encList_sublist S (List.filter_sublist (l := states))).trans (Nat.le_add_left _ _)
  exact contains final (snd Ts S)

theorem exhaust_code_poly : ComputableInPolyTime (fun code : List Table => states.any (follows code)) Ts B :=
  anyWithInput (test := follows) (const states) follows_poly

theorem compile_poly : ComputableInPolyTime (fun p : Formula × List Nat => compile p.1 p.2)
    (encPair C Ns) Ts :=
  mapWithInput (f := fun (p : Formula × List Nat) q => table p.1 q) (bags_poly.comp (snd C Ns))
    (table_poly.comp ((fst (encPair C Ns) Q).fst'.prod (snd (encPair C Ns) Q)))

private theorem covers_bags_poly : ComputableInPolyTime (fun p : Formula × List Bag =>
    p.1.all (fun r => p.2.any (fun q => contained q r))) (encPair C Qs) B := by
  let A := encPair C Qs
  let D := encPair A R
  let yes := contained_poly.comp ((snd D Q).prod (fst D Q).snd')
  let someBag := anyWithInput (test := fun (p : (Formula × List Bag) × Clause Nat) q => contained q p.2)
    (fst A R).snd' yes
  exact allWithInput (test := fun (p : Formula × List Bag) r => p.2.any (fun q => contained q r))
    (fst C Qs) someBag

theorem valid_poly : ComputableInPolyTime (fun p : Formula × List Nat => valid p.1 p.2) (encPair C Ns) B := by
  let os := snd C Ns
  let size := unary_le' (const 4) ((length_list N).comp os)
  let unique := beq ((AutarkyProfile.dedup_poly N).comp os) os
  let span := covers_bags_poly.comp ((fst C Ns).prod (bags_poly.comp os))
  exact bool_and' (bool_and' size unique) span

theorem inspect_poly : ComputableInPolyTime (fun p : Formula × List Nat => inspect p.1 p.2)
    (encPair C Ns) (encOption B) :=
  valid_poly.ite ((optionSome B).comp (exhaust_code_poly.comp compile_poly)) (const none)

#print axioms table_poly
#print axioms compile_poly
#print axioms valid_poly
#print axioms inspect_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow
