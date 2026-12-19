import ResidualSignedChoiceHallPairSaturationScan
import ResidualSignedChoiceHallCutsNative

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encSignQuery
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev A := encPair P L

private theorem optionRows_poly : ComputableInPolyTime (fun q : SignQuery => q.2.2) P Ms :=
  (snd V (encPair V Ms)).snd'

private theorem capacityNames_poly : ComputableInPolyTime (fun q : SignQuery => q.2.1) P V :=
  (snd V (encPair V Ms)).fst'

private theorem optCount_poly : ComputableInPolyTime (fun q : SignQuery => q.2.2.length) P encUnary :=
  (length_list M).comp optionRows_poly

theorem menu_poly : ComputableInPolyTime (fun p : SignQuery × Literal Nat => menu p.1 p.2) A V := by
  let data := fst P L
  let literal := snd P L
  have list := optionRows_poly.comp data
  have index := literal.fst'
  have fromList := listGetDWithInput list (binary_min_unary' ((length_list M).comp list) index)
    (([],[]) : List Nat × List Nat)
  have lookup : ComputableInPolyTime (fun p : SignQuery × Literal Nat => p.1.2.2.getD p.2.1 ([],[])) A M := by
    refine fromList.of_enc_eq ?_
    intro p
    change M (p.1.2.2.getD p.2.1 ([],[])) = M (p.1.2.2.getD (min p.1.2.2.length p.2.1) ([],[]))
    by_cases bound : p.2.1 < p.1.2.2.length
    · rw [Nat.min_eq_right bound.le]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt bound),List.getD_eq_default _ _ (Nat.le_refl _),
        List.getD_eq_default _ _ (Nat.le_of_not_lt bound)]
  exact literal.snd'.ite lookup.snd' lookup.fst'

theorem goodPin_poly : ComputableInPolyTime (fun p : SignQuery × Literal Nat => goodPin p.1 p.2) A B := by
  let P' := encPair A N
  have distinct := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp menu_poly)
  have inside := allWithInput (test := fun (p : SignQuery × Literal Nat) v => p.1.2.1.contains v)
    menu_poly (contains (capacityNames_poly.comp (fst A N).fst') (snd A N))
  exact bool_and' (beq distinct (const (encOut := encUnary) 2)) inside

theorem overlap_poly : ComputableInPolyTime (fun p : (SignQuery × Literal Nat) × Literal Nat => overlap p.1.1 p.1.2 p.2)
    (encPair A L) B := by
  let P' := encPair A L
  let base := fst A L
  let rhs := snd A L
  have xs := menu_poly.comp base
  have ys := menu_poly.comp (base.fst'.prod rhs)
  exact anyWithInput (test := fun (p : (SignQuery × Literal Nat) × Literal Nat) v => (menu p.1.1 p.2).contains v)
    xs (contains (ys.comp (fst P' N)) (snd P' N))

theorem alphabet_poly : ComputableInPolyTime alphabet P R := by
  have ranges : ComputableInPolyTime (fun q : SignQuery => List.range q.2.2.length) P V :=
    ((map unary_to_binary).comp (unary_range' optCount_poly)).of_enc_eq (fun _ => by simp)
  let v := snd V N
  have pair := cons' (v.prod (const (encOut := B) false))
    (cons' (v.prod (const (encOut := B) true)) (const (encOut := R) []))
  exact (flatMapWithInput (f := fun (_ : List Nat) x => [(x,false),(x,true)]) id' pair).comp ranges

theorem violates_poly : ComputableInPolyTime (fun p : SignQuery × Pins => violates p.1 p.2) (encPair P R) B := by
  let q := fst P R
  let ps := snd P R
  have width := (length_list L).comp ps
  have first := (headD (encA := L) (encL := R) (0,false)).comp ps
  have second : ComputableInPolyTime (fun p : SignQuery × Pins => p.2.getD 1 (0,false)) (encPair P R) L := by
    simpa only [List.getD_eq_getElem?_getD] using listGetDWithInput ps (const 1) ((0,false) : Literal Nat)
  have single := bool_not.comp (goodPin_poly.comp (q.prod first))
  have duo := overlap_poly.comp ((q.prod first).prod second)
  exact (beq width (const (encOut := encUnary) 1)).ite single
    ((beq width (const (encOut := encUnary) 2)).ite duo (const false))

theorem compile_poly : ComputableInPolyTime compile P C :=
  (map denial_poly).comp (filterWithInput (test := violates) ((plans_poly 2).comp alphabet_poly) violates_poly)

theorem gate_poly : ComputableInPolyTime gate P B := by
  have needed := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp capacityNames_poly)
  have twice := unary_mul' (const 2) optCount_poly
  let pair := snd P M
  have narrow : ComputableInPolyTime (fun xs : List Nat => decide (xs.dedup.length ≤ 2)) V B :=
    unary_le' ((length_list N).comp (AutarkyProfile.dedup_poly N)) (const 2)
  have first : ComputableInPolyTime (fun p : SignQuery × (List Nat × List Nat) => decide (p.2.1.dedup.length ≤ 2))
      (encPair P M) B := narrow.comp pair.fst'
  have second : ComputableInPolyTime (fun p : SignQuery × (List Nat × List Nat) => decide (p.2.2.dedup.length ≤ 2))
      (encPair P M) B := narrow.comp pair.snd'
  exact bool_and' (beq needed twice) (allWithInput (test := fun (_ : SignQuery) (pair : List Nat × List Nat) =>
    decide (pair.1.dedup.length ≤ 2) && decide (pair.2.dedup.length ≤ 2)) optionRows_poly (bool_and' first second))

theorem solve_poly : ComputableInPolyTime solve P (encOption B) :=
  gate_poly.ite ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp compile_poly)) (const none)

theorem alphabet_size (q : SignQuery) : (alphabet q).length = 2 * q.2.2.length := by
  simp [alphabet,List.length_flatMap,Nat.mul_comm]

theorem compile_count (q : SignQuery) : (compile q).length ≤ (2*q.2.2.length+1)^2 := by
  simp only [compile,List.length_map]
  rw [← alphabet_size]
  exact (List.length_filter_le _ _).trans (plans_count 2 _)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation
