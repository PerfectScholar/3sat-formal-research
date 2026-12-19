import ResidualSignedChoiceHallCuts

namespace CanonicalResidual.SignedChoice.HallCuts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C V
private abbrev H := encPair Q R

private theorem served_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => served p.1 p.2)
    (encPair R R) B := by
  let I := encPair R R
  exact anyWithInput (test := fun (p : Pins × Clause Nat) l => p.2.contains l) (fst R R)
    (contains (fst I L).snd' (snd I L))

theorem neighborhood_poly : ComputableInPolyTime (fun p : Query × Pins => neighborhood p.1 p.2) H V := by
  let I := encPair H N
  let context := fst H N
  let index := snd H N
  let formula := context.fst'.fst'
  have boundedIndex := binary_min_unary' ((length_list R).comp formula) index
  have read := listGetDWithInput formula boundedIndex ([] : Clause Nat)
  have clause : ComputableInPolyTime (fun x : (Query × Pins) × Nat => x.1.1.1.getD x.2 []) I R := by
    refine read.of_enc_eq ?_
    intro x
    change R (x.1.1.1.getD x.2 []) = R (x.1.1.1.getD (min x.1.1.1.length x.2) [])
    by_cases valid : x.2 < x.1.1.1.length
    · rw [Nat.min_eq_right valid.le]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt valid),List.getD_eq_default _ _ (Nat.le_refl _),
        List.getD_eq_default _ _ (Nat.le_of_not_lt valid)]
  have included := served_poly.comp (context.snd'.prod clause)
  have rows := filterWithInput (test := fun (p : Query × Pins) i => served p.2 (p.1.1.getD i [])) (fst Q R).snd' included
  exact (AutarkyProfile.dedup_poly N).comp rows

theorem deficient_poly : ComputableInPolyTime (fun p : Query × Pins => deficient p.1 p.2) H B := by
  let group := snd Q R
  have size := (length_list L).comp group
  have distinct := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp group))
  have neighbors := (length_list N).comp neighborhood_poly
  exact bool_and' (beq distinct size) (unary_lt' neighbors size)

theorem alphabet_poly : ComputableInPolyTime alphabet C R := by
  let v := snd V N
  have pair := cons' (v.prod (const (encOut := B) false))
    (cons' (v.prod (const (encOut := B) true)) (const (encOut := R) []))
  exact (flatMapWithInput (f := fun (_ : List Nat) x => [(x,false),(x,true)]) id' pair).comp
    (CNF.computableInPolyTime_distinctVars N)

theorem denial_poly : ComputableInPolyTime denial R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem cuts_poly (cap : Nat) : ComputableInPolyTime (cuts cap) Q C :=
  (map denial_poly).comp (filterWithInput (test := deficient)
    (((plans_poly cap).comp alphabet_poly).comp (fst C V)) deficient_poly)

theorem augment_poly (cap : Nat) : ComputableInPolyTime (augment cap) Q C :=
  listAppend' (fst C V) (cuts_poly cap)

theorem rejects_poly (cap : Nat) : ComputableInPolyTime (rejects cap) Q B :=
  Probe.emptyRow_poly.comp (Probe.unit_poly.comp (augment_poly cap))

theorem alphabet_length (f : CNF Nat) : (alphabet f).length = 2*f.numVars := by
  simp [alphabet,List.length_flatMap,CNF.length_distinctVars,Nat.mul_comm]

theorem cuts_count (cap : Nat) (q : Query) : (cuts cap q).length ≤ (2*q.1.numVars+1)^cap := by
  simp only [cuts,List.length_map]
  rw [← alphabet_length]
  exact (List.length_filter_le _ _).trans (plans_count cap _)

end CanonicalResidual.SignedChoice.HallCuts
