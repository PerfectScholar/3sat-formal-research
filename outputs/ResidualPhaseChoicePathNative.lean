import ResidualPhaseChoicePath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.ProjectionWidth.ChoicePath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit blocked)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Q := encPair C R
private abbrev S := encPair encBool R
private abbrev U := encPair Q C
private abbrev X := encPair C (encPair L L)

theorem compatible_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Lit × Lit) => compatible p.1 p.2.1 p.2.2) X encBool := by
  let args := snd C (encPair L L)
  have pins := cons' args.fst' (cons' args.snd' (const []))
  exact bool_not.comp (BinaryAffine.blocked_poly.comp ((fst C (encPair L L)).prod pins))

private theorem across_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat => across p.1.1 p.1.2 p.2)
      (encPair Q R) encBool := by
  let in₀ := encPair Q R
  let in₁ := encPair in₀ L
  let atA := fst in₁ L
  have check := compatible_poly.comp (atA.fst'.fst'.fst'.prod (atA.snd'.prod (snd in₁ L)))
  have everyRight := allWithInput
    (test := fun (p : ((CNF Nat × Clause Nat) × Clause Nat) × Lit) b => compatible p.1.1.1 p.2 b)
    (fst in₀ L).snd' check
  exact allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) a => p.2.all (compatible p.1.1 a))
    (fst Q R).snd' everyRight

set_option maxHeartbeats 1000000 in
theorem ordered_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => ordered p.1 p.2) (encPair C C) encBool := by
  let I := encPair R encUnary
  let A := encList I
  let D := encPair C A
  let E := encPair D I
  let item := fst E I
  let one := item.snd'
  let two := snd E I
  have near := unary_le' two.snd' (unary_add' one.snd' (const 1))
  have nonlocal_ := across_poly.comp ((item.fst'.fst'.prod one.fst').prod two.fst')
  have accepts : ComputableInPolyTime
      (fun q : ((CNF Nat × List (Clause Nat × Nat)) × (Clause Nat × Nat)) × (Clause Nat × Nat) =>
        decide (q.2.2 ≤ q.1.2.2+1) || across q.1.1.1 q.1.2.1 q.2.1) (encPair E I) encBool :=
    bool_or' near nonlocal_
  have pairs := allWithInput (test := fun (p : (CNF Nat × List (Clause Nat × Nat)) × (Clause Nat × Nat))
      (b : Clause Nat × Nat) => decide (b.2 ≤ p.2.2+1) || across p.1.1 p.2.1 b.1) (fst D I).snd' accepts
  have anyFar := allWithInput (test := fun (p : CNF Nat × List (Clause Nat × Nat)) a =>
      p.2.all fun b => decide (b.2 ≤ a.2+1) || across p.1 a.1 b.1) (snd C A) pairs
  exact anyFar.comp ((fst C C).prod ((zipIdx R).comp (snd C C)))

private theorem live_poly : ComputableInPolyTime (fun p : Query × Lit => live p.1 p.2) (encPair Q L) encBool :=
  bool_not.comp (BinaryAffine.blocked_poly.comp ((fst Q L).fst'.prod (cons' (snd Q L) (fst Q L).snd')))

private theorem advance_poly :
    ComputableInPolyTime (fun p : (Query × State) × Clause Nat => advance p.1.1 p.1.2 p.2)
      (encPair (encPair Q S) R) S := by
  let T := encPair (encPair Q S) R
  let V := encPair T L
  let item := fst V L
  let params := (fst T L).fst'
  let st := params.snd'
  let first := (fst T L).fst'.fst'
  let lit := snd T L
  have allowed := live_poly.comp (first.prod lit)
  have edge := compatible_poly.comp (item.fst'.fst'.fst'.fst'.prod (item.snd'.prod (snd V L)))
  have next := anyWithInput (test := fun (p : ((Query × State) × Clause Nat) × Lit) b => compatible p.1.1.1.1 p.2 b)
    st.snd' edge
  have kept := filterWithInput (test := fun (p : (Query × State) × Clause Nat) a =>
      live p.1.1 a && (p.1.2.1 || p.1.2.2.any (compatible p.1.1.1 a)))
    (snd (encPair Q S) R) (bool_and' allowed (bool_or' st.fst' next))
  exact (const false).prod kept

set_option maxHeartbeats 1000000 in
theorem scan_poly : ComputableInPolyTime (fun p : Query × CNF Nat => scan p.1 p.2) U S := by
  have reversed : ComputableInPolyTime (fun p : Query × CNF Nat => p.2.reverse) U C :=
    (listReverse R).comp (snd Q C)
  have cost : PolyBounded (fun p : Query × CNF Nat => (U p).length)
      (fun p => (U p).length+3) := PolyBounded.self.add (PolyBounded.const 3)
  have loop := foldlWith_of_bounded_growth (step := advance) (fst Q C) reversed
    (const (true,([] : Clause Nat))) advance_poly cost (fun p s row seen => by
      have original : row ∈ p.2 := List.mem_reverse.mp seen
      have size : (R row).length ≤ (C p.2).length :=
        SizedListEncoding.length_elem_le (encA := R) (encL := C) p.2 row original
      let keep (a : Lit) := live p.1 a && (s.1 || s.2.any (compatible p.1.1 a))
      have nonincrease : (R (row.filter keep)).length ≤ (R row).length :=
        length_encList_sublist L List.filter_sublist
      have input : (C p.2).length ≤ (U p).length := by
        rw [length_encPair]
        omega
      have flag : (encBool false).length = 1 := rfl
      change (encPair encBool R (false,row.filter keep)).length ≤ _
      rw [length_encPair,flag]
      change 2 * 1 + 1 + (R (row.filter keep)).length ≤ _
      omega)
  apply loop.of_enc_eq
  intro p
  rw [scan,List.foldr_eq_foldl_reverse]

theorem possible_poly : ComputableInPolyTime (fun p : Query × CNF Nat => possible p.1 p.2) U encBool := by
  let inner := encPair Q S
  let q := fst Q S
  let s := snd Q S
  have endpoints := bool_not.comp (BinaryAffine.blocked_poly.comp q)
  have missing : ComputableInPolyTime (fun p : Query × State => p.2.2.isEmpty) inner encBool := by fun_prop
  have endFound := bool_or' s.fst' (bool_not.comp missing)
  exact (bool_and' endpoints endFound).comp ((fst Q C).prod scan_poly)

theorem remaining_poly : ComputableInPolyTime remaining C C :=
  filter (unary_lt' (const 2) (length_list L))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encBool) := by
  have pair := BinaryAffine.setup_poly.snd'.prod remaining_poly
  have data := ((fst C C).prod (const (encOut := R) ([] : Clause Nat))).prod (snd C C)
  have ans := (optionSome encBool).comp (bool_not.comp (possible_poly.comp data))
  exact (ordered_poly.ite ans (const none)).comp pair

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) := by
  have result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly BinaryAffine.refute_poly
    ((optionSome encBool).comp (snd C encBool))
  apply result.of_enc_eq
  intro f
  cases h : attempt f <;> simp [refute,h]

end CanonicalResidual.ProjectionWidth.ChoicePath

#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.ordered_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.scan_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoicePath.refute_poly
