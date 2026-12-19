import ResidualChoicePairTerminal
import ResidualChoiceSideProjectionNative
import ResidualChoiceSingleBlockerNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SingleBlocker (Lit encChoices)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encList encNat
private abbrev Frame := encPair C V

private theorem negativeRow_poly : ComputableInPolyTime ConflictTransversal.negativeRow R encBool := by
  have sign : ComputableInPolyTime (fun p : Clause Nat × Lit => p.2.2)
      (encPair R L) encBool := (snd R L).snd'
  have flipped : ComputableInPolyTime (fun p : Clause Nat × Lit => !p.2.2)
      (encPair R L) encBool := bool_not.comp sign
  exact allWithInput (test := fun (_ : Clause Nat) l => !l.2) (id' (encIn := R)) flipped

private theorem posPair_poly : ComputableInPolyTime posPair encNat R := by
  have node (b : Bool) :
      ComputableInPolyTime (fun x : Nat => (SingleBlocker.leftName (x,b),true)) encNat L :=
    (SingleBlocker.leftName_poly.comp (id'.prod (const b))).prod (const true)
  exact cons' (node false) (cons' (node true) (const []))

private theorem validName_poly : ComputableInPolyTime validName encNat encBool := by
  let slot := binary_mod' id' (const 4)
  exact bool_or' (decide_eq' slot (const 0)) (decide_eq' slot (const 2))

private theorem readLit_poly : ComputableInPolyTime readLit L L := by
  let code := fst encNat encBool
  exact (binary_div' code (const 4)).prod (decide_eq' (binary_mod' code (const 4)) (const 0))

theorem read_poly : ComputableInPolyTime read C C :=
  (map (map readLit_poly)).comp (filter negativeRow_poly)

private theorem checkRow_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => checkRow p.1 p.2)
      (encPair C R) encBool := by
  let input := encPair C R
  let row := snd C R
  let literal := snd input L
  let code := literal.fst'
  let paired := posPair_poly.comp (binary_div' code (const 4))
  have covered := contains (fst input L).fst' paired
  have negative : ComputableInPolyTime
      (fun p : CNF Nat × Clause Nat => p.2.all fun l => validName l.1 && p.1.contains (posPair (l.1/4)))
      input encBool :=
    allWithInput row (bool_and' (validName_poly.comp code) covered)
  let head := listHeadDWithInput row (const ((0,false) : Lit))
  let wanted := posPair_poly.comp (binary_div' head.fst' (const 4))
  exact (negativeRow_poly.comp row).ite negative (beq row wanted)

theorem checked_poly : ComputableInPolyTime checked C encBool :=
  allWithInput (test := checkRow) id' checkRow_poly

theorem original_poly : ComputableInPolyTime original encNat encNat := by
  let sq := binary_sqrt
  let off := binary_sub' id' (binary_mul' sq sq)
  exact ((binary_lt' off sq).ite off sq).of_enc_eq (fun v => by
    by_cases h : v - v.sqrt * v.sqrt < v.sqrt <;> simp [original,Nat.unpair,h])

private theorem small_poly : ComputableInPolyTime binary C C :=
  filter (unary_le' (length_list L) (const 2))

private theorem equalityRows_poly :
    ComputableInPolyTime (fun p : Nat × Nat => CommonQuotient.rows p.1 p.2 false)
      (encPair encNat encNat) C := by
  have row (b : Bool) : ComputableInPolyTime (fun p : Nat × Nat => [(p.1,b),(p.2,!b)])
      (encPair encNat encNat) R := by
    let a := (fst encNat encNat).prod (const (encOut := encBool) b)
    let b := (snd encNat encNat).prod (const (encOut := encBool) (!b))
    exact cons' a (cons' b (const []))
  exact cons' (row false) (cons' (row true) (const []))

private theorem testPair_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => testPair p.1 p.2.1 p.2.2)
      (encPair C (encPair encNat encNat)) encBool := by
  let names := snd C (encPair encNat encNat)
  let candidate := decide_eq' names.fst' names.snd'
  let query := JointPivot.implies_poly.comp ((fst C (encPair encNat encNat)).prod (equalityRows_poly.comp names))
  exact (candidate.ite (const true) query).of_enc_eq (fun _ => by simp [testPair])

private theorem representative_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => representative p.1 p.2)
      (encPair V encNat) encNat := by
  let input := encPair V encNat
  let x := snd V encNat
  let names := fst V encNat
  let u := snd input encNat
  let source := (fst input encNat).snd'
  let test := beq (original_poly.comp u) (original_poly.comp source)
  let pick := findWithInput (test := fun (p : List Nat × Nat) u => original u == original p.2) names test
  exact optionGetDWithInput pick x

set_option maxHeartbeats 700000 in
theorem merges_poly : ComputableInPolyTime merges C encBool := by
  let frame := fst Frame encNat
  let u := snd Frame encNat
  let v := representative_poly.comp (frame.snd'.prod u)
  have each : ComputableInPolyTime
      (fun p : (CNF Nat × List Nat) × Nat => testPair p.1.1 p.2 (representative p.1.2 p.2))
      (encPair Frame encNat) encBool := testPair_poly.comp (frame.fst'.prod (u.prod v))
  have all := allWithInput (test := fun (p : CNF Nat × List Nat) u => testPair p.1 u (representative p.2 u))
    (snd C V) each
  exact all.comp (small_poly.prod (CNF.computableInPolyTime_distinctVars encNat))

theorem combine_poly : ComputableInPolyTime combine C C := by
  let rename := original_poly.comp (fst encNat encBool) |>.prod (snd encNat encBool)
  let stripped := filter (bool_not.comp HornPair.tautology_poly)
  exact HornPair.clean_poly.comp (stripped.comp (map (map rename)))

theorem recover_poly : ComputableInPolyTime recover C (encOption C) := by
  let changed := merges_poly.ite combine_poly id'
  exact checked_poly.ite ((optionSome C).comp (changed.comp read_poly)) (const none)

private theorem feasible_poly :
    ComputableInPolyTime (fun p : CNF Nat × Lit => feasible p.1 p.2) (encPair C L) encBool := by
  let x := cons' (snd C L) (const [])
  exact TwoSAT.computableInPolyTime_solve.comp (listAppend' (fst C L) (cons' x (const [])))

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Lit)) C (encList L) := by
  have flatMap : ComputableInPolyTime (fun q : CNF Nat => q.flatMap id) C (encList L) :=
    flatMapWithInput (f := fun (_ : CNF Nat) r => r) (id' (encIn := C)) (snd C R)
  exact flatMap.of_enc_eq (fun q => congrArg (encList L) (List.flatten_eq_flatMap (L := q)))

private theorem distinctLits_poly :
    ComputableInPolyTime (fun q : CNF Nat => q.flatten.dedup) C (encList L) :=
  (AutarkyProfile.dedup_poly L).comp flatten_poly

theorem liveLits_poly : ComputableInPolyTime liveLits C (encList L) := by
  let pair := (small_poly.comp (fst C L)).prod (snd C L)
  let composed := feasible_poly.comp pair
  have per : ComputableInPolyTime (fun p : CNF Nat × Lit => feasible (binary p.1) p.2)
      (encPair C L) encBool := composed.of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun q l => feasible (binary q) l) distinctLits_poly per

private theorem uncheckedRows_poly : ComputableInPolyTime uncheckedRows C C := by
  let per := encPair C R
  let unitRow := cons' (snd C R) (const [])
  let query := (small_poly.comp (fst C R)).prod unitRow
  exact filterWithInput (test := fun q r => !JointPivot.implies (binary q,[r])) id'
    (bool_not.comp (JointPivot.implies_poly.comp query))

set_option maxHeartbeats 550000 in
theorem prune_poly : ComputableInPolyTime prune C C := by
  let LS := encList L
  let prepared := liveLits_poly.prod uncheckedRows_poly
  let withRow := encPair (encPair LS C) R
  have select : ComputableInPolyTime
      (fun p : (List Lit × CNF Nat) × Clause Nat => p.2.filter p.1.1.contains) withRow R :=
    filterWithInput (test := fun (p : (List Lit × CNF Nat) × Clause Nat) l => p.1.1.contains l)
      (snd (encPair LS C) R) (contains (fst withRow L).fst'.fst' (snd withRow L))
  let narrowRows := mapWithInput (f := fun (p : List Lit × CNF Nat) r => r.filter p.1.contains)
    (snd LS C) select
  exact listAppend' small_poly (narrowRows.comp prepared)

theorem terminal_poly : ComputableInPolyTime terminal C (encOption encBool) :=
  (narrow_poly.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)).comp prune_poly

theorem solve_poly : ComputableInPolyTime solve C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => terminal g) recover_poly
    (const none) (terminal_poly.comp (snd C C))).of_enc_eq (fun q => by
      cases h : recover q <;> simp [solve,h])

theorem solveChoices_poly : ComputableInPolyTime solveChoices encChoices (encOption encBool) := by
  let output := narrow_poly.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) solve_poly
  exact shape_poly.ite (output.comp project_poly) (const none)

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback
