import ResidualComplementaryTripleReadNative

/-! Discover and apply the certified projection using only the binary CNF. -/
namespace CanonicalResidual.ComplementaryTriple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encAtCandidate := encPair encInput encRow

private theorem inInput_poly (test : Anchor → Clause Nat → Bool)
    (poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => test p.1 p.2) encAtRow encBool) :
    ComputableInPolyTime (fun p : (Anchor × CNF Nat) × Clause Nat => test p.1.1 p.2) encAtCandidate encBool := by
  have run := poly.comp ((fst encInput encRow).fst'.prod (snd encInput encRow))
  exact run.of_enc_eq (fun _ => rfl)

private theorem cut_poly (test : Anchor → Clause Nat → Bool)
    (poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => test p.1 p.2) encAtRow encBool) :
    ComputableInPolyTime (fun p : Anchor × CNF Nat => p.2.filter (test p.1)) encInput encCNF := by
  exact filterWithInput (test := fun (p : Anchor × CNF Nat) r => test p.1 r)
    (snd encAnchor encCNF) (inInput_poly test poly)

private theorem remainder_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => remainder p.1 p.2) encInput encCNF :=
  cut_poly (fun k r => !touches k r) (bool_not.comp touches_poly)

private theorem closed_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => closed p.1 p.2) encInput encCNF :=
  cut_poly (fun k r => touches k r && sealed k r) (bool_and' touches_poly sealed_poly)

private theorem crossing_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => crossing p.1 p.2) encInput encCNF :=
  cut_poly (fun k r => touches k r && !sealed k r) (bool_and' touches_poly (bool_not.comp sealed_poly))

private theorem anchorTest_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => isAnchor p.1 p.2) encAtRow encBool :=
  sameRow_poly.comp ((snd encAnchor encRow).prod (headRow_poly.comp (fst encAnchor encRow)))

private theorem oppositeTest_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => isOpposite p.1 p.2)
    encAtRow encBool := by
  have signs := (ComputableInPolyTime.map flip_poly).comp (headRow_poly.comp (fst encAnchor encRow))
  have run := sameRow_poly.comp ((snd encAnchor encRow).prod signs)
  exact run.of_enc_eq (fun _ => rfl)

private theorem closedOK_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => closedOK p.1 p.2) encInput encBool := by
  have positive := inInput_poly isAnchor anchorTest_poly
  have negative := inInput_poly isOpposite oppositeTest_poly
  have yes := anyWithInput (test := fun (p : Anchor × CNF Nat) r => isAnchor p.1 r) closed_poly positive
  have no := anyWithInput (test := fun (p : Anchor × CNF Nat) r => isOpposite p.1 r) closed_poly negative
  have rest := allWithInput (test := fun (p : Anchor × CNF Nat) r => isAnchor p.1 r || isOpposite p.1 r)
    closed_poly (bool_or' positive negative)
  exact bool_and' (bool_and' yes no) rest

theorem ready_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => ready p.1 p.2) encInput encBool := by
  have three := decide_eq' ((length_list encRow).comp crossing_poly) (const (encOut := encUnary) 3)
  have valid := allWithInput (test := fun (p : Anchor × CNF Nat) r => linkOK p.1 r)
    crossing_poly (inInput_poly linkOK linkOK_poly)
  have built := bool_and' (bool_and' (bool_and' (distinct_poly.comp (fst encAnchor encCNF)) closedOK_poly) three) valid
  exact built.of_enc_eq (fun _ => rfl)

private abbrev encPhase := encPair encBool (encPair encBool encBool)

private theorem atPhase_poly : ComputableInPolyTime (fun p : Phase × Nat => atPhase p.1 p.2)
    (encPair encPhase encNat) encBool := by
  let s := fst encPhase encNat
  let i := snd encPhase encNat
  exact ite_decide (decide_eq' i (const 0)) s.fst'
    (ite_decide (decide_eq' i (const 1)) s.snd'.fst' s.snd'.snd')

private theorem pass_poly : ComputableInPolyTime (fun p : Phase × Inner => pass p.1 p.2)
    (encPair encPhase encInner) encBool := by
  let phase := fst encPhase encInner
  let p := snd encPhase encInner
  have left := beq (atPhase_poly.comp (phase.prod p.fst'.fst')) p.fst'.snd'
  have right := beq (atPhase_poly.comp (phase.prod p.snd'.fst')) p.snd'.snd'
  exact bool_or' left right

private abbrev encConstraints := encPair encInner (encPair encInner encInner)

private theorem closedExtension_poly : ComputableInPolyTime (fun p : Inner × Inner × Inner => extension p.1 p.2.1 p.2.2 false false false)
    encConstraints encBool := by
  let qs := fst encConstraints encPhase
  let phase := snd encConstraints encPhase
  have build (t : (Inner × Inner × Inner) × Phase → Inner)
      (h : ComputableInPolyTime t (encPair encConstraints encPhase) encInner) := pass_poly.comp (phase.prod h)
  have yes := bool_and' (bool_and' (build _ qs.fst') (build _ qs.snd'.fst')) (build _ qs.snd'.snd')
  have test : ComputableInPolyTime (fun p : (Inner × Inner × Inner) × Phase =>
      pass p.2 p.1.1 && pass p.2 p.1.2.1 && pass p.2 p.1.2.2) (encPair encConstraints encPhase) encBool :=
    yes.of_enc_eq (fun _ => rfl)
  apply (anyWithInput (test := fun (p : Inner × Inner × Inner) s => pass s p.1 && pass s p.2.1 && pass s p.2.2)
    (const (encIn := encConstraints) (encOut := encList encPhase) phases) test).of_enc_eq
  intro p
  simp [extension]

theorem contract_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => contract p.1 p.2) encInput encCNF := by
  have link (j : Nat) := readLink_poly.comp ((fst encAnchor encCNF).prod ((getRow_poly j).comp crossing_poly))
  let x := link 0
  let y := link 1
  let z := link 2
  have guard := closedExtension_poly.comp (x.snd'.prod (y.snd'.prod z.snd'))
  have row := cons' x.fst' (cons' y.fst' (cons' z.fst' (const [])))
  have done := guard.ite remainder_poly (cons' row remainder_poly)
  exact done.of_enc_eq (fun _ => rfl)

theorem pickAnchor_poly : ComputableInPolyTime pickAnchor encCNF (encOption encRow) := by
  have width := decide_eq' (length_list encLit) (const (encOut := encUnary) 3)
  let row := snd encCNF encRow
  have tryIt := ready_poly.comp ((anchorOf_poly.comp row).prod (fst encCNF encRow))
  exact findWithInput (test := fun f r => ready (anchorOf r) f) (filter width) tryIt

theorem tryContract_poly : ComputableInPolyTime tryContract encCNF (encOption encCNF) := by
  let row := snd encCNF encRow
  have run := contract_poly.comp ((anchorOf_poly.comp row).prod (fst encCNF encRow))
  apply (optionElimWithInput (body := fun (f : CNF Nat) r => some (contract (anchorOf r) f)) pickAnchor_poly
    (const none) ((optionSome encCNF).comp run)).of_enc_eq
  intro f
  cases h : pickAnchor f <;> simp [tryContract,h]

def intact : CNF Nat := [[(0,true),(1,true),(2,true)],[(2,false),(0,false),(1,false)],
  [(3,true),(0,false),(1,true)],[(1,false),(4,false),(2,true)],[(0,true),(2,false),(5,true)]]

def shifted : CNF Nat := [[(0,true),(1,true),(2,true)],[(2,false),(0,false),(1,false)],
  [(3,true),(0,false),(1,true)],[(1,false),(4,false),(2,true)],[(0,true),(2,true),(5,true)]]

theorem intact_contracts : tryContract intact = some [[(3,true),(4,false),(5,true)]] := by decide

theorem shifted_disappears : tryContract shifted = some [] := by decide

theorem external_use_refuses : tryContract (intact ++ [[(1,true)]]) = none := by decide

theorem computableInPolyTime_remainder : ComputableInPolyTime (fun p : Anchor × CNF Nat => remainder p.1 p.2)
    encInput encCNF := remainder_poly

theorem computableInPolyTime_isAnchor : ComputableInPolyTime (fun p : Anchor × Clause Nat => isAnchor p.1 p.2)
    encAtRow encBool := anchorTest_poly

theorem computableInPolyTime_isOpposite : ComputableInPolyTime (fun p : Anchor × Clause Nat => isOpposite p.1 p.2)
    encAtRow encBool := oppositeTest_poly

theorem computableInPolyTime_atPhase : ComputableInPolyTime (fun p : Phase × Nat => atPhase p.1 p.2)
    (encPair (encPair encBool (encPair encBool encBool)) encNat) encBool := atPhase_poly

end CanonicalResidual.ComplementaryTriple

#print axioms CanonicalResidual.ComplementaryTriple.tryContract_poly
#print axioms CanonicalResidual.ComplementaryTriple.intact_contracts
#print axioms CanonicalResidual.ComplementaryTriple.shifted_disappears
