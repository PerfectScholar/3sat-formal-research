import ResidualUniqueAutarkyBlocks

/-! A native deterministic polynomial bound for the distinct-clause construction. -/
namespace CanonicalResidual.AutarkyProfile.UniqueBlocks

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encNames := encList encNat
private abbrev encNames2 := encPair encNat encNat
private abbrev encCtx := encPair encCNF encNat

private theorem tag_poly :
    ComputableInPolyTime (fun p : Nat × Nat => tag p.1 p.2) encNames2 encNat := by
  let x := fst encNat encNat
  let y := snd encNat encNat
  have h := binary_lt.ite (binary_add' (binary_mul' y y) x) (binary_add' (binary_add' (binary_mul' x x) x) y)
  exact h.of_enc_eq fun p => congrArg encNat (by simp only [Nat.pair,decide_eq_true_eq])

private theorem main_poly : ComputableInPolyTime main encCNF encCNF :=
  parity_image_poly.comp ((const 4).prod id')

private theorem demand_poly : ComputableInPolyTime demand encCNF encUnary := by
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF encUnary := by fun_prop
  have lhs := size.comp main_poly
  have rhs : ComputableInPolyTime (fun _ : CNF Nat => guard.length) encCNF encUnary := const _
  have count := unary_add' ((unary_lt' lhs rhs).ite rhs lhs) (const 1)
  apply count.of_enc_eq
  intro f
  apply congrArg encUnary
  by_cases h : (main f).length < guard.length
  · simp only [demand,Function.comp_def,decide_eq_true_eq,h,ite_true,max_eq_right h.le]
  · simp only [demand,Function.comp_def,decide_eq_true_eq,h,ite_false,max_eq_left (Nat.le_of_not_gt h)]

private theorem range_nat {A : Type} {enc : A ↪ List Bool} {count : A → Nat}
    (size : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun a => List.range (count a)) enc encNames := by
  have h := (map unary_to_binary).comp (range.comp size)
  apply h.of_enc_eq
  intro a
  simp [Function.comp_def]

private theorem indices_poly : ComputableInPolyTime indices encCNF encNames :=
  range_nat (unary_add' demand_poly (const 2))

private theorem block_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => block p.1 p.2) encCtx encCNF := by
  have h := (decide_eq' (snd encCNF encNat) (const 0)).ite
    (main_poly.comp (fst encCNF encNat)) (const guard)
  exact h.of_enc_eq fun p => congrArg encCNF (by simp only [block,Function.comp_def,decide_eq_true_eq])

private theorem relabel_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.relabel (tag p.1))
      (encPair encNat encCNF) encCNF := by
  have renamed : ComputableInPolyTime (fun p : Nat × Literal Nat => (tag p.1 p.2.1,p.2.2))
      (encPair encNat encLit) encLit := by
    let name := fst encNat encLit
    let literal := snd encNat encLit
    exact (tag_poly.comp (name.prod literal.fst')).prod literal.snd'
  have rows : ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (tag p.1))
      (encPair encNat encRow) encRow :=
    mapWith renamed (fst encNat encRow) (snd encNat encRow)
  exact mapWith rows (fst encNat (encList encRow)) (snd encNat (encList encRow))

private theorem copy_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => copy p.1 p.2) encCtx encCNF :=
  relabel_poly.comp ((snd encCNF encNat).prod block_poly)

private theorem core_poly : ComputableInPolyTime coreRows encCNF encCNF :=
  flatMapWithInput (f := copy) indices_poly copy_poly

private theorem other_poly :
    ComputableInPolyTime (fun p : Nat × Nat => other p.1 p.2) encNames2 encNat := by
  let i := fst encNat encNat
  let j := snd encNat encNat
  have first := binary_add' j (const 1)
  have h := (binary_lt.comp (first.prod i)).ite first (binary_add' j (const 2))
  exact h.of_enc_eq fun p => congrArg encNat (by simp only [other,Function.comp_def,decide_eq_true_eq])

private theorem boost_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => boost p.1.1 p.1.2 p.2)
      (encPair encNames2 encNat) encRow := by
  let origin := tag_poly.comp (fst encNames2 encNat)
  let voter := snd encNames2 encNat
  have a := tag_poly.comp (voter.prod (const 2))
  have b := tag_poly.comp (voter.prod (const 4))
  exact cons' (origin.prod (const false))
    (cons' (a.prod (const false)) (cons' (b.prod (const false)) (const [])))

private theorem votes_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat => votes p.1.1 p.1.2 p.2)
      (encPair encCtx encNat) encCNF := by
  let input := encPair encCtx encNat
  have choices := range_nat (demand_poly.comp (fst encCtx encNat).fst')
  let parameters := fst input encNat
  let j := snd input encNat
  let i := parameters.fst'.snd'
  let v := parameters.snd'
  have name := other_poly.comp (i.prod j)
  have row := boost_poly.comp ((i.prod v).prod name)
  exact mapWithInput (f := fun (p : (CNF Nat × Nat) × Nat) t => boost p.1.2 p.2 (other p.1.2 t))
    choices row

private theorem targets_poly : ComputableInPolyTime targets encCNF encNames := by
  have names := CNF.computableInPolyTime_distinctVars encNat
  exact (filter (bool_and' (bne id' (const 2)) (bne id' (const 4)))).comp names

private theorem boostRows_poly : ComputableInPolyTime boostRows encCNF encCNF := by
  have all := flatMapWithInput
    (f := fun (p : CNF Nat × Nat) v => votes p.1 p.2 v)
    (targets_poly.comp block_poly) votes_poly
  exact flatMapWithInput
    (f := fun f i => (targets (block f i)).flatMap (votes f i)) indices_poly all

theorem image_poly : ComputableInPolyTime image encCNF encCNF :=
  uniqueRows_poly.comp (listAppend' core_poly boostRows_poly)

end CanonicalResidual.AutarkyProfile.UniqueBlocks

#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.image_poly
