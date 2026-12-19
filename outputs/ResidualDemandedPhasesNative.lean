import ResidualDemandedPhases

/-! The context gate and all attempted phase decisions run in native polynomial time. -/
namespace CanonicalResidual.DemandedPhases

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames
abbrev encInput := encPair encCNF encRegion
private abbrev encPhase := encPair encBool encBool
private abbrev encCase := encPair encInput encPhase
private abbrev encAnswer := encOption encBool

theorem fix_poly : ComputableInPolyTime (fun p : CNF Nat × (TwoTerminal.Ends × Phase) =>
      fix p.1 p.2.1 p.2.2) (encPair encCNF (encPair encEnds encPhase)) encCNF := by
  let data := fst encCNF (encPair encEnds encPhase)
  let select := snd encCNF (encPair encEnds encPhase)
  let border := select.fst'
  let bits := select.snd'
  have first := TwoTerminal.restrict_poly.comp (data.prod (border.fst'.prod bits.fst'))
  exact TwoTerminal.restrict_poly.comp (first.prod (border.snd'.prod bits.snd'))

theorem outerPhase_poly : ComputableInPolyTime (fun p : Input × Phase => outerPhase p.1 p.2) encCase encCNF := by
  let base := fst encInput encPhase
  let bits := snd encInput encPhase
  let q := base.snd'
  have core := TwoTerminal.outsideRows_poly.comp (base.fst'.prod q.snd')
  exact fix_poly.comp (core.prod (q.fst'.prod bits))

theorem finishUnits_poly : ComputableInPolyTime finishUnits encCNF encAnswer := by
  have empty := contains (id' (encIn := encCNF)) (const ([] : Clause Nat))
  exact (empty.ite (const (some false)) TwoTerminal.finishBinary_poly).comp Probe.unit_poly

theorem phaseAnswer_poly : ComputableInPolyTime (fun p : Input × Phase => phaseAnswer p.1 p.2) encCase encAnswer := by
  have outer := finishUnits_poly.comp outerPhase_poly
  have inner : ComputableInPolyTime (fun p : Input × Phase => finishUnits (innerPhase p.1 p.2)) encCase encAnswer :=
    finishUnits_poly.comp TwoTerminal.specification_poly
  have unknown := (beq inner (const (some false))).ite (const (encOut := encAnswer) (some false)) (const none)
  have known := (snd encCase encBool).ite (inner.comp (fst encCase encBool)) (const (some false))
  have machine := optionElimWithInput
    (body := fun (p : Input × Phase) (b : Bool) => if b then finishUnits (innerPhase p.1 p.2) else some false)
    outer unknown known
  apply machine.of_enc_eq
  intro p
  change encAnswer (phaseAnswer p.1 p.2) = encAnswer
    ((finishUnits (outerPhase p.1 p.2)).elim
      (if finishUnits (innerPhase p.1 p.2) == some false then some false else none)
      (fun b => if b then finishUnits (innerPhase p.1 p.2) else some false))
  unfold phaseAnswer
  cases h : finishUnits (outerPhase p.1 p.2) with
  | none => rfl
  | some b => cases b <;> rfl

theorem resolve_poly : ComputableInPolyTime resolve (encList encAnswer) encAnswer := by
  let enc := encList encAnswer
  have anyYes := contains (id' (encIn := enc)) (const (some true))
  have allNo := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false) id'
    (beq (snd enc encAnswer) (const (some false)))
  exact anyYes.ite (const (some true)) (allNo.ite (const (some false)) (const none))

theorem solve_poly : ComputableInPolyTime solve encInput encAnswer := by
  have phases := mapWithInput (f := phaseAnswer) (const (encIn := encInput) (encOut := encList encPhase) TwoTerminal.bits)
    phaseAnswer_poly
  exact TwoTerminal.checkLayout_poly.ite (resolve_poly.comp phases) (const none)

end CanonicalResidual.DemandedPhases

#print axioms CanonicalResidual.DemandedPhases.phaseAnswer_poly
#print axioms CanonicalResidual.DemandedPhases.solve_poly
