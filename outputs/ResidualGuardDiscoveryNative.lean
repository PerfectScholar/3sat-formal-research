import ResidualGuardDiscovery

/-! Fixed native multitape bounds for proposal discovery and certification. -/
namespace CanonicalResidual.GuardDiscovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encPlan := encPair encNames (encPair encNat encBool)
private abbrev encFPlan := encPair encCNF encPlan
private abbrev encFName := encPair encCNF encNat
private abbrev encRegion := encPair encCNF encNames
private abbrev encOffer := encPair encCNF (encPair encNat encBool)

private theorem positive_poly : ComputableInPolyTime positive encRow encBool :=
  anyWithInput (test := fun _ (l : Literal Nat) => l.2) id' (snd encRow encLit).snd'

private theorem spine_poly : ComputableInPolyTime spine encCNF encCNF := filter positive_poly

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat => adjacent p.1.1 p.1.2 p.2)
      (encPair encFName encNat) encBool := by
  let input := encPair encFName encNat
  let ctx := fst input encRow
  let row := snd input encRow
  let withName := UniformAutarky.touchesAt_poly
  exact anyWithInput (spine_poly.comp (fst encFName encNat).fst')
    (bool_and' (withName.comp (ctx.fst'.snd'.prod row)) (withName.comp (ctx.snd'.prod row)))

private theorem neighborhood_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => neighborhood p.1 p.2) encFName encNames :=
  filterWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNat)) adjacent_poly

private theorem membership_poly :
    ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat => p.1.1.contains p.2.1)
      (encPair (encPair encNames encRow) encLit) encBool :=
  UniformAutarky.member_poly.comp ((fst _ encLit).fst'.prod (snd _ encLit).fst')

theorem inside_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => inside p.1 p.2)
      (encPair encNames encRow) encBool := allWithInput (snd encNames encRow) membership_poly

private theorem slice_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => slice p.1 p.2)
      (encPair encNames encRow) encRow := filterWithInput (snd encNames encRow) membership_poly

theorem closed_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => closed p.1 p.2) encRegion encBool := by
  let ctx := fst encRegion encRow
  let row := snd encRegion encRow
  let args := ctx.snd'.prod row
  have hit : ComputableInPolyTime (fun p : List Nat × Clause Nat => UniformAutarky.touches p.1 p.2)
      (encPair encNames encRow) encBool := anyWithInput (snd encNames encRow) membership_poly
  exact allWithInput (spine_poly.comp (fst encCNF encNames))
    (bool_or.comp ((bool_not.comp (hit.comp args)).prod (inside_poly.comp args)))

private theorem localRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => localRows p.1 p.2) encRegion encCNF := by
  have source : ComputableInPolyTime (fun p : CNF Nat × List Nat => p.1) encRegion (encList encRow) :=
    fst encCNF encNames
  exact filterWithInput (test := fun (p : CNF Nat × List Nat) r => inside p.2 r) source
    (inside_poly.comp ((fst encRegion encRow).snd'.prod (snd encRegion encRow)))

private theorem obligations_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => obligations p.1 p.2) encRegion encCNF := by
  have source : ComputableInPolyTime (fun p : CNF Nat × List Nat => p.1) encRegion (encList encRow) :=
    fst encCNF encNames
  have sized : ComputableInPolyTime (fun r : Clause Nat => r.length) encRow encUnary := by fun_prop
  have slices := mapWith slice_poly (snd encCNF encNames) source
  exact (filter (unary_le' (const 2) sized)).comp slices

theorem offer_poly :
    ComputableInPolyTime (fun p : (CNF Nat × (Nat × Bool)) × Nat => offer p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encOffer encNat) encBool := by
  let input := encPair encOffer encNat
  let ctx := fst encOffer encNat
  let name := snd encOffer encNat
  let names := (fst input encRow)
  let r := snd input encRow
  have hub := UniformAutarky.touchesAt_poly.comp (names.fst'.snd'.fst'.prod r)
  have sign := PureSweep.contains_poly.comp (r.prod (names.snd'.prod (const true)))
  have criterion : ComputableInPolyTime (fun p : (CNF Nat × (Nat × Bool)) × Nat =>
      p.1.1.any fun c => CommonPivot.touches p.1.2.1 c && CommonPivot.hasSign p.2 true c)
      input encBool := by
    have read := anyWithInput (test := fun (p : (CNF Nat × (Nat × Bool)) × Nat) c =>
          CommonPivot.touches p.1.2.1 c && c.contains (p.2,true)) ctx.fst' (bool_and' hub sign)
    apply read.of_enc_eq
    intro p
    apply congrArg encBool
    apply List.any_congr
    · rfl
    · intro c
      have h : c.contains (p.2,true) = CommonPivot.hasSign p.2 true c :=
        Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (CommonPivot.hasSign_iff ..).symm)
      rw [h]
  have decision := (decide_eq' name ctx.snd'.fst').ite ctx.snd'.snd' criterion
  exact decision.of_enc_eq (fun _ => congrArg encBool (by simp only [offer,decide_eq_true_eq]))

private theorem test_poly :
    ComputableInPolyTime (fun p : CNF Nat × Plan => test p.1 p.2) encFPlan encBool := by
  let make := (fst encCNF encPlan).prod (snd encCNF encPlan).fst'
  let rest := (snd encCNF encPlan).snd'
  have rows := localRows_poly.comp make
  have printed := listAppend' rows (obligations_poly.comp make)
  let ctx := fst encFPlan encNat
  have assignment := offer_poly.comp (((rows.prod rest).comp ctx).prod (snd encFPlan encNat))
  exact bool_and' (closed_poly.comp make) (CNF.computableInPolyTime_eval printed assignment)

private theorem rawPlans_poly : ComputableInPolyTime rawPlans encCNF (encList encPlan) := by
  have h := snd encCNF encNat
  have offerBit (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat =>
      (neighborhood p.1 p.2,p.2,b)) encFName encPlan :=
    neighborhood_poly.prod (h.prod (const b))
  have pair := cons' (offerBit false) (cons' (offerBit true) (const []))
  exact flatMapWithInput
    (f := fun f h => [(neighborhood f h,h,false),(neighborhood f h,h,true)])
    (CNF.computableInPolyTime_distinctVars encNat) pair

theorem plans_poly : ComputableInPolyTime plans encCNF (encList encPlan) := filterWithInput rawPlans_poly test_poly

private theorem pick_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => pick p.1 p.2) encFName (encOption encPlan) := by
  let input := encPair encFName encPlan
  have selected := UniformAutarky.member_poly.comp ((snd encFName encPlan).fst'.prod (fst encFName encPlan).snd')
  exact findWithInput (test := fun (p : CNF Nat × Nat) q => q.1.contains p.2)
    (plans_poly.comp (fst encCNF encNat)) selected

private theorem value_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => value p.1 p.2) encFName encBool := by
  let ctx := fst encFName encPlan
  let plan := snd encFName encPlan
  have local_ := localRows_poly.comp (ctx.fst'.prod plan.fst')
  have args := (local_.prod plan.snd').prod ctx.snd'
  have body : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Plan =>
      offer (localRows p.1.1 p.2.1) p.2.2.1 p.2.2.2 p.1.2)
      (encPair encFName encPlan) encBool := offer_poly.comp args
  have h := optionElimWithInput (body := fun (p : CNF Nat × Nat) (q : Plan) =>
    offer (localRows p.1 q.1) q.2.1 q.2.2 p.2) pick_poly (const false) body
  apply h.of_enc_eq
  intro p
  cases h : pick p.1 p.2 <;> simp [value,h]

theorem marked_poly : ComputableInPolyTime marked encCNF encNames :=
  flatMapWithInput (f := fun (_ : CNF Nat) (p : Plan) => p.1) plans_poly (snd encCNF encPlan).fst'

private theorem pays_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => pays p.1 p.2)
      (encPair encCNF encRow) encBool := by
  let input := encPair encCNF encRow
  let f := (fst input encLit).fst'
  let l := snd input encLit
  have member := UniformAutarky.member_poly.comp ((marked_poly.comp f).prod l.fst')
  have correct := beq (value_poly.comp (f.prod l.fst')) l.snd'
  exact anyWithInput (snd encCNF encRow) (bool_and' member correct)

theorem safe_poly : ComputableInPolyTime safe encCNF encBool := by
  let f := fst encCNF encRow
  let r := snd encCNF encRow
  have hit : ComputableInPolyTime (fun p : List Nat × Clause Nat => UniformAutarky.touches p.1 p.2)
      (encPair encNames encRow) encBool := anyWithInput (snd encNames encRow) membership_poly
  have touches := hit.comp ((marked_poly.comp f).prod r)
  have source : ComputableInPolyTime (fun f : CNF Nat => f) encCNF (encList encRow) := id'
  exact allWithInput (test := fun f r => !UniformAutarky.touches (marked f) r || pays f r)
    source (bool_or.comp ((bool_not.comp touches).prod pays_poly))

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have erase := UniformAutarky.erase_poly.comp (id'.prod marked_poly)
  have h := safe_poly.ite erase id'
  exact h.of_enc_eq fun f => congrArg encCNF (by rfl)

theorem tryGuard_poly : ComputableInPolyTime tryGuard encCNF (encOption encBool) := by
  have width : ComputableInPolyTime BinaryLookahead.widthTest encCNF encBool := by
    unfold BinaryLookahead.widthTest
    fun_prop
  exact width.ite (AutarkyProfile.tryUnique_poly.comp step_poly) (const (some false))

end CanonicalResidual.GuardDiscovery

#print axioms CanonicalResidual.GuardDiscovery.step_poly
#print axioms CanonicalResidual.GuardDiscovery.tryGuard_poly
