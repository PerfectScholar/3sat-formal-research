import ResidualAutarkyProfile
import ResidualUniformAutarkyNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-! Native multitape bounds for the full polarity search, including rejected candidates. -/
namespace CanonicalResidual.AutarkyProfile

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encChoice := encOption encNat
private abbrev Context := CNF Nat × Option Nat
private abbrev encCtx := encPair encCNF encChoice
private abbrev encState := encPair encCtx encNames

private theorem occurrences_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => occurrences p.1 p.2)
      (encPair encCNF encLit) encUnary := by
  let input := encPair encCNF encLit
  have read := (snd input encRow).prod (fst input encRow).snd'
  have source : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => p.1)
      input (encList encRow) := fst encCNF encLit
  have rows := filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => r.contains p.2)
    source (PureSweep.contains_poly.comp read)
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length) (encList encRow) encUnary := by fun_prop
  exact count.comp rows

private theorem prefers_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => prefers p.1 p.2)
      (encPair encCNF encNat) encBool := by
  have count (b : Bool) : ComputableInPolyTime
      (fun p : CNF Nat × Nat => occurrences p.1 (p.2,b)) (encPair encCNF encNat) encUnary :=
    occurrences_poly.comp ((fst encCNF encNat).prod ((snd encCNF encNat).prod (const b)))
  exact unary_lt' (count false) (count true)

private theorem profile_poly :
    ComputableInPolyTime (fun p : Context × Nat => profile p.1.1 p.1.2 p.2)
      (encPair encCtx encNat) encBool := by
  let ctx := fst encCtx encNat
  let name := snd encCtx encNat
  have base := prefers_poly.comp (ctx.fst'.prod name)
  have chosen := beq ctx.snd' ((optionSome encNat).comp name)
  exact ite chosen (bool_not.comp base) base

private theorem pays_poly :
    ComputableInPolyTime (fun p : (Context × List Nat) × Clause Nat => pays p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encState encRow) encBool := by
  let input := encPair encState encRow
  let state := (fst input encLit).fst'
  let lit := snd input encLit
  have selected := UniformAutarky.member_poly.comp (state.snd'.prod lit.fst')
  have value := profile_poly.comp (state.fst'.prod lit.fst')
  exact anyWithInput (snd encState encRow) (bool_and' selected (beq value lit.snd'))

private theorem eligible_poly :
    ComputableInPolyTime (fun p : (Context × List Nat) × Nat => eligible p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encState encNat) encBool := by
  let input := encPair encState encNat
  let captured := fst input encRow
  let row := snd input encRow
  have hit := UniformAutarky.touchesAt_poly.comp (captured.snd'.prod row)
  have good := pays_poly.comp (captured.fst'.prod row)
  exact allWithInput (fst encState encNat).fst'.fst'
    (bool_or.comp ((bool_not.comp hit).prod good))

private theorem prune_poly :
    ComputableInPolyTime (fun p : Context × List Nat => prune p.1.1 p.1.2 p.2) encState encNames :=
  filterWithInput (snd encCtx encNames) eligible_poly

theorem greatest_poly :
    ComputableInPolyTime (fun p : Context => greatest p.1 p.2) encCtx encNames := by
  have names := (CNF.computableInPolyTime_vars encNat).comp (fst encCNF encChoice)
  have count : ComputableInPolyTime (fun p : Context => p.1.vars.length) encCtx encUnary := by
    fun_prop
  have h := (iterateWith_spec id' count names prune_poly
    (fun (p : Context) _ s => (encNames s).length ≤ (encNames p.1.vars).length)
    (fun _ => le_rfl)
    (fun p _ s _ h => (length_encList_sublist encNat
      (show (prune p.1 p.2 s).Sublist s from List.filter_sublist)).trans h)
    names.polyBounded_length (fun _ _ _ _ h => h)).1
  exact h.of_enc_eq fun _ => rfl

private theorem profiles_poly : ComputableInPolyTime profiles encCNF (encList encChoice) := by
  have choices := (map (optionSome encNat)).comp (CNF.computableInPolyTime_vars encNat)
  exact cons' (const (none : Option Nat)) choices

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have found := flatMapWithInput (f := greatest) profiles_poly greatest_poly
  exact UniformAutarky.erase_poly.comp (id'.prod found)

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length+1) encCNF encUnary := by fun_prop
  have rounds : ComputableInPolyTime round encCNF encCNF := UniformAutarky.prepare_poly.comp step_poly
  exact (iterate_spec count id' rounds
    (fun f _ s => (encCNF s).length ≤ (encCNF f).length)
    (fun _ => le_rfl)
    (fun _ _ s _ h => (length_encList_sublist encRow (round_sublist s)).trans h)
    (size := fun f => (encCNF f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

private def shortcuts (f : CNF Nat) : Option Bool :=
  (CommonPivot.tryCommon f).elim
    ((BinaryLookahead.tryLook f).elim (BinaryPairScan.tryGroups f) some) some

def tryProfiles (f : CNF Nat) : Option Bool :=
  if BinaryLookahead.widthTest f then shortcuts (prepare f) else some false

theorem tryProfiles_poly : ComputableInPolyTime tryProfiles encCNF (encOption encBool) := by
  have answer := (optionSome encBool).comp (snd encCNF encBool)
  have phase := optionElimWithInput (body := fun _ b => some b)
    BinaryLookahead.tryLook_poly BinaryPairScan.tryGroups_poly answer
  have short : ComputableInPolyTime shortcuts encCNF (encOption encBool) :=
    optionElimWithInput (body := fun _ b => some b) CommonPivot.tryCommon_poly phase answer
  have width : ComputableInPolyTime BinaryLookahead.widthTest encCNF encBool := by
    unfold BinaryLookahead.widthTest
    fun_prop
  exact width.ite (short.comp prepare_poly) (const (some false))

theorem tryProfiles_sound {f : CNF Nat} {b : Bool} (hit : tryProfiles f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  cases valid : BinaryLookahead.widthTest f
  · have no : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← width,valid]; decide
    have result : false = b := by simpa [tryProfiles,valid] using hit
    simp [← result,ThreeSAT,no]
  · let g := prepare f
    have wg : ∀ r ∈ g, r.length ≤ 3 := fun r hr => width.mp valid r ((prepare_sublist f).subset hr)
    have same : g ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
      (and_iff_right wg).trans ((prepare_sat f).trans (and_iff_right (width.mp valid)).symm)
    have found : shortcuts g = some b := by simpa only [tryProfiles,valid,ite_true] using hit
    cases first : CommonPivot.tryCommon g with
    | some result =>
      have equal : result = b := by simpa [shortcuts,first] using found
      exact equal ▸ (CommonPivot.tryCommon_sound first).trans same
    | none =>
      cases second : BinaryLookahead.tryLook g with
      | some result =>
        have equal : result = b := by simpa [shortcuts,first,second] using found
        exact equal ▸ (BinaryLookahead.tryLook_sound second).trans same
      | none =>
        have last : BinaryPairScan.tryGroups g = some b := by simpa [shortcuts,first,second] using found
        exact (BinaryPairScan.tryGroups_sound g b last).trans ((and_iff_right wg).symm.trans same)

theorem tryProfiles_declines {f : CNF Nat} (width : BinaryLookahead.widthTest f = true)
    (fixed : prepare f = f) (common : CommonPivot.tryCommon f = none)
    (look : BinaryLookahead.tryLook f = none) (groups : BinaryPairScan.tryGroups f = none) :
    tryProfiles f = none := by simp [tryProfiles,width,fixed,shortcuts,common,look,groups]

end CanonicalResidual.AutarkyProfile

#print axioms CanonicalResidual.AutarkyProfile.greatest_poly
#print axioms CanonicalResidual.AutarkyProfile.prepare_poly
#print axioms CanonicalResidual.AutarkyProfile.tryProfiles_poly
#print axioms CanonicalResidual.AutarkyProfile.tryProfiles_sound
