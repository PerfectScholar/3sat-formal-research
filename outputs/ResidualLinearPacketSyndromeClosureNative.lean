import ResidualLinearPacketSyndromeClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 850000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev M := encPair S S
private abbrev MS := encList M
private abbrev G := XORSAT.encoding
private abbrev K := encList N
private abbrev W := encBits
private abbrev V := encOptions
private abbrev T := Algebra.encMixed
private abbrev I := Algebra.encInstance
private abbrev O := encOption B

theorem block_poly : ComputableInPolyTime (fun p : Equations × Menu => block p.1 p.2)
    (encPair G M) V := by
  let Q := encPair G M
  let vals := choices_poly.comp (snd G M)
  let getCharge := charge_poly.comp ((fst Q K).fst'.prod (snd Q K))
  exact mapWithInput (f := fun (p : Equations × Menu) ks => charge p.1 ks)
    vals (listToBits.comp getCharge)

private theorem pack_poly : ComputableInPolyTime (fun p : Equations × Menu => pack p.1 p.2)
    (encPair G M) DensePair.encBlockPair := by
  let zero := listToBits.comp (charge_poly.comp ((fst G M).prod (const [])))
  exact block_poly.prod (cons' zero (const []))

attribute [local irreducible] pack in
theorem staged_poly : ComputableInPolyTime staged MS T := by
  have rows : ComputableInPolyTime Batch.fullBoard MS G :=
    Fundamental.build_poly.comp Batch.allEdges_poly
  let targetWords := listToBits.comp (target_poly.comp (rows.prod id'))
  let packs := mapWithInput (f := fun (ms : Menus) m => pack (Batch.fullBoard ms) m)
    (id' (encIn := MS)) (pack_poly.comp ((rows.comp (fst MS M)).prod (snd MS M)))
  exact targetWords.prod (packs.prod (const []))

attribute [local irreducible] staged in
theorem closed_poly : ComputableInPolyTime closed MS I :=
  PairClosure.asInstance_poly.comp (PairClosure.close_poly.comp staged_poly)

attribute [local irreducible] closed in
theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  RePair.automatic_poly.comp closed_poly

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF encCNF O := by
  unfold attemptCNF
  exact attempt_poly.comp menusFor_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, attemptCNF f = some b)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (attemptCNF f).getD false)
    (optionGetDWithInput attemptCNF_poly (const false)) _ encoding
  intro f
  obtain ⟨v,hv⟩ := total f
  simpa only [hv,Option.getD_some] using attemptCNF_sound hv

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure

