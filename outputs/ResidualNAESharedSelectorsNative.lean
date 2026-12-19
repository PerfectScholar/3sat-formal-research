import ResidualNAESharedSelectors
import ResidualNAEGlobalCutNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-! Native recognition, shared selector indexing, and signed pair compilation. -/
namespace CanonicalResidual.NAE.SharedSelectors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encPair L L
private abbrev KS := encList K

private theorem lift_poly : ComputableInPolyTime lift L L :=
  (binary_mul' (const 2) (fst encNat encBool)).prod (snd encNat encBool)

private theorem code_poly : ComputableInPolyTime code L encNat :=
  binary_add' (binary_mul' (const 2) (fst encNat encBool))
    ((snd encNat encBool).ite (const 1) (const 0))

private theorem key_poly : ComputableInPolyTime (fun p : Key => key p.1 p.2) K K := by
  let l := fst L L
  let r := snd L L
  let a := code_poly.comp l
  let b := code_poly.comp r
  have cmp := bool_not.comp (binary_lt' b a)
  exact (cmp.ite id' (r.prod l)).of_enc_eq (fun p => by
    by_cases h : code p.1 ≤ code p.2 <;> simp [key,h,Nat.not_lt.mpr,Nat.lt_of_not_ge])

private theorem sourceAt_poly (j : Nat) :
    ComputableInPolyTime (fun r : Clause Nat => r.getD j placeholder) R L := by
  simpa only [placeholder,List.getD_eq_getElem?_getD] using
    EUThreeSAT.computableInPolyTime_literalAt j

set_option maxHeartbeats 600000 in
private theorem keyOf_poly : ComputableInPolyTime keyOf R K := by
  exact (key_poly.comp ((sourceAt_poly 0).prod (sourceAt_poly 1))).of_enc_eq (fun _ => rfl)

private theorem paired_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => paired p.1 p.2)
      (encPair C R) encBool :=
  NAE.GlobalCut.computableInPolyTime_covers.comp
    ((fst C R).prod (NAE.GlobalCut.computableInPolyTime_opposite.comp (snd C R)))

private theorem exactlyThree_poly :
    ComputableInPolyTime (fun r : Clause Nat => decide (r.length = 3)) R encBool :=
  decide_eq' (length_list L) (const 3)

private theorem needsGate_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => needsGate p.1 p.2)
      (encPair C R) encBool :=
  bool_and' (exactlyThree_poly.comp (snd C R)) (bool_not.comp paired_poly)

theorem keys_poly : ComputableInPolyTime keys C KS :=
  (AutarkyProfile.dedup_poly K).comp ((map keyOf_poly).comp (filterWithInput id' needsGate_poly))

private theorem gateName_poly :
    ComputableInPolyTime (fun p : List Key × Key => gateName p.1 p.2)
      (encPair KS K) encNat :=
  binary_add' (binary_mul' (const 2) (unary_to_binary.comp (idxOf K))) (const 3)

private theorem gateRow_poly :
    ComputableInPolyTime (fun p : List Key × Key => gateRow p.1 p.2)
      (encPair KS K) R := by
  let p := snd KS K
  exact cons' (lift_poly.comp p.fst') (cons' (lift_poly.comp p.snd')
    (cons' (gateName_poly.prod (const (encOut := encBool) true)) (const [])))

private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun r => slot r j) R L := by
  exact (listGetDWithInput (map lift_poly) (const j) anchor).of_enc_eq (fun r => by
    simp [slot,List.getD_eq_getElem?_getD])

private theorem payload_poly :
    ComputableInPolyTime (fun p : (CNF Nat × List Key) × Clause Nat => payload p.1.1 p.1.2 p.2)
      (encPair (encPair C KS) R) R := by
  let plan := fst (encPair C KS) R
  let row := snd (encPair C KS) R
  let pos := slot_poly 0 |>.comp row
  let mid := slot_poly 1 |>.comp row
  let last := slot_poly 2 |>.comp row
  let d := exactlyThree_poly.comp row
  let cover := paired_poly.comp (plan.fst'.prod row)
  let aux := gateName_poly.comp (plan.snd'.prod (keyOf_poly.comp row))
  have pairCase := cons' pos (cons' mid (cons' last (const [])))
  have splitCase := cons' (aux.prod (const (encOut := encBool) false))
    (cons' last (cons' (const (encOut := L) anchor) (const [])))
  have shortCase := cons' pos (cons' mid (cons' (const (encOut := L) anchor) (const [])))
  exact (d.ite (cover.ite pairCase splitCase) shortCase).of_enc_eq (fun p => by
    by_cases h : p.2.length = 3 <;> by_cases c : paired p.1.1 p.2 = true <;> simp [payload,h,c])

private theorem gateOutput_poly :
    ComputableInPolyTime (fun ks : List Key => ks.map (gateRow ks)) KS C :=
  mapWithInput (f := gateRow) id' gateRow_poly

private theorem payloadOutput_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Key => p.1.map (payload p.1 p.2))
      (encPair C KS) C :=
  mapWithInput (f := fun (p : CNF Nat × List Key) => payload p.1 p.2)
    (fst C KS) payload_poly

set_option maxHeartbeats 650000 in
private theorem raw_poly : ComputableInPolyTime raw C C := by
  have gates := gateOutput_poly.comp (snd C KS)
  have render := listAppend' gates payloadOutput_poly
  exact (render.comp (id'.prod keys_poly)).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile C C := by
  have width : ComputableInPolyTime widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact (width.ite raw_poly (const [[anchor,anchor,anchor]])).of_enc_eq (fun _ => rfl)

abbrev encCut := encPair (encList (encPair L L)) encNat

theorem cutInstance_poly : ComputableInPolyTime cutInstance C encCut :=
  (NAE.GlobalCut.computableInPolyTime_litPairs.prod
    (binary_mul' (const 4) (length_list_binary R))).comp compile_poly

theorem P_eq_NP_of_signed_cut_solver (ask : CutInstance → Bool)
    (native : ComputableInPolyTime ask encCut encBool)
    (correct : ∀ p, ask p = true ↔ p ∈ CutSAT)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ cutInstance)
    (native.comp cutInstance_poly) (fun f => (correct _).trans (cut_exact f)) enc

end CanonicalResidual.NAE.SharedSelectors
