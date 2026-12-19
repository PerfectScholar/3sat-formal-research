import ResidualLinearPacketSyndrome
import ResidualLinearPacketCycleBatchNative
import ResidualUniqueAutarky

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)

set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev W := encWord
private abbrev Ws := encStates
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev M := encPair S S
private abbrev MS := encList M
private abbrev O := encOption Ws

private theorem xorWord_poly : ComputableInPolyTime
    (fun p : Word × Word => xorWord p.1 p.2) (encPair W W) W := by
  have eq (a b : Word) : xorWord a b = (a.zip b).map (fun p => p.1 ^^ p.2) := by
    induction a generalizing b with
    | nil => rfl
    | cons bit a ih =>
      cases b with
      | nil => rfl
      | cons other b =>
        change (bit + other) :: xorWord a b =
          (bit ^^ other) :: (a.zip b).map (fun p => p.1 ^^ p.2)
        rw [Bool.add_eq_xor,ih]
  exact ((map bool_xor).comp (ComputableInPolyTime.zip B B)).of_enc_eq
    (fun p => congrArg W (eq p.1 p.2))

private theorem coefficient_poly : ComputableInPolyTime
    (fun q : List Nat × Nat => XORSAT.coefficient q.1 q.2) (encPair K N) B := by
  let P := encPair K N
  have compare : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => decide (p.2 = p.1.2))
      (encPair P N) B := beq (snd P N) (fst P N).snd'
  exact CanonicalResidual.ColourApexFold.SignedPairs.sum_bool_poly.comp
    (mapWithInput (f := fun (p : List Nat × Nat) n => decide (n = p.2)) (fst K N) compare)

private theorem signature_poly (value : List Nat → Nat → Bool)
    (point : ComputableInPolyTime (fun p : List Nat × Nat => value p.1 p.2) (encPair K N) B) :
    ComputableInPolyTime (fun p : Equations × List Nat => signature p.1 (value p.2))
      (encPair G K) W := by
  let Q := encPair G K
  let A := encPair Q encEqn
  let scope := encAffineEquation_vars_polyTime N (snd Q encEqn)
  let query := ((fst A N).fst'.snd').prod (snd A N)
  have bits := mapWithInput (f := fun (p : (Equations × List Nat) × Eqn) n => value p.1.2 n)
    scope (point.comp query)
  exact mapWithInput (f := fun (p : Equations × List Nat) r => (r.vars.map (value p.2)).sum)
    (fst G K) (CanonicalResidual.ColourApexFold.SignedPairs.sum_bool_poly.comp bits)

theorem charge_poly : ComputableInPolyTime
    (fun p : Equations × List Nat => charge p.1 p.2) (encPair G K) W :=
  signature_poly XORSAT.coefficient coefficient_poly

theorem target_poly : ComputableInPolyTime
    (fun p : Equations × Menus => target p.1 p.2) (encPair G MS) W := by
  let rows := fst G MS
  let catalog := Batch.catalogue_poly.comp (snd G MS)
  let keys := trueKeys_poly.comp catalog
  let profileSig := (signature_poly (fun ks n => ks.contains n) (contains (fst K N) (snd K N))).comp
    (rows.prod keys)
  let rhs := (map (encAffineEquation_rhs_polyTime N id')).comp rows
  exact xorWord_poly.comp (profileSig.prod rhs)

private theorem signedKey_poly : ComputableInPolyTime signedKey S N := by
  let e := fst E B
  exact binary_add' (binary_mul' (const 2) (binary_pair' e.fst' e.snd')) (const 1)

theorem choices_poly : ComputableInPolyTime choices M (encList K) := by
  let l := signedKey_poly.comp (fst S S)
  let r := signedKey_poly.comp (snd S S)
  exact cons' (const []) (cons' (cons' l (const [])) (cons' (cons' r (const [])) (const [])))

theorem advance_poly : ComputableInPolyTime
    (fun p : (Equations × Menu) × List Word => advance p.1.1 p.1.2 p.2)
      (encPair (encPair G M) Ws) Ws := by
  let Q := encPair (encPair G M) Ws
  let A := encPair Q K
  let offset := charge_poly.comp ((fst Q K).fst'.fst'.prod (snd Q K))
  let translated := mapWithInput (f := fun (p : ((Equations × Menu) × List Word) × List Nat) w =>
      xorWord (charge p.1.1.1 p.2) w) (fst Q K).snd'
    (xorWord_poly.comp ((offset.comp (fst A W)).prod (snd A W)))
  have candidates := flatMapWithInput
    (f := fun (p : (Equations × Menu) × List Word) ks => p.2.map (xorWord (charge p.1.1 ks)))
    (choices_poly.comp (fst (encPair G M) Ws).snd') translated
  exact (CanonicalResidual.AutarkyProfile.dedup_poly W).comp candidates

private theorem clip_poly : ComputableInPolyTime
    (fun p : Nat × List Word => clip p.1 p.2) (encPair U Ws) O := by
  let states := snd U Ws
  let fits := unary_le' ((encoding_length Ws).comp states) (fst U Ws)
  exact ite_decide fits ((optionSome Ws).comp states) (const none)

private theorem clip_size (cap : Nat) (ws : List Word) : (O (clip cap ws)).length ≤ cap + 1 := by
  by_cases h : (Ws ws).length ≤ cap
  · simp only [clip,h,ite_true,O,encOption_some,List.length_cons]
    omega
  · simp [clip,h,O,encOption_none]

private abbrev Par := encPair G U
private abbrev State := encPair (encPair Par O) M

private theorem liftAdvance_poly : ComputableInPolyTime
    (fun q : ((Equations × Nat) × Option (List Word)) × Menu =>
      liftAdvance q.1.1.1 q.1.1.2 q.2 q.1.2) State O := by
  let outer := fst State Ws
  let context := outer.fst'.fst'
  let next := advance_poly.comp ((context.fst'.prod outer.snd').prod (snd State Ws))
  have body := clip_poly.comp (context.snd'.prod next)
  have prog := optionElimWithInput
    (body := fun (q : ((Equations × Nat) × Option (List Word)) × Menu) ws =>
      clip q.1.1.2 (advance q.1.1.1 q.2 ws))
    (fst (encPair Par O) M).snd' (const none) body
  exact prog.of_enc_eq (fun q => by cases q.1.2 <;> rfl)

private theorem liftAdvance_size (rows : Equations) (cap : Nat) (m : Menu) (ws : Option (List Word)) :
    (O (liftAdvance rows cap m ws)).length ≤ cap + 1 := by
  cases ws with
  | none => simp [liftAdvance,O,encOption_none]
  | some ws => exact clip_size cap (advance rows m ws)

theorem limited_poly : ComputableInPolyTime
    (fun q : (Equations × Nat) × Menus => limited q.1.1 q.1.2 q.2) (encPair Par MS) O := by
  let Q := encPair Par MS
  let input := fst Par MS
  let seedWord := charge_poly.comp (input.fst'.prod (const []))
  let seed := clip_poly.comp (input.snd'.prod (cons' seedWord (const [])))
  let ctx := fst (encPair Q O) M
  let next := liftAdvance_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair Q O) M))
  refine foldlWithInput_of_bounded_growth (encA := M) (encL := MS) (encB := O)
    (list := fun q : (Equations × Nat) × Menus => q.2.reverse)
    (step := fun q ws m => liftAdvance q.1.1 q.1.2 m ws)
    (growth := fun q => q.1.2 + 1) seed
    ⟨(listReverse M).comp (snd Par MS),next,inferInstance,inferInstance⟩ ⟨?_,?_⟩
  · have cap : PolyBounded (fun q : (Equations × Nat) × Menus => (Q q).length) (fun q => q.1.2) := by
      simpa only [U,encUnary_apply,List.length_replicate] using input.snd'.polyBounded_length
    exact cap.add (.const 1)
  · exact fun q ws m _ => (liftAdvance_size q.1.1 q.1.2 m ws).trans (Nat.le_add_left _ _)

theorem attempt_poly : ComputableInPolyTime (fun p : Nat × Menus => attempt p.1 p.2)
    (encPair U MS) (encOption B) := by
  let Q := encPair U MS
  let menus := snd U MS
  let rows := Fundamental.build_poly.comp (Batch.allEdges_poly.comp menus)
  let goal := target_poly.comp (rows.prod menus)
  let table := limited_poly.comp ((rows.prod (fst U MS)).prod menus)
  have result : ComputableInPolyTime
      (fun (q : (Nat × Menus) × List Word) =>
        some (q.2.contains (target (Batch.fullBoard q.1.2) q.1.2)))
      (encPair Q Ws) (encOption B) :=
    (optionSome B).comp (contains (snd Q Ws) (goal.comp (fst Q Ws)))
  have prog := optionElimWithInput
    (body := fun (p : Nat × Menus) ws => some (ws.contains (target (Batch.fullBoard p.2) p.2)))
    table (const none) result
  exact prog.of_enc_eq (fun p => by
    change (encOption B) ((limited (Batch.fullBoard p.2) p.1 p.2).map
      (fun ws => ws.contains (target (Batch.fullBoard p.2) p.2))) =
      (encOption B) ((limited (Batch.fullBoard p.2) p.1 p.2).elim none
        (fun ws => some (ws.contains (target (Batch.fullBoard p.2) p.2))))
    cases limited (Batch.fullBoard p.2) p.1 p.2 <;> rfl)

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime
    (fun p : Nat × CNF Nat => attemptCNF p.1 p.2) (encPair U C) (encOption B) := by
  change ComputableInPolyTime
    (fun p : Nat × CNF Nat => attempt p.1 (menusFor p.2)) (encPair U C) (encOption B)
  have compiled : ComputableInPolyTime (fun p : Nat × CNF Nat => menusFor p.2)
      (encPair U C) MS := by
    exact ComputableInPolyTime.comp (f := menusFor) (g := Prod.snd) menusFor_poly (snd U C)
  have task : ComputableInPolyTime (fun p : Nat × CNF Nat => (p.1,menusFor p.2))
      (encPair U C) (encPair U MS) := (fst U C).prod compiled
  exact attempt_poly.comp task

def defaultCap (f : CNF Nat) : Nat := ((C f).length + 1) * ((C f).length + 1)

def attemptDefault (f : CNF Nat) : Option Bool := attemptCNF (defaultCap f) f

theorem attemptDefault_sound {f : CNF Nat} {v : Bool} (out : attemptDefault f = some v) :
    v = true ↔ f ∈ ThreeSAT :=
  attemptCNF_sound (cap := defaultCap f) (f := f) out

attribute [local irreducible] attemptCNF in
theorem attemptDefault_poly : ComputableInPolyTime attemptDefault C (encOption B) := by
  change ComputableInPolyTime (fun f => attemptCNF (defaultCap f) f) C (encOption B)
  let width := unary_add' (encoding_length C) (const 1)
  have data : ComputableInPolyTime (fun f => (defaultCap f,f)) C (encPair U C) :=
    (unary_mul' width width).prod id'
  exact attemptCNF_poly.comp data

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

