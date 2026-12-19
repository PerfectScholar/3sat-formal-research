import ResidualGuardedParityDelayedSyndromeClusters
import ResidualGuardedParityDelayedSyndromeTargetNative

/-! For each fixed cluster width the stage has a polynomial binary machine certificate. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encNames)
open SignatureImage (encBody encBlock)

private abbrev factorEncoding := SignatureImage.encFactor
private abbrev encPacks := encList encBody

set_option maxHeartbeats 1300000

theorem packs_poly (k : Nat) : ComputableInPolyTime (packs k) encBody encPacks := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let env := encPair encBody factorEncoding
    have each : ComputableInPolyTime (fun p : Body × Factor => (packs k p.1).map (p.2 :: ·)) env encPacks :=
      mapWithInput (ih.comp (fst encBody factorEncoding))
        (cons' (fst env encBody).snd' (snd env encBody))
    exact flatMapWithInput (id' (encIn := encBody)) each

private def compatibleWithin : Nat → Equations → Body → Bool
  | 0, B, _ => XORSAT.solve B
  | _+1, B, [] => XORSAT.solve B
  | k+1, B, f::fs => f.2.any fun F => compatibleWithin k (B++F) fs

private theorem compatibleWithin_eq (k : Nat) (B : Equations) (cs : Body)
    (fits : cs.length ≤ k) : compatibleWithin k B cs = compatible B cs := by
  induction k generalizing B cs with
  | zero =>
    have empty : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst cs
    rfl
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons f fs =>
      have fitsTail : fs.length ≤ k := by simpa using fits
      have tests : (fun F => compatibleWithin k (B++F) fs) = fun F => compatible (B++F) fs := by
        funext F
        exact ih _ _ fitsTail
      unfold compatibleWithin compatible
      rw [tests]

private theorem compatibleWithin_poly (k : Nat) :
    ComputableInPolyTime (fun p : Equations × Body => compatibleWithin k p.1 p.2) encBlock encBool := by
  induction k with
  | zero => exact XORSAT.computableInPolyTime_solve.comp (fst encSystem encBody)
  | succ k ih =>
    let env := encPair encBlock factorEncoding
    let opts := encList encSystem
    let guard := (fst encBlock factorEncoding).fst'
    let factors := (fst encBlock factorEncoding).snd'
    let rest := (listTail factorEncoding).comp factors
    have extend := listAppend' (guard.comp (fst env encSystem)) (snd env encSystem)
    have connected := ih.comp (extend.prod (rest.comp (fst env encSystem)))
    have test : ComputableInPolyTime
        (fun p : (Equations × Body) × Factor => p.2.2.any (fun F => compatibleWithin k (p.1.1++F) p.1.2.tail)) env encBool :=
      anyWithInput ((snd encNames opts).comp (snd encBlock factorEncoding)) connected
    have select := optionElimWithInput
      (body := fun (p : Equations × Body) f => f.2.any (fun F => compatibleWithin k (p.1++F) p.2.tail))
      ((ComputableInPolyTime.head? factorEncoding).comp (snd encSystem encBody))
      (XORSAT.computableInPolyTime_solve.comp (fst encSystem encBody)) test
    exact select.of_enc_eq (fun p => by obtain ⟨B,cs⟩ := p; cases cs <;> rfl)

theorem supported_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Equations × Body) × Equations => supported k p.1.1 p.1.2 p.2)
      (encPair encBlock encSystem) encBool := by
  let env := encPair encBlock encSystem
  let scan := (packs_poly k).comp (fst encBlock encSystem).snd'
  let add := listAppend' (fst encBlock encSystem).fst' (snd encBlock encSystem)
  have run : ComputableInPolyTime
      (fun p : ((Equations × Body) × Equations) × Body => compatibleWithin k (p.1.1.1++p.1.2) p.2)
      (encPair env encBody) encBool :=
    (compatibleWithin_poly k).comp ((add.comp (fst env encBody)).prod (snd env encBody))
  have compiled := allWithInput (encIn := env) (encA := encBody)
    (test := fun p cs => compatibleWithin k (p.1.1++p.2) cs) scan run
  apply compiled.of_enc_eq
  intro p
  apply congrArg encBool
  change supported k p.1.1 p.1.2 p.2 = (packs k p.1.2).all (compatibleWithin k (p.1.1++p.2))
  rw [supported,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' (fun cs => imp_congr_right (fun seen => by
    rw [compatibleWithin_eq _ _ _ (mem_packs seen).1.le]))

private theorem filterOptions_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Equations × Body) × Factor => filterOptions k p.1.1 p.1.2 p.2)
      (encPair encBlock factorEncoding) factorEncoding := by
  let env := encPair encBlock factorEncoding
  let factor := snd encBlock factorEncoding
  let opts := (snd encNames (encList encSystem)).comp factor
  have test : ComputableInPolyTime
      (fun p : ((Equations × Body) × Factor) × Equations => supported k p.1.1.1 p.1.1.2 p.2)
      (encPair env encSystem) encBool :=
    (supported_poly k).comp ((fst env encSystem).fst'.prod (snd env encSystem))
  exact factor.fst'.prod (filterWithInput opts test)

attribute [local irreducible] filterOptions

theorem prune_poly (k : Nat) : ComputableInPolyTime (fun p : Equations × Body => prune k p.1 p.2) encBlock encBody := by
  let body := snd encSystem encBody
  let enlarged := Target.context_poly.prod body
  have stage := mapWithInput (f := fun (p : Equations × Body) f => filterOptions k p.1 p.2 f)
    body (filterOptions_poly k)
  exact stage.comp enlarged

attribute [local semireducible] filterOptions

private theorem filtered_length (p : Equations → Bool) (fs : Body) :
    (encBody (fs.map (fun f => (f.1,f.2.filter p)))).length ≤ (encBody fs).length := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    have bound := length_encList_sublist encSystem (List.filter_sublist (p := p) (l := f.2))
    have head : (factorEncoding (f.1,f.2.filter p)).length ≤ (factorEncoding f).length := by
      simp only [factorEncoding,length_encPair]
      exact Nat.add_le_add_left bound _
    change (encList factorEncoding ((f::fs).map (fun f => (f.1,f.2.filter p)))).length ≤
      (encList factorEncoding (f::fs)).length
    simp only [List.map_cons,encList_cons,List.length_append,length_frame]
    change 2*(factorEncoding (f.1,f.2.filter p)).length+1+
      (encBody (fs.map (fun f => (f.1,f.2.filter p)))).length ≤
      2*(factorEncoding f).length+1+(encBody fs).length
    omega

private theorem iterate_length (k : Nat) (G : Equations) (fs : Body) (i : Nat) :
    (encBody ((prune k G)^[i] fs)).length ≤ (encBody fs).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (filtered_length _ _).trans ih

attribute [local irreducible] prune

theorem close_poly (k : Nat) : ComputableInPolyTime (fun p : Equations × Body => close k p.1 p.2) encBlock encBody := by
  let initial := snd encSystem encBody
  exact iterateWith (step := prune k) (fst encSystem encBody) (Target.choices_poly.comp initial) initial (prune_poly k)
    initial.polyBounded_length (fun p i _ => iterate_length k p.1 p.2 i)

theorem probe_poly (k : Nat) :
    ComputableInPolyTime (fun p : Equations × Body => probe k p.1 p.2) encBlock (encOption encBool) :=
  Target.probe_poly.comp ((fst encSystem encBody).prod (close_poly k))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters.probe_poly
