import ResidualGuardedParityDelayedSyndromeTarget
import ResidualGuardedParityDelayedSyndromeImageNative
import ResidualAffineWidthTwoNative

/-! Polynomial machine certificates for target pruning on binary-encoded blocks. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames)
open SignatureImage (encBody encBlock)

private abbrev factorEncoding := SignatureImage.encFactor

private abbrev encOptions := encList encSystem
private abbrev encFilter := encPair encSystem factorEncoding

set_option maxHeartbeats 1000000

private theorem allEntail_poly : ComputableInPolyTime
    (fun p : Factor × Eqn => p.1.2.all (fun F => AffineWidthTwo.implies (F,p.2)))
    (encPair factorEncoding encEqn) encBool := by
  let arg := encPair factorEncoding encEqn
  let outer := fst arg encSystem
  exact allWithInput (test := fun (p : Factor × Eqn) F => AffineWidthTwo.implies (F,p.2))
    (fst factorEncoding encEqn).snd' (AffineWidthTwo.implies_poly.comp ((snd arg encSystem).prod outer.snd'))

private theorem common_poly : ComputableInPolyTime common factorEncoding encSystem := by
  have pool := flatMapWithInput (f := fun (_ : Factor) F => F) (snd encNames encOptions) (snd factorEncoding encSystem)
  have flat : ComputableInPolyTime (fun f : Factor => f.2.flatten) factorEncoding encSystem :=
    pool.of_enc_eq (fun _ => congrArg encSystem List.flatten_eq_flatMap)
  unfold common
  exact filterWithInput (test := fun (f : Factor) e => f.2.all (fun F => AffineWidthTwo.implies (F,e)))
    flat allEntail_poly

theorem context_poly : ComputableInPolyTime (fun p : Equations × Body => context p.1 p.2) encBlock encSystem := by
  have extra := flatMapWithInput (f := fun (_ : Equations × Body) f => common f)
    (snd encSystem encBody) (common_poly.comp (snd encBlock factorEncoding))
  exact listAppend' (fst encSystem encBody) extra

private theorem filterOptions_poly : ComputableInPolyTime
    (fun p : Equations × Factor => filterOptions p.1 p.2) encFilter factorEncoding := by
  let src := snd encSystem factorEncoding
  have join := listAppend' (fst encFilter encSystem).fst' (snd encFilter encSystem)
  have kept := filterWithInput (test := fun (p : Equations × Factor) F => XORSAT.solve (p.1++F))
    src.snd' (XORSAT.computableInPolyTime_solve.comp join)
  exact src.fst'.prod kept

attribute [local irreducible] filterOptions context

theorem prune_poly : ComputableInPolyTime (fun p : Equations × Body => prune p.1 p.2) encBlock encBody := by
  let src := snd encSystem encBody
  have mapStage := mapWithInput (f := fun (p : Equations × Body) f => filterOptions p.1 f) src
    (filterOptions_poly.comp ((fst encBlock factorEncoding).fst'.prod (snd encBlock factorEncoding)))
  unfold prune
  exact mapStage.comp (context_poly.prod src)

theorem choices_poly : ComputableInPolyTime choices encBody encUnary := by
  have records := flatMapWithInput (f := fun (_ : Body) (f : Factor) => f.2) (id' (encIn := encBody))
    (snd encBody factorEncoding).snd'
  exact ((length_list encSystem).comp records).of_enc_eq (fun _ => congrArg encUnary (by simp [choices,List.length_flatMap]))

attribute [local semireducible] filterOptions

private theorem pruned_length (B : Equations) (fs : Body) :
    (encBody (fs.map (filterOptions B))).length ≤ (encBody fs).length := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    have bound := length_encList_sublist encSystem (List.filter_sublist (p := fun F => XORSAT.solve (B++F)) (l := f.2))
    have head : (factorEncoding (filterOptions B f)).length ≤ (factorEncoding f).length := by
      simp only [factorEncoding,length_encPair,filterOptions]
      exact Nat.add_le_add_left bound _
    change (encList factorEncoding ((f::fs).map (filterOptions B))).length ≤ (encList factorEncoding (f::fs)).length
    simp only [List.map_cons,encList_cons,List.length_append,length_frame]
    change 2*(factorEncoding (filterOptions B f)).length+1+(encBody (fs.map (filterOptions B))).length ≤
      2*(factorEncoding f).length+1+(encBody fs).length
    omega

private theorem iterate_length (G : Equations) (fs : Body) (k : Nat) :
    (encBody ((prune G)^[k] fs)).length ≤ (encBody fs).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (pruned_length (context G ((prune G)^[k] fs)) ((prune G)^[k] fs)).trans ih

theorem close_bounded (G : Equations) (fs : Body) : (prune G)^[choices fs] fs = close G fs := by
  obtain ⟨k,atStop,count⟩ := close_steps G fs
  have enough : k ≤ choices fs := by omega
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le enough
  have stays (i : Nat) : (prune G)^[i] (close G fs) = close G fs := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,(close_properties G fs).1]
  rw [eq,Nat.add_comm,Function.iterate_add_apply,atStop,stays]

attribute [local irreducible] prune choices

theorem close_poly : ComputableInPolyTime (fun p : Equations × Body => close p.1 p.2) encBlock encBody := by
  let initial := snd encSystem encBody
  have native := iterateWith (step := prune) (fst encSystem encBody) (choices_poly.comp initial) initial prune_poly
    initial.polyBounded_length (fun p i _ => iterate_length p.1 p.2 i)
  exact native.of_enc_eq (fun p => congrArg encBody (close_bounded p.1 p.2).symm)

private theorem entails_poly : ComputableInPolyTime (fun p : Equations × Equations => Parallels.entails p.1 p.2)
    (encPair encSystem encSystem) encBool := by
  let env := encPair encSystem encSystem
  exact allWithInput (test := fun (p : Equations × Equations) e => AffineWidthTwo.implies (p.1,e))
    (snd encSystem encSystem) (AffineWidthTwo.implies_poly.comp ((fst env encEqn).fst'.prod (snd env encEqn)))

private theorem factorEntails_poly : ComputableInPolyTime
    (fun p : Equations × Factor => p.2.2.any (Parallels.entails p.1)) encFilter encBool := by
  let entry := fst encFilter encSystem
  exact anyWithInput (test := fun (p : Equations × Factor) F => Parallels.entails p.1 F)
    (snd encSystem factorEncoding).snd' (entails_poly.comp (entry.fst'.prod (snd encFilter encSystem)))

private theorem emptyFactor_poly : ComputableInPolyTime (fun f : Factor => f.2.isEmpty) factorEncoding encBool := by
  have size := (length_list encSystem).comp (snd encNames encOptions)
  exact (decide_eq' size (const 0)).of_enc_eq (fun ⟨_,choices⟩ => congrArg encBool (by cases choices <;> rfl))

theorem probe_poly : ComputableInPolyTime (fun p : Equations × Body => probe p.1 p.2)
    encBlock (encOption encBool) := by
  let fs := snd encSystem encBody
  have live := XORSAT.computableInPolyTime_solve.comp context_poly
  have dead := anyWithInput (test := fun (_ : Equations × Body) f => f.2.isEmpty) fs
    (emptyFactor_poly.comp (snd encBlock factorEncoding))
  have enough := allWithInput (test := fun (p : Equations × Body) f => f.2.any (Parallels.entails (context p.1 p.2)))
    fs (factorEntails_poly.comp ((context_poly.comp (fst encBlock factorEncoding)).prod (snd encBlock factorEncoding)))
  exact (bool_or' (bool_not.comp live) dead).ite (const (some false)) (enough.ite (const (some true)) (const none))

theorem targetDecision_poly : ComputableInPolyTime
    (fun p : Equations × Body => probe p.1 (close p.1 p.2)) encBlock (encOption encBool) :=
  probe_poly.comp ((fst encSystem encBody).prod close_poly)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.close_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.probe_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.targetDecision_poly
