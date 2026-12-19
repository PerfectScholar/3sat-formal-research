import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorSolve
import ResidualSemanticSupportFloodClosureNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FactoredRewrite.Partial.Closure
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev J := encPair Ns Ss
private abbrev Js := encList J
private abbrev O := encOption B
private abbrev K := encPair C Ns
private abbrev Ws := encList encBits

set_option maxHeartbeats 1100000

theorem supports_poly : ComputableInPolyTime supports C Ss :=
  ((AutarkyProfile.dedup_poly Ns).comp (map (map (fst N B)))).comp ternary_poly

private theorem head_scope_poly : ComputableInPolyTime (fun rs : Scopes => rs.headD []) Ss Ns :=
  ComputableInPolyTime.headD []

private theorem empty_poly : ComputableInPolyTime (List.isEmpty (α := Names)) Ss B :=
  (beq (id' (encIn := Ss)) (const ([] : Scopes))).of_enc_eq (fun rs => by cases rs <;> rfl)

theorem children_poly : ComputableInPolyTime children J Js := by
  let state := fst J N
  let v := snd J N
  let context := fst (encPair J N) Ns
  let row := snd (encPair J N) Ns
  have tail : ComputableInPolyTime (fun p : Node × Nat => p.1.2.filter fun r => !r.contains p.2)
      (encPair J N) Ss :=
    filterWithInput (test := fun (p : Node × Nat) (r : Names) => !r.contains p.2)
      state.snd' (bool_not.comp (contains row context.snd'))
  let child := (cons' v state.fst').prod tail
  have next : ComputableInPolyTime
      (fun n : Node => (n.2.headD []).map fun v => (v :: n.1,n.2.filter fun r => !r.contains v)) J Js :=
    mapWithInput (f := fun (n : Node) v => (v :: n.1,n.2.filter fun r => !r.contains v))
      (head_scope_poly.comp (snd Ns Ss)) child
  let keep := cons' (id' (encIn := J)) (const ([] : List Node))
  exact (((empty_poly.comp (snd Ns Ss)).ite keep next).of_enc_eq (fun n => by
    rcases n with ⟨pins,rs⟩
    cases rs <;> rfl))

attribute [local irreducible] children

theorem advance_poly : ComputableInPolyTime advance Js Js :=
  flatMapWithInput (f := fun (_ : List Node) n => children n) id' (children_poly.comp (snd Js J))

theorem budget_poly : ComputableInPolyTime budget C U := by
  have count : ComputableInPolyTime (List.length (α := Clause Nat)) C U :=
    (length_list R).of_enc_eq (fun _ => rfl)
  exact unary_log_two.comp (unary_add' count (const 1))

private theorem initial_poly : ComputableInPolyTime (fun f => root (supports f)) C Js :=
  cons' ((const ([] : Names)).prod supports_poly) (const [])

def storage (f : CNF Nat) : Nat :=
  let m := f.length + 1
  let encoded := (Ss (supports f)).length
  m ^ 2 * (4 * (m * (2 * encoded + 1)) + 2 * encoded + 3)

theorem frontier_storage (f : CNF Nat) {i : Nat} (le : i ≤ budget f) :
    (Js (frontier (supports f) i)).length ≤ storage f := by
  let encoded := (Ss (supports f)).length
  let m := f.length + 1
  have entry (n : Node) (seen : n ∈ frontier (supports f) i) :
      (J n).length ≤ 2 * (m * (2 * encoded + 1)) + encoded + 1 := by
    obtain ⟨count,namesInside,pending⟩ := frontier_envelope (supports f) i n seen
    have pendingBits : (Ss n.2).length ≤ encoded := length_encList_sublist Ns pending
    have single (v : Nat) (used : v ∈ n.1) : (N v).length ≤ encoded := by
      obtain ⟨r,hr,contains⟩ := List.mem_flatten.mp (namesInside used)
      exact (length_le_encList_of_mem N contains).trans (length_le_encList_of_mem Ns hr)
    have slots : n.1.length ≤ m := count.trans (le.trans (Nat.log_le_self 2 m))
    have pinBound := (length_encList_le N n.1 single).trans (Nat.mul_le_mul_right _ slots)
    change (Ns n.1).length ≤ m * (2 * encoded + 1) at pinBound
    have frame := length_encPair (enc₁ := Ns) (enc₂ := Ss) n
    change (J n).length = _ at frame
    omega
  have count := frontier_log_count f le
  have all := (length_encList_le J _ entry).trans (Nat.mul_le_mul_right _ count)
  have sizeEq : 2 * (2 * (m * (2 * encoded + 1)) + encoded + 1) + 1 =
      4 * (m * (2 * encoded + 1)) + 2 * encoded + 3 := by omega
  rw [sizeEq] at all
  exact all

private theorem clause_count_bound : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => f.length + 1) := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length + 1) C U :=
    unary_add' ((length_list R).of_enc_eq (fun _ => rfl)) (const 1)
  simpa only [encUnary_apply,List.length_replicate] using count.polyBounded_length

theorem storage_bound : PolyBounded (fun f : CNF Nat => (C f).length) storage := by
  have scopes := supports_poly.polyBounded_length
  let size := clause_count_bound
  have raw := (size.mul size).mul
    ((((PolyBounded.const 4).mul (size.mul (((PolyBounded.const 2).mul scopes).add (.const 1)))).add
      ((PolyBounded.const 2).mul scopes)).add (.const 3))
  exact raw.mono (fun f => by simp [storage,pow_two])

theorem frontier_poly :
    ComputableInPolyTime (fun f => frontier (supports f) (budget f)) C Js :=
  ComputableInPolyTime.iterate budget_poly initial_poly advance_poly storage_bound
    (fun f i bound => frontier_storage (i := i) f bound)

theorem choose_poly : ComputableInPolyTime choose C (encOption Ns) := by
  have keep : ComputableInPolyTime (fun p : CNF Nat × Node => p.2.2.isEmpty) (encPair C J) B :=
    empty_poly.comp (snd C J).snd'
  have found := findWithInput (test := fun (_ : CNF Nat) n => n.2.isEmpty) frontier_poly keep
  exact optionMapWithInput (f := fun (_ : CNF Nat) (n : Node) => n.1) found (snd C J).fst'

theorem branch_check_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Names) × List Bool => branchCheck p.1.1 p.1.2 p.2)
      (encPair K encBits) B := by
  let q := fst K encBits
  let b := bitsToList.comp (snd K encBits)
  let assignments := (ComputableInPolyTime.zip N B).comp (q.snd'.prod b)
  have residue := SemanticSupport.FloodClosure.restrictList_poly.comp (q.fst'.prod assignments)
  exact (TwoSAT.computableInPolyTime_solve.comp residue).of_enc_eq (fun _ => rfl)

private theorem sign_width_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => min p.2.length (budget p.1)) K U :=
  unary_min' ((length_list N).comp (snd C Ns)) (budget_poly.comp (fst C Ns))

theorem words_poly : ComputableInPolyTime (fun p : CNF Nat × Names =>
    Cslib.BitString.enumList (min p.2.length (budget p.1))) K Ws := by
  apply bitsEnumList_of_polyBounded sign_width_poly
  refine (clause_count_bound.comp (fst C Ns).polyBounded_length).mono fun p => ?_
  simpa only [Cslib.BitString.length_enumList] using branch_count p.1 p.2

attribute [local irreducible] branchCheck

theorem decide_with_poly : ComputableInPolyTime (fun p : CNF Nat × Names => decideWith p.1 p.2) K B :=
  anyWithInput (test := fun (p : CNF Nat × Names) bits => branchCheck p.1 p.2 bits) words_poly branch_check_poly

attribute [local irreducible] choose decideWith in
theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have decision : ComputableInPolyTime (fun f => (choose f).map (decideWith f)) C O :=
    optionMapWithInput (f := decideWith) choose_poly decide_with_poly
  exact ((computableInPolyTime_all_length_le 3).ite decision (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encList encPair Boundary.fromSAT SourceHit.detects attempt in
theorem from_sat_poly (oldCap : Nat) : ComputableInPolyTime (fromSAT oldCap) C O := by
  let fallback := BinaryTorsoPath.Mixed.orElse_poly attempt_poly (Boundary.from_sat_poly oldCap)
  exact (SourceHit.detects_poly.ite (const (some true)) fallback).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
