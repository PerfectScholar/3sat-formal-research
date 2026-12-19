import ResidualContextGroundSeparatorPairRelaxationNative
import ResidualBinaryFrameSharedProjectionNative
import BinaryCoreBarrier

/-! Check ternary row deletions against two shared, retained relaxations. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)

set_option maxHeartbeats 850000
attribute [local irreducible] GuardImplicationTable.build ContextGround.ambient
  AffineSharedElimination.run Relaxation.attempt Relaxation.solveCNF Raw.decode

def ternary (r : Clause Nat) : Bool := Decidable.decide (r.length = 3)

def slot (r : Clause Nat) (i : Nat) : Literal Nat := (r.drop i).headD (0,false)

def shortSubrows (r : Clause Nat) : CNF Nat :=
  let x := slot r 0
  let y := slot r 1
  let z := slot r 2
  [[],[x],[y],[z],[x,y],[x,z],[y,z]]

def subrows (r : Clause Nat) : CNF Nat := r :: shortSubrows r

theorem short_subrow {r t : Clause Nat} (wide : ternary r = true) (used : t ∈ shortSubrows r) :
    t.length ≤ 2 ∧ t ⊆ r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  all_goals simp [ternary] at wide
  subst rest
  simp only [shortSubrows,slot,List.drop_zero,List.drop_succ_cons,List.headD_cons,
    List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.subset_def]

theorem subrow {r t : Clause Nat} (wide : ternary r = true) (used : t ∈ subrows r) : t ⊆ r := by
  rcases List.mem_cons.mp used with rfl | used
  · exact fun _ h => h
  · exact (short_subrow wide used).2

def separation (t : Clause Nat) : AffineEquation Nat :=
  ⟨t.map Prod.fst, !((t.map fun l => !l.2).sum)⟩

theorem separation_implies {t r : Clause Nat} (subset : t ⊆ r) {a : Nat → Bool}
    (holds : (separation t).Holds a) : r.eval a = true := by
  by_contra no
  have fixed (l : Literal Nat) (used : l ∈ t) : a l.1 = !l.2 := by
    have off : ¬ a l.1 = l.2 := fun h =>
      no ((Clause.eval_eq_true_iff ..).mpr ⟨l,subset used,h⟩)
    rcases l with ⟨v,b⟩
    cases bit : a v <;> cases b <;> simp_all
  have same : (t.map Prod.fst).map a = t.map (fun l => !l.2) := by
    rw [List.map_map]
    exact List.map_congr_left fixed
  change ((t.map Prod.fst).map a).sum = !((t.map fun l => !l.2).sum) at holds
  rw [same] at holds
  revert holds
  cases (t.map fun l => !l.2).sum <;> decide

abbrev Tag := Clause Nat × AffineEquation Nat

def rowTags (r : Clause Nat) : List Tag :=
  if ternary r then (subrows r).map fun t => (r,separation t) else []

def tags (s : Mixed) : List Tag := s.2.flatMap rowTags

theorem tag_iff {s : Mixed} {r : Clause Nat} {e : AffineEquation Nat} :
    (r,e) ∈ tags s ↔ r ∈ s.2 ∧ ternary r = true ∧ ∃ t ∈ subrows r,separation t = e := by
  simp only [tags,List.mem_flatMap,rowTags]
  constructor
  · rintro ⟨c,used,entry⟩
    split at entry
    · obtain ⟨t,inSub,h⟩ := List.mem_map.mp entry
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨used,by assumption,t,inSub,rfl⟩
    · simp at entry
  · rintro ⟨used,wide,t,inSub,rfl⟩
    exact ⟨r,used,by simp only [wide,ite_true]; exact List.mem_map_of_mem inSub⟩

theorem tag_count (s : Mixed) : (tags s).length ≤ 8 * s.2.length := by
  have rowBound (r : Clause Nat) : (rowTags r).length ≤ 8 := by
    simp only [rowTags]
    split <;> simp [subrows,shortSubrows]
  change (s.2.flatMap rowTags).length ≤ 8 * s.2.length
  induction s.2 with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have bound := rowBound r
    omega

def selected (p : List Tag × List Bool) : CNF Nat :=
  ((p.1.zip p.2).filter Prod.snd).map (fun item => item.1.1)

private theorem selected_iff {qs : List Tag} {bs : List Bool} {r : Clause Nat} :
    r ∈ selected (qs,bs) ↔ ∃ (i : Nat) (e : AffineEquation Nat), qs[i]? = some (r,e) ∧ bs[i]? = some true := by
  simp only [selected,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨⟨c,e⟩,b⟩,⟨pair,bit⟩,eq⟩
    change b = true at bit
    change c = r at eq
    subst b c
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp pair
    exact ⟨i,e,List.getElem?_zip_eq_some.mp found⟩
  · rintro ⟨i,e,tag,accepted⟩
    exact ⟨((r,e),true),⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨tag,accepted⟩),rfl⟩,rfl⟩

def affinePlan (s : Mixed) : CNF Nat :=
  let qs := tags s
  selected (qs,(AffineSharedElimination.run (ContextGround.ambient s,qs.map Prod.snd)).2)

theorem affine_plan_exact (s : Mixed) (r : Clause Nat) :
    r ∈ affinePlan s ↔ r ∈ s.2 ∧ ternary r = true ∧
      ∃ t ∈ subrows r, ∀ a, (ContextGround.ambient s).Holds a → (separation t).Holds a := by
  rw [affinePlan,selected_iff]
  constructor
  · rintro ⟨i,e,seen,answer⟩
    obtain ⟨target,eq,proof⟩ := (AffineSharedElimination.run_replies _ i).mp answer
    simp [List.getElem?_map,seen] at eq
    subst target
    obtain ⟨used,wide,t,inSub,rfl⟩ := tag_iff.mp (List.mem_of_getElem? seen)
    exact ⟨used,wide,t,inSub,proof⟩
  · rintro ⟨used,wide,t,inSub,proof⟩
    have tag := tag_iff.mpr ⟨used,wide,t,inSub,rfl⟩
    obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp tag
    exact ⟨i,separation t,seen,(AffineSharedElimination.run_replies _ i).mpr
      ⟨separation t,by simp [List.getElem?_map,seen],proof⟩⟩

def binaryRejects (o : GuardImplicationTable.Oracle) (r : Clause Nat) : Bool :=
  (shortSubrows r).any (clauseCheck o)

theorem binary_rejects_sound {s : Mixed} {r : Clause Nat} (wide : ternary r = true)
    (reject : binaryRejects (GuardImplicationTable.build (Relaxation.binaryQuery s)) r = true)
    {a : Nat → Bool} (model : (Relaxation.binaryQuery s).eval a = true) : r.eval a = true := by
  obtain ⟨t,used,hit⟩ := List.any_eq_true.mp reject
  have ⟨small,subset⟩ := short_subrow wide used
  have hit := (clauseCheck_exact (Relaxation.binary_query_width s) t small).mp hit a model
  obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp hit
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,subset hl,val⟩

private theorem literal_majority (l : Literal Nat) (a b c : Nat → Bool) :
    l.eval (fun v => BoundaryStates.majority (a v) (b v) (c v)) =
      BoundaryStates.majority (l.eval a) (l.eval b) (l.eval c) := by
  rcases l with ⟨v,s⟩
  simp only [Literal.eval]
  cases s <;> cases a v <;> cases b v <;> cases c v <;> simp [BoundaryStates.majority]

theorem binary_rejects_exact (s : Mixed) (r : Clause Nat) (wide : ternary r = true) :
    binaryRejects (GuardImplicationTable.build (Relaxation.binaryQuery s)) r = true ↔
      ∀ a, (Relaxation.binaryQuery s).eval a = true → r.eval a = true := by
  refine ⟨fun hit _ model => binary_rejects_sound wide hit model,?_⟩
  intro entails
  by_contra notFound
  let f := Relaxation.binaryQuery s
  have narrow : ∀ c ∈ f,c.length ≤ 2 := Relaxation.binary_query_width s
  have witness (t : Clause Nat) (used : t ∈ shortSubrows r) : ∃ a, f.eval a = true ∧ t.eval a = false := by
    by_contra no
    push Not at no
    have force (a : Nat → Bool) (h : f.eval a = true) : t.eval a = true := by
      cases hit : t.eval a
      · exact (no a h hit).elim
      · rfl
    exact notFound (List.any_eq_true.mpr ⟨t,used,(clauseCheck_exact narrow t
      (short_subrow wide used).1).mpr force⟩)
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  all_goals simp [ternary] at wide
  subst rest
  have xy : [x,y] ∈ shortSubrows [x,y,z] := by simp [shortSubrows,slot]
  have xz : [x,z] ∈ shortSubrows [x,y,z] := by simp [shortSubrows,slot]
  have yz : [y,z] ∈ shortSubrows [x,y,z] := by simp [shortSubrows,slot]
  obtain ⟨a,ma,offA⟩ := witness _ xy
  obtain ⟨b,mb,offB⟩ := witness _ xz
  obtain ⟨c,mc,offC⟩ := witness _ yz
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff] at offA offB offC
  let m (v : Nat) := BoundaryStates.majority (a v) (b v) (c v)
  have badX : x.eval m = false := by
    rw [literal_majority,offA.1,offB.1]
    simp [BoundaryStates.majority]
  have badY : y.eval m = false := by
    rw [literal_majority,offA.2,offC.1]
    simp [BoundaryStates.majority]
  have badZ : z.eval m = false := by
    rw [literal_majority,offB.2,offC.2]
    simp [BoundaryStates.majority]
  have counter := entails m (BinaryCoreSummary.widthTwo_majority f narrow a b c ma mb mc)
  change (x.eval m || (y.eval m || (z.eval m || false))) = true at counter
  rw [badX,badY,badZ] at counter
  contradiction

def remove (p : CNF Nat × GuardImplicationTable.Oracle) (r : Clause Nat) : Bool :=
  ternary r && (p.1.contains r || binaryRejects p.2 r)

def prune (s : Mixed) : Mixed :=
  let data := (affinePlan s,GuardImplicationTable.build (Relaxation.binaryQuery s))
  (s.1,s.2.filter fun r => !remove data r)

theorem binary_frame_stays (s : Mixed) : Relaxation.binaryFrame (prune s) = Relaxation.binaryFrame s := by
  change (s.2.filter _).filter AffineBinaryAbsorption.binary = s.2.filter AffineBinaryAbsorption.binary
  rw [List.filter_filter]
  apply List.filter_congr
  intro r used
  cases short : AffineBinaryAbsorption.binary r with
  | false => simp
  | true =>
    have length : r.length ≤ 2 := of_decide_eq_true short
    have long : ternary r = false := by unfold ternary; simp only [decide_eq_false_iff_not]; omega
    simp [remove,long]

theorem ambient_stays (s : Mixed) : ContextGround.ambient (prune s) = ContextGround.ambient s := by
  simp only [ContextGround.ambient,ContextComponent.frameFacts]
  change s.1 ++ AffineFrameConsequences.hull (Relaxation.binaryFrame (prune s)) =
    s.1 ++ AffineFrameConsequences.hull (Relaxation.binaryFrame s)
  rw [binary_frame_stays]

theorem binary_query_stays (s : Mixed) : Relaxation.binaryQuery (prune s) = Relaxation.binaryQuery s := by
  unfold Relaxation.binaryQuery
  rw [binary_frame_stays]
  rfl

theorem prune_exact (s : Mixed) (a : Nat → Bool) :
    Feedback.Units.Model (prune s) a ↔ Feedback.Units.Model s a := by
  constructor
  · intro model
    have aff := Relaxation.ambient_keeps model
    rw [ambient_stays] at aff
    have bin := Relaxation.binary_query_keeps model
    rw [binary_query_stays] at bin
    refine ⟨model.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases keep : remove (affinePlan s,GuardImplicationTable.build (Relaxation.binaryQuery s)) r
    · exact (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mpr ⟨used,by simp [keep]⟩)
    · simp only [remove,Bool.and_eq_true] at keep
      obtain ⟨wide,yes⟩ := keep
      rcases Bool.or_eq_true_iff.mp yes with found | found
      · obtain ⟨_,_,t,atRow,holds⟩ := (affine_plan_exact s r).mp (List.contains_iff_mem.mp found)
        exact separation_implies (subrow wide atRow) (holds a aff)
      · exact binary_rejects_sound wide found bin
  · intro model
    exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp used).1⟩

theorem prune_sat (s : Mixed) : Satisfiable (prune s) ↔ Satisfiable s :=
  exists_congr (prune_exact s)

def decideReduced (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  if s.2.isEmpty then some (XORSAT.solve s.1) else Relaxation.attempt rank cap held width s

theorem decide_reduced_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : decideReduced rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  unfold decideReduced at h
  split at h
  · rename_i empty
    obtain rfl := Option.some.inj h
    have nil : s.2 = [] := List.isEmpty_iff.mp empty
    rw [XORSAT.solve_eq_true_iff]
    change (∃ a, s.1.Holds a) ↔ ∃ a, s.1.Holds a ∧ s.2.eval a = true
    simp [nil,CNF.eval_nil]
  · exact Relaxation.attempt_exact h

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  decideReduced rank cap held width (prune s)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (decide_reduced_exact h).trans (prune_sat s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => Relaxation.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at h
  cases hit : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [hit,Option.orElse_none] at h
    exact Relaxation.solve_cnf_exact h
  | some a =>
    rw [hit,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact (attempt_exact hit).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : Relaxation.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases hit : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact hit).trans (Raw.decode_sat f)).trans (Relaxation.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune
