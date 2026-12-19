import AffineConditionalSyndromeDemandEnvelope

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope

open Cslib Cslib.BitString Cslib.Algorithms.Lean.MaxFlow CanonicalResidual.SemanticSupport
open MatchingAbsorb

set_option maxHeartbeats 2200000

def omitted (q : Instance) : List Nat :=
  (List.range q.1.length).filter (fun i => !(upper q).getD i false)

private theorem graph_test {p : Board} {skip : List Nat} {e : Fin (side p) × Fin (side p)} :
    MatchingAbsorb.graph p skip e = true ↔ MatchingAbsorb.graph p [] e = true ∧ e.1.val ∉ skip := by
  simp only [MatchingAbsorb.graph,cell,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_nil,Bool.not_false,Bool.and_true]
  constructor
  · rintro ⟨⟨range,out⟩,live⟩
    exact ⟨⟨range,live⟩,fun seen => out (List.contains_iff_mem.mpr seen)⟩
  · rintro ⟨⟨range,live⟩,out⟩
    exact ⟨⟨range,fun seen => out (List.contains_iff_mem.mp seen)⟩,live⟩

theorem graph_erase_after (p : Board) (skip : List Nat) (i : Fin (side p)) :
    MatchingAbsorb.graph p (i.val :: skip) = eraseLeft (MatchingAbsorb.graph p skip) i := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [graph_test (skip := i.val :: skip),eraseLeft,Bool.and_eq_true,decide_eq_true_eq,graph_test (skip := skip)]
  simp only [List.mem_cons,not_or]
  have h : e.1.val ≠ i.val ↔ e.1 ≠ i := ⟨fun no same => no (congrArg Fin.val same),fun no same => no (Fin.ext same)⟩
  constructor
  · rintro ⟨live,apart,kept⟩
    exact ⟨h.mp apart,live,kept⟩
  · rintro ⟨apart,live,kept⟩
    exact ⟨live,h.mpr apart,kept⟩

theorem covers_restricted {p : Board} {skip : List Nat} {demand : Finset (Fin (side p))}
    (valid : ∀ i ∈ demand, i.val ∉ skip) :
    Covers (MatchingAbsorb.graph p skip) demand ↔ Covers (MatchingAbsorb.graph p []) demand := by
  constructor
  · rintro ⟨M,⟨edges,l,r⟩,used⟩
    exact ⟨M,⟨fun e he => (graph_test.mp (edges e he)).1,l,r⟩,used⟩
  · rintro ⟨M,⟨edges,l,r⟩,used⟩
    let keeps := M.filter (fun e => e.1.val ∉ skip)
    refine ⟨keeps,⟨?_,?_,?_⟩,?_⟩
    · intro e he
      exact graph_test.mpr ⟨edges _ (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
    · intro u v w hv hw
      exact l u v w (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
    · intro u v w hu hv
      exact r u v w (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
    · intro j hj
      obtain ⟨v,hv⟩ := mem_matchedLeft.mp (used hj)
      exact mem_matchedLeft.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,valid j hj⟩⟩

def erasable (p : Board) (skip : List Nat) : List Nat :=
  let base := rank p skip
  (List.range p.1).filter (fun i => !skip.contains i && decide (rank p (i::skip) < base))

theorem erasable_forced {p : Board} {skip : List Nat} {i : Fin (side p)}
    (h : i.val ∈ erasable p skip) : Forced (MatchingAbsorb.graph p skip) i := by
  have gap : rank p (i.val::skip) < rank p skip := by
    have pass : (!skip.contains i.val && decide (rank p (i.val::skip) < rank p skip)) = true :=
      (List.mem_filter.mp h).2
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp pass).2
  rw [rank_correct p (i.val::skip), rank_correct p skip] at gap
  have small := maximum_correct p (i.val::skip)
  rw [graph_erase_after] at small
  exact (forced_iff_gap (maximum_correct p skip) small).mp gap

theorem normal_cover {q : Instance} (z : Word q.1.length) :
    z ∈ choices q.1.length (MixedMatching.ordinary q) ↔
      Covers (MatchingAbsorb.graph (q.1.length,MixedMatching.ordinary q) [])
        (demandSet (q.1.length,MixedMatching.ordinary q) z) := by
  have shape := MixedMatching.ordinary_shape q q.1
  apply choices_iff_cover z _ shape.2
  intro r hr
  simpa only [zeroWord,MixedMatching.remainder,length_listXor] using shape.1 r hr

theorem residual_projection {q : Instance} {s : Word q.1.length}
    (hit : s ∈ choices q.1.length (MixedMatching.exceptional q)) :
    let p := (q.1.length,MixedMatching.ordinary q)
    let mask := erasable p (omitted q)
    let demand := s + ofList q.1.length q.1
    keepWord mask demand ∈ choices q.1.length p.2 ↔ demand ∈ choices q.1.length p.2 := by
  dsimp only
  let p := (q.1.length,MixedMatching.ordinary q)
  let d := s + ofList q.1.length q.1
  let mask := erasable p (omitted q)
  have remain (i : Fin (side p)) (used : i ∈ demandSet p d) : i.val ∉ omitted q := by
    obtain ⟨_,h,hot⟩ := Finset.mem_filter.mp used
    have tall := (encloses hit ⟨i.val,h⟩).2 hot
    change (upper q).getD i.val false = true at tall
    intro dropped
    have cold := (List.mem_filter.mp dropped).2
    rw [tall] at cold
    contradiction
  have remainMask (i : Fin (side p)) (used : i ∈ demandSet p (keepWord mask d)) :
      i.val ∉ omitted q := by
    obtain ⟨_,h,hot⟩ := Finset.mem_filter.mp used
    exact remain i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(Bool.and_eq_true_iff.mp hot).1⟩)
  change keepWord mask d ∈ choices p.1 p.2 ↔ d ∈ choices p.1 p.2
  rw [normal_cover (keepWord mask d),normal_cover d,← covers_restricted remainMask,← covers_restricted remain]
  apply covers_congr
  intro i
  by_cases cut : i.val ∈ mask
  · exact .inr (erasable_forced cut)
  · exact .inl (by simp [demandSet,keepWord,cut])

def prepare (q : Instance) : Instance :=
  prepareWith q (erasable (q.1.length,MixedMatching.ordinary q) (omitted q))

theorem prepare_exact (q : Instance) : RePair.HasSum (prepare q) ↔ RePair.HasSum q :=
  prepareWith_exact q _ (fun _ used => residual_projection used)

private theorem monotone (p : Board) {a b : Word p.1}
    (sub : ∀ i, a i = true → b i = true) (hit : Covers (MatchingAbsorb.graph p []) (demandSet p b)) :
    Covers (MatchingAbsorb.graph p []) (demandSet p a) := by
  obtain ⟨M,valid,covers⟩ := hit
  refine ⟨M,valid,?_⟩
  intro i used
  obtain ⟨_,h,hot⟩ := Finset.mem_filter.mp used
  exact covers (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,sub _ hot⟩)

def checkDemand (q : Instance) (t : Bits) : Bool :=
  ChoiceMatching.decideMatch (UnitMatching.menus (t,MixedMatching.ordinary q))

theorem checkDemand_exact {q : Instance} {t : Bits} (size : t.length = q.1.length) :
    checkDemand q t = true ↔ ofList q.1.length t ∈ choices q.1.length (MixedMatching.ordinary q) := by
  have shape := MixedMatching.ordinary_shape q q.1
  have valid : UnitMatching.Shape (t,MixedMatching.ordinary q) := by
    refine ⟨fun row hr => ?_,shape.2⟩
    simpa only [zeroWord,MixedMatching.remainder,length_listXor,size] using shape.1 row hr
  rw [checkDemand,ChoiceMatching.decideMatch_exact,UnitMatching.menus_exact,UnitMatching.owners_exact valid]
  unfold RePair.HasSum
  change ofList t.length t ∈ choices t.length (MixedMatching.ordinary q) ↔ _
  rw [size]

def nonemptyRows (bs : Blocks) : Bool := bs.all (fun row => !row.isEmpty)

theorem choices_nonempty (m : Nat) (bs : Blocks) :
    nonemptyRows bs = true ↔ ∃ s, s ∈ choices m bs := by
  induction bs with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  | cons row rows ih =>
    simp only [nonemptyRows,List.all_cons,Bool.and_eq_true]
    change (!row.isEmpty = true ∧ nonemptyRows rows = true) ↔ _
    rw [ih]
    constructor
    · rintro ⟨used,w,hw⟩
      cases row with
      | nil => simp at used
      | cons a tail => exact ⟨_,a,List.mem_cons_self,w,hw,rfl⟩
    · rintro ⟨_,a,ha,w,hw,rfl⟩
      exact ⟨by cases row <;> simp_all,⟨w,hw⟩⟩

def shortcut (q : Instance) : Option Bool :=
  if !nonemptyRows (MixedMatching.exceptional q) || !checkDemand q (lower q) then some false
  else if checkDemand q (upper q) then some true else none

theorem shortcut_sound {q : Instance} {v : Bool} (out : shortcut q = some v) :
    v = true ↔ RePair.HasSum q := by
  have exactSum :
      RePair.HasSum q ↔ ∃ s ∈ choices q.1.length (MixedMatching.exceptional q),
        s + ofList q.1.length q.1 ∈ choices q.1.length (MixedMatching.ordinary q) := by
    unfold RePair.HasSum
    rw [← CoordinateComponents.choices_perm (MixedMatching.partition_perm q),combined]
  have low (solved : RePair.HasSum q) : checkDemand q (lower q) = true := by
    obtain ⟨s,hs,matchS⟩ := exactSum.mp solved
    exact (checkDemand_exact (lower_length q)).mpr ((normal_cover _).mpr
      (monotone _ (fun i => (encloses hs i).1) ((normal_cover _).mp matchS)))
  have high (nonempty : nonemptyRows (MixedMatching.exceptional q) = true)
      (yes : checkDemand q (upper q) = true) : RePair.HasSum q := by
    obtain ⟨s,hs⟩ := (choices_nonempty q.1.length _).mp nonempty
    have supplies := (normal_cover _).mp ((checkDemand_exact (upper_length q)).mp yes)
    exact exactSum.mpr ⟨s,hs,(normal_cover _).mpr
      (monotone _ (fun i => (encloses hs i).2) supplies)⟩
  unfold shortcut at out
  split at out
  · rename_i no
    cases out
    have impossible : ¬ RePair.HasSum q := by
      intro solved
      obtain ⟨s,hs,_⟩ := exactSum.mp solved
      have nonempty := (choices_nonempty q.1.length _).mpr ⟨s,hs⟩
      rw [nonempty,low solved] at no
      contradiction
    simp [impossible]
  · rename_i consistent
    split at out
    · rename_i yes
      cases out
      have nonempty : nonemptyRows (MixedMatching.exceptional q) = true := by
        cases h : nonemptyRows (MixedMatching.exceptional q)
        · simp [h] at consistent
        · rfl
      simp [high nonempty yes]
    · contradiction

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope
