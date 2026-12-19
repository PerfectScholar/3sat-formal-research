import ResidualCyclicWindowRelativeBinarySemanticSectionNative
import ResidualImplicationSyndromeScaffoldPeriodsNative

/-! Compute semantic translations of a binary fibre from shared pair tables. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open FlipNormalization (Stabilizes)
open AffineTriangularPivots (Homogeneous pivots xor_twice)
open SeparatorRank (Model candidates)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

namespace PairFrame
export CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
  (Scope Bits Table scope scopes scopes_poly table table_exact table_poly viable read value shift shift_twice
   rowsAt rowsAt_exact rowsAt_poly directions directions_exact clause_congr)
end PairFrame

abbrev Phase := Literal Nat
abbrev Cache := GuardImplicationTable.Oracle × List (PairFrame.Scope × PairFrame.Table)

set_option maxRecDepth 15000
set_option maxHeartbeats 2300000

def Fibre (f : CNF Nat) (p : Phase) (a : Nat → Bool) : Prop :=
  f.eval a = true ∧ a p.1 = p.2

def clip (o : GuardImplicationTable.Oracle) (p : Phase) (s : PairFrame.Scope)
    (t : PairFrame.Table) : PairFrame.Table :=
  let self := ProjectedPins.Shared.compatible o p p
  let left (b : Bool) := ProjectedPins.Shared.compatible o p (s.1,b)
  let right (b : Bool) := ProjectedPins.Shared.compatible o p (s.2,b)
  ((t.1.1 && (self && (left false && right false)),t.1.2 && (self && (left false && right true))),
   (t.2.1 && (self && (left true && right false)),t.2.2 && (self && (left true && right true))))

def cache (f : CNF Nat) : Cache :=
  let o := GuardImplicationTable.build f
  (o,(PairFrame.scopes f).map fun s => (s,PairFrame.table o s))

def directions (data : Cache) (p : Phase) : XORSAT.System :=
  ⟨[p.1],false⟩ :: data.2.flatMap (fun q => PairFrame.rowsAt q.1 (clip data.1 p q.1 q.2))

theorem clip_lookup (o : GuardImplicationTable.Oracle) (p : Phase) (s : PairFrame.Scope)
    (t : PairFrame.Table) (w : PairFrame.Bits) :
    PairFrame.read (clip o p s t) w =
      (PairFrame.read t w && ProjectedPins.Shared.extend o p [(s.1,w.1),(s.2,w.2)]) := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> simp [clip,PairFrame.read,ProjectedPins.Shared.extend]

theorem clipped_exact {f : CNF Nat} (small : Small f)
    (p : Phase) (s : PairFrame.Scope) (w : PairFrame.Bits) :
    PairFrame.read (clip (GuardImplicationTable.build f) p s (PairFrame.table (GuardImplicationTable.build f) s)) w = true ↔
      ∃ a,Fibre f p a ∧ PairFrame.value s a = w := by
  let pair : Clause Nat := [(s.1,w.1),(s.2,w.2)]
  let o := GuardImplicationTable.build f
  have base : PairFrame.read (PairFrame.table o s) w = ProjectedPins.viable f pair := by
    have syntactic : PairFrame.read (PairFrame.table o s) w = ProjectedPins.Shared.check o pair := by
      rcases w with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    exact syntactic.trans (ProjectedPins.Shared.pairwise_extend small pair)
  have exact' : ProjectedPins.viable f (p :: pair) = true ↔
      ∃ a,Fibre f p a ∧ PairFrame.value s a = w := by
    obtain ⟨a,b⟩ := w
    simp [ProjectedPins.viable_exact small,Fibre,pair,PairFrame.value,and_assoc]
  rw [clip_lookup,base,← exact']
  by_cases live : ProjectedPins.viable f pair = true
  · rw [live,Bool.true_and,ProjectedPins.Shared.extend_exact small live]
  · have dead : ProjectedPins.viable f (p :: pair) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨a,holds,pins⟩ := (ProjectedPins.viable_exact small _).mp yes
      exact live ((ProjectedPins.viable_exact small _).mpr
        ⟨a,holds,fun l used => pins l (List.mem_cons_of_mem _ used)⟩)
    rw [Bool.eq_false_iff.mpr live,dead]
    rfl

private theorem cross_of_live (o : GuardImplicationTable.Oracle) {p l : Phase}
    (yes : ProjectedPins.Shared.check o [p,l] = true) :
    ProjectedPins.Shared.compatible o p p = true ∧ ProjectedPins.Shared.compatible o p l = true := by
  have all := (Bool.and_eq_true_iff.mp yes).2
  exact ⟨List.all_eq_true.mp (List.all_eq_true.mp all p (by simp)) p (by simp),
    List.all_eq_true.mp (List.all_eq_true.mp all p (by simp)) l (by simp)⟩

/-- If both endpoints retain both values, the cached pair table is unchanged. -/
theorem free_pair_unchanged (o : GuardImplicationTable.Oracle) (p : Phase) (s : PairFrame.Scope)
    (t : PairFrame.Table)
    (left : ∀ b,ProjectedPins.Shared.check o [p,(s.1,b)] = true)
    (right : ∀ b,ProjectedPins.Shared.check o [p,(s.2,b)] = true) :
    clip o p s t = t := by
  obtain ⟨a,b⟩ := t
  obtain ⟨a₀,a₁⟩ := a
  obtain ⟨b₀,b₁⟩ := b
  simp only [clip,(cross_of_live o (left false)).1,(cross_of_live o (left false)).2,
    (cross_of_live o (left true)).2,(cross_of_live o (right false)).2,(cross_of_live o (right true)).2,Bool.and_true]

theorem directions_zero (data : Cache) (p : Phase) : Homogeneous (directions data p) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · obtain ⟨entry,_,local_⟩ := List.mem_flatMap.mp he
    unfold PairFrame.rowsAt at local_
    rcases List.mem_append.mp local_ with first | rest
    · rcases List.mem_append.mp first with at₁ | at₂
      · split at at₁ <;> simp_all
      · split at at₂ <;> simp_all
    · split at rest <;> simp_all

attribute [local irreducible] GuardImplicationTable.build PairFrame.scopes PairFrame.table PairFrame.rowsAt in
theorem directions_exact {f : CNF Nat} (small : Small f) (p : Phase) (m : Nat → Bool) :
    (directions (cache f) p).Holds m ↔ m p.1 = false ∧ Stabilizes (Fibre f p) m := by
  let o := GuardImplicationTable.build f
  let readAt (s : PairFrame.Scope) := PairFrame.read (clip o p s (PairFrame.table o s))
  have rows :
      (directions (cache f) p).Holds m ↔ m p.1 = false ∧ ∀ s ∈ PairFrame.scopes f,
        ∀ w, readAt s (PairFrame.shift w (PairFrame.value s m)) = readAt s w := by
    have unitLaw : (⟨[p.1],false⟩ : AffineEquation Nat).Holds m ↔ m p.1 = false :=
      PhaseJoin.AffineClauseVolume.pin_holds m (p.1,false)
    simp only [directions,cache,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_flatMap,List.forall_mem_map]
    refine and_congr unitLaw (forall₂_congr (fun s _ => ?_))
    exact PairFrame.rowsAt_exact s (clip o p s (PairFrame.table o s)) m
  rw [rows]
  have used {r : Clause Nat} (hr : r ∈ f) : PairFrame.scope r ∈ PairFrame.scopes f := by
    unfold PairFrame.scopes
    exact List.mem_dedup.mpr (List.mem_map_of_mem hr)
  have readLaw (s : PairFrame.Scope) (w : PairFrame.Bits) :
      readAt s w = true ↔ ∃ a,Fibre f p a ∧ PairFrame.value s a = w := clipped_exact small p s w
  constructor
  · rintro ⟨fixed,local_⟩
    have forward (a : Nat → Bool) (model : Fibre f p a) : Fibre f p (FlipNormalization.xor a m) := by
      refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,by simp [FlipNormalization.xor,fixed,model.2]⟩
      intro r hr
      let s := PairFrame.scope r
      have seen := (readLaw s (PairFrame.value s a)).mpr ⟨a,model,rfl⟩
      have shifted : readAt s (PairFrame.value s (FlipNormalization.xor a m)) = true :=
        (local_ s (used hr) (PairFrame.value s a)).trans seen
      obtain ⟨b,bModel,equal⟩ := (readLaw s _).mp shifted
      exact (PairFrame.clause_congr (small r hr) equal.symm).trans
        ((CNF.eval_eq_true_iff ..).mp bModel.1 r hr)
    exact ⟨fixed,fun a => ⟨forward a,fun h => by simpa only [xor_twice] using forward _ h⟩⟩
  · rintro ⟨fixed,preserves⟩
    refine ⟨fixed,fun s _ w => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [readLaw,readLaw]
    constructor
    · rintro ⟨a,model,agrees⟩
      refine ⟨FlipNormalization.xor a m,(preserves a).mp model,?_⟩
      change PairFrame.shift (PairFrame.value s a) (PairFrame.value s m) = w
      rw [agrees,PairFrame.shift_twice]
    · rintro ⟨a,model,agrees⟩
      refine ⟨FlipNormalization.xor a m,(preserves a).mp model,?_⟩
      change PairFrame.shift (PairFrame.value s a) (PairFrame.value s m) = _
      rw [agrees]

/-- Global moves fixing a pivot are the intersection of the two fibre groups. -/
theorem intersection_exact {f : CNF Nat} (small : Small f) (v : Nat) (d : Nat → Bool) :
    ((directions (cache f) (v,false)).Holds d ∧ (directions (cache f) (v,true)).Holds d) ↔
      d v = false ∧ (PairFrame.directions f).Holds d := by
  rw [directions_exact small,directions_exact small,PairFrame.directions_exact small]
  constructor
  · rintro ⟨⟨fixed,negative⟩,⟨_,positive⟩⟩
    have forward (a : Nat → Bool) (holds : f.eval a = true) : f.eval (FlipNormalization.xor a d) = true := by
      cases h : a v
      · exact ((negative a).mp ⟨holds,h⟩).1
      · exact ((positive a).mp ⟨holds,h⟩).1
    exact ⟨fixed,fun a => ⟨forward a,fun h => by simpa only [xor_twice] using forward _ h⟩⟩
  · rintro ⟨fixed,preserves⟩
    have phase (b : Bool) : Stabilizes (Fibre f (v,b)) d := by
      intro a
      change (f.eval a = true ∧ a v = b) ↔ (f.eval (FlipNormalization.xor a d) = true ∧ _)
      exact and_congr (preserves a) (by simp [FlipNormalization.xor,fixed])
    exact ⟨⟨fixed,phase false⟩,⟨fixed,phase true⟩⟩

/-- The one-literal query also detects an empty fibre before building directions. -/
theorem phase_live {f : CNF Nat} (small : Small f) (p : Phase) :
    ProjectedPins.Shared.check (cache f).1 [p] = true ↔ ∃ a,Fibre f p a := by
  change ProjectedPins.Shared.check (GuardImplicationTable.build f) [p] = true ↔ _
  rw [ProjectedPins.Shared.pairwise_extend small,ProjectedPins.viable_exact small]
  simp [Fibre]

#print axioms clipped_exact
#print axioms free_pair_unchanged
#print axioms directions_exact
#print axioms intersection_exact
#print axioms phase_live

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod
