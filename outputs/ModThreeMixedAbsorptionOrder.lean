import BoundaryStates
import Mathlib.Data.Finset.Card

/-! Bounded exact absorption is a monotone process on sets of handled
constraints. The semantic rule uses conjunction and majority closure. -/
namespace CanonicalResidual.BoundedMajorityAbsorption

open BoundaryStates (MajorityClosed)

variable {I V : Type} [DecidableEq I]

abbrev Relation (V : Type) := (V → Bool) → Prop

def Models (root : Relation V) (constraint : I → Relation V) (done : Finset I) (a : V → Bool) : Prop :=
  root a ∧ ∀ c ∈ done,constraint c a

theorem majority_congr {p q : Relation V} (eq : ∀ a,p a ↔ q a) : MajorityClosed p ↔ MajorityClosed q := by
  constructor
  · intro h a b c ha hb hc
    exact (eq _).mp (h a b c ((eq a).mpr ha) ((eq b).mpr hb) ((eq c).mpr hc))
  · intro h a b c ha hb hc
    exact (eq _).mpr (h a b c ((eq a).mp ha) ((eq b).mp hb) ((eq c).mp hc))

theorem majority_inter {p q : Relation V} (hp : MajorityClosed p) (hq : MajorityClosed q) :
    MajorityClosed (fun a => p a ∧ q a) := by
  intro a b c ha hb hc
  exact ⟨hp a b c ha.1 hb.1 hc.1,hq a b c ha.2 hb.2 hc.2⟩

theorem models_union (root : Relation V) (constraint : I → Relation V) (first second : Finset I) (a : V → Bool) :
    Models root constraint (first ∪ second) a ↔ Models root constraint first a ∧ Models root constraint second a := by
  constructor
  · rintro ⟨h,all⟩
    exact ⟨⟨h,fun i hi => all i (Finset.mem_union_left _ hi)⟩,h,fun i hi => all i (Finset.mem_union_right _ hi)⟩
  · rintro ⟨⟨h,left⟩,_,right⟩
    exact ⟨h,fun i hi => (Finset.mem_union.mp hi).elim (left i) (right i)⟩

theorem closed_union {root : Relation V} {constraint : I → Relation V} {s t : Finset I}
    (a : MajorityClosed (Models root constraint s)) (b : MajorityClosed (Models root constraint t)) :
    MajorityClosed (Models root constraint (s ∪ t)) :=
  (majority_congr (models_union root constraint s t)).mpr (majority_inter a b)

/-- A batch may handle several clauses in parallel. Each one comes from a
bounded block, certified against the previous context. -/
structure Move (root : Relation V) (constraint : I → Relation V) (allowed : Finset I) (cap : Nat)
    (before after : Finset I) : Prop where
  grows : before ⊆ after
  within : after ⊆ allowed
  covers : ∀ i ∈ after,i ∉ before → ∃ block : Finset I,i ∈ block ∧ block ⊆ after \ before ∧
    block.card ≤ cap ∧ MajorityClosed (Models root constraint (before ∪ block))

inductive Reach (root : Relation V) (constraint : I → Relation V) (allowed : Finset I) (cap : Nat) : Finset I → Prop
  | start : Reach root constraint allowed cap ∅
  | advance {before after} : Reach root constraint allowed cap before → Move root constraint allowed cap before after →
      Reach root constraint allowed cap after

def Terminal (root : Relation V) (constraint : I → Relation V) (allowed : Finset I) (cap : Nat) (done : Finset I) : Prop :=
  done ⊆ allowed ∧ MajorityClosed (Models root constraint done) ∧
  ∀ block : Finset I,block ⊆ allowed \ done → block.Nonempty → block.card ≤ cap →
    ¬ MajorityClosed (Models root constraint (done ∪ block))

/-- If other legal moves have already handled some members of a block,
only its remaining members are needed in the stronger context. -/
theorem trim_block {root : Relation V} {constraint : I → Relation V} {before stronger block : Finset I}
    (sub : before ⊆ stronger) (closed : MajorityClosed (Models root constraint stronger))
    (valid : MajorityClosed (Models root constraint (before ∪ block))) :
    MajorityClosed (Models root constraint (stronger ∪ (block \ stronger))) := by
  have e : stronger ∪ (block \ stronger) = stronger ∪ (before ∪ block) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    have keep : i ∈ before → i ∈ stronger := fun h => sub h
    tauto
  rw [e]
  exact closed_union closed valid

theorem move_subset_terminal {root : Relation V} {constraint : I → Relation V} {allowed before after done : Finset I}
    {cap : Nat} (m : Move root constraint allowed cap before after)
    (fixed : Terminal root constraint allowed cap done) (contained : before ⊆ done) : after ⊆ done := by
  intro i hi
  by_contra absent
  have unseen : i ∉ before := fun h => absent (contained h)
  obtain ⟨block,here,covered,small,legal⟩ := m.covers i hi unseen
  have fresh : block \ done ⊆ allowed \ done := by
    intro j hj
    obtain ⟨atBlock,notDone⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨m.within (Finset.mem_sdiff.mp (covered atBlock)).1,notDone⟩
  have nonempty : (block \ done).Nonempty := ⟨i,Finset.mem_sdiff.mpr ⟨here,absent⟩⟩
  have short : (block \ done).card ≤ cap := (Finset.card_le_card Finset.sdiff_subset).trans small
  exact fixed.2.2 _ fresh nonempty short (trim_block contained fixed.2.1 legal)

theorem reachable_subset_terminal {root : Relation V} {constraint : I → Relation V} {allowed seen done : Finset I}
    {cap : Nat} (trace : Reach root constraint allowed cap seen) (fixed : Terminal root constraint allowed cap done) : seen ⊆ done := by
  induction trace with
  | start => exact Finset.empty_subset _
  | advance _ move ih => exact move_subset_terminal move fixed ih

theorem terminal_unique {root : Relation V} {constraint : I → Relation V} {allowed left right : Finset I} {cap : Nat}
    (lr : Reach root constraint allowed cap left) (rr : Reach root constraint allowed cap right)
    (lf : Terminal root constraint allowed cap left) (rf : Terminal root constraint allowed cap right) : left = right :=
  Finset.Subset.antisymm (reachable_subset_terminal lr rf) (reachable_subset_terminal rr lf)

theorem strengthen_moves {root stronger : Relation V} {constraint : I → Relation V} {allowed before after : Finset I}
    {cap : Nat} (sub : ∀ a,stronger a → root a) (closed : MajorityClosed stronger)
    (m : Move root constraint allowed cap before after) : Move stronger constraint allowed cap before after := by
  refine ⟨m.grows,m.within,fun i hi absent => ?_⟩
  obtain ⟨block,hb,pending,size,legal⟩ := m.covers i hi absent
  refine ⟨block,hb,pending,size,?_⟩
  have eq (a : V → Bool) : Models stronger constraint (before ∪ block) a ↔ stronger a ∧ Models root constraint (before ∪ block) a :=
    ⟨fun ⟨h,all⟩ => ⟨h,sub a h,all⟩,fun ⟨h,_,all⟩ => ⟨h,all⟩⟩
  exact (majority_congr eq).mpr (majority_inter closed legal)

theorem strengthen_trace {root stronger : Relation V} {constraint : I → Relation V} {allowed done : Finset I}
    {cap : Nat} (sub : ∀ a,stronger a → root a) (closed : MajorityClosed stronger)
    (trace : Reach root constraint allowed cap done) : Reach stronger constraint allowed cap done := by
  induction trace with
  | start => exact .start
  | advance _ move ih => exact .advance ih (strengthen_moves sub closed move)

omit [DecidableEq I] in
private theorem restrict_models {root : Relation V} {constraint : I → Relation V} {before after : Finset I}
    (sub : before ⊆ after) {a : V → Bool} (h : Models root constraint after a) : Models root constraint before a :=
  ⟨h.1,fun c hc => h.2 c (sub hc)⟩

theorem move_closed {root : Relation V} {constraint : I → Relation V} {allowed before after : Finset I}
    {cap : Nat} (m : Move root constraint allowed cap before after)
    (previous : MajorityClosed (Models root constraint before)) : MajorityClosed (Models root constraint after) := by
  intro a b c ha hb hc
  have prior := previous a b c (restrict_models m.grows ha) (restrict_models m.grows hb) (restrict_models m.grows hc)
  refine ⟨prior.1,fun i hi => ?_⟩
  by_cases old : i ∈ before
  · exact prior.2 i old
  · obtain ⟨block,known,live,_,valid⟩ := m.covers i hi old
    have sub : before ∪ block ⊆ after := fun d hd => (Finset.mem_union.mp hd).elim
      (fun h => m.grows h) (fun h => (Finset.mem_sdiff.mp (live h)).1)
    exact (valid a b c (restrict_models sub ha) (restrict_models sub hb) (restrict_models sub hc)).2 i
      (Finset.mem_union_right _ known)

theorem reachable_closed {root : Relation V} {constraint : I → Relation V} {allowed done : Finset I} {cap : Nat}
    (initial : MajorityClosed root) (reach : Reach root constraint allowed cap done) :
    MajorityClosed (Models root constraint done) := by
  induction reach with
  | start => exact (majority_congr (by intro; simp [Models])).mpr initial
  | advance _ m ih => exact move_closed m ih

theorem reachable_within {root : Relation V} {constraint : I → Relation V} {allowed done : Finset I} {cap : Nat}
    (reach : Reach root constraint allowed cap done) : done ⊆ allowed := by
  cases reach with
  | start => exact Finset.empty_subset _
  | advance _ m => exact m.within

theorem union_move {root : Relation V} {constraint : I → Relation V} {allowed before after side : Finset I}
    {cap : Nat} (m : Move root constraint allowed cap before after) (also : side ⊆ allowed)
    (beforeClosed : MajorityClosed (Models root constraint before))
    (sideClosed : MajorityClosed (Models root constraint side)) :
    Move root constraint allowed cap (side ∪ before) (side ∪ after) := by
  refine ⟨?_,?_,fun i hi absent => ?_⟩
  · intro i hi
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp id (fun h => m.grows h))
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (fun h => also h) (fun h => m.within h)
  · have outsideSide : i ∉ side := fun h => absent (Finset.mem_union_left _ h)
    have outsideBefore : i ∉ before := fun h => absent (Finset.mem_union_right _ h)
    have insideAfter := (Finset.mem_union.mp hi).resolve_left outsideSide
    obtain ⟨block,hb,valid,size,closed⟩ := m.covers i insideAfter outsideBefore
    refine ⟨block \ (side ∪ before),Finset.mem_sdiff.mpr ⟨hb,absent⟩,?_,
      (Finset.card_le_card Finset.sdiff_subset).trans size,?_⟩
    · intro d hd
      obtain ⟨h,missing⟩ := Finset.mem_sdiff.mp hd
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp (valid h)).1,missing⟩
    · have sub : before ⊆ side ∪ before := fun j hj => Finset.mem_union_right _ hj
      exact trim_block sub (closed_union sideClosed beforeClosed) closed

/-- Replaying another trace after the first trace reaches their union.
Packets are trimmed rather than replayed unchanged. -/
theorem union_reachable {root : Relation V} {constraint : I → Relation V} {allowed left right : Finset I} {cap : Nat}
    (initial : MajorityClosed root) (a : Reach root constraint allowed cap left)
    (b : Reach root constraint allowed cap right) : Reach root constraint allowed cap (left ∪ right) := by
  induction b with
  | start => simpa only [Finset.union_empty] using a
  | advance trace m ih =>
    exact .advance ih (union_move m (reachable_within a) (reachable_closed initial trace) (reachable_closed initial a))

end CanonicalResidual.BoundedMajorityAbsorption
