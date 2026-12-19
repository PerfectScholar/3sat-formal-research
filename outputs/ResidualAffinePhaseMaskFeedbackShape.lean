import ResidualAffinePhaseMaskMinimumClause
import ResidualAffinePhaseMaskPairClosureScope

/-! Track shortening by ordered subclauses and the provenance of emitted equations. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open PairHalf
open SharedXORFactors

def mass (f : CNF Nat) : Nat := (f.map fun r => r.length + 1).sum

theorem mass_cons (r : Row) (f : CNF Nat) : mass (r :: f) = r.length + 1 + mass f := rfl

/-- Each retained clause is an ordered sublist of its source clause. -/
inductive Narrows : CNF Nat → CNF Nat → Prop
  | nil : Narrows [] []
  | drop {f g : CNF Nat} (r : Row) : Narrows f g → Narrows f (r :: g)
  | keep {f g : CNF Nat} {r s : Row} : r.Sublist s → Narrows f g → Narrows (r :: f) (s :: g)

theorem Narrows.of_sublist {f g : CNF Nat} (sub : f.Sublist g) : Narrows f g := by
  induction sub with
  | slnil => exact .nil
  | cons s _ ih => exact .drop s ih
  | cons_cons s _ ih => exact .keep (.refl s) ih

theorem Narrows.trans {f g h : CNF Nat} (first : Narrows f g) (second : Narrows g h) : Narrows f h := by
  induction second generalizing f with
  | nil => cases first; exact .nil
  | drop r _ ih => exact .drop r (ih first)
  | keep sub _ ih =>
    cases first with
    | drop _ discarded => exact .drop _ (ih discarded)
    | keep cut tail => exact .keep (cut.trans sub) (ih tail)

theorem Narrows.mass_le {f g : CNF Nat} (sub : Narrows f g) : mass f ≤ mass g := by
  induction sub with
  | nil => exact le_rfl
  | drop r _ ih => rw [mass_cons]; omega
  | keep row _ ih =>
    rw [mass_cons,mass_cons]
    have short := row.length_le
    omega

theorem Narrows.eq_of_mass {f g : CNF Nat} (sub : Narrows f g) (equal : mass f = mass g) : f = g := by
  induction sub with
  | nil => rfl
  | drop r sub _ =>
    have short := sub.mass_le
    rw [mass_cons] at equal
    omega
  | keep row _ ih =>
    have short := row.length_le
    have tail := Narrows.mass_le ‹Narrows _ _›
    rw [mass_cons,mass_cons] at equal
    rw [row.eq_of_length (by omega),ih (by omega)]

theorem Narrows.count_le {f g : CNF Nat} (sub : Narrows f g) : f.length ≤ g.length := by
  induction sub with
  | nil => exact le_rfl
  | drop _ _ ih => exact ih.trans (Nat.le_succ _)
  | keep _ _ ih => exact Nat.succ_le_succ ih

theorem Narrows.literals {f g : CNF Nat} (sub : Narrows f g) : f.flatMap id ⊆ g.flatMap id := by
  induction sub with
  | nil => exact fun _ h => h
  | drop _ _ ih => exact fun _ h => List.mem_append_right _ (ih h)
  | keep row _ ih =>
    intro l used
    rcases List.mem_append.mp used with first | tail
    · exact List.mem_append_left _ (row.subset first)
    · exact List.mem_append_right _ (ih tail)

theorem normalize_narrows (q : Query) : Narrows (MinimumClause.normalize q).2 q.2 := by
  let b := SharedAffineDenialReplay.build (SeedBinary.extend q)
  have go (f : CNF Nat) : Narrows (MinimumClause.body (b,f)) f := by
    induction f with
    | nil => exact .nil
    | cons r rs ih =>
      cases h : MinimumClause.trim (b,r) with
      | none => simpa [MinimumClause.body,h] using Narrows.drop r ih
      | some s => simpa [MinimumClause.body,h] using Narrows.keep (MinimumClause.trim_sublist h) ih
  exact go q.2

def MinimalBody (q : Query) : Prop := ∀ r ∈ q.2,
  (∃ a : Assignment, q.1.Holds a ∧ r.eval a = false) ∧
  ∀ s : Row, (∀ a : Assignment, q.1.Holds a → s.eval a = r.eval a) → r.length ≤ s.length

theorem normalize_minimal (q : Query) : MinimalBody (MinimumClause.normalize q) := by
  let F := SeedBinary.extend q
  let b := SharedAffineDenialReplay.build F
  intro r used
  obtain ⟨source,listed,hit⟩ := List.mem_filterMap.mp used
  change MinimumClause.trim (SharedAffineDenialReplay.build F,source) = some r at hit
  have cover : SharedAffineDenialReplay.Covers F source := fun _ => SeedBinary.ordinary_named listed
  have same (a : Assignment) (ha : F.Holds a) : r.eval a = source.eval a := by
    have law := MinimumClause.trim_exact cover ha
    rw [hit] at law
    exact law
  refine ⟨?_,fun s law => MinimumClause.trim_minimum cover hit ?_⟩
  · by_contra missing
    have taut (a : Assignment) (h : F.Holds a) : source.eval a = true := by
      rw [← same a h]
      cases hr : r.eval a
      · exact (missing ⟨a,(SeedBinary.extend_holds q a).mp h,hr⟩).elim
      · rfl
    have none := (MinimumClause.trim_none_iff cover).mpr taut
    rw [none] at hit
    cases hit
  · exact fun a ha => (law a ((SeedBinary.extend_holds q a).mp ha)).trans (same a ha)

theorem minimal_fixed {q : Query} (minimal : MinimalBody q) : MinimumClause.normalize q = q := by
  let F := SeedBinary.extend q
  let b := SharedAffineDenialReplay.build F
  have each (r : Row) (used : r ∈ q.2) : MinimumClause.trim (b,r) = some r := by
    obtain ⟨⟨a,ha,off⟩,minimum⟩ := minimal r used
    have cover : SharedAffineDenialReplay.Covers F r := fun _ => SeedBinary.ordinary_named used
    cases hit : MinimumClause.trim (b,r) with
    | none =>
      have on := (MinimumClause.trim_none_iff cover).mp hit a ((SeedBinary.extend_holds q a).mpr ha)
      rw [off] at on
      cases on
    | some s =>
      have sub := MinimumClause.trim_sublist hit
      have bound := minimum s (fun a model => by
        have law := MinimumClause.trim_exact cover ((SeedBinary.extend_holds q a).mpr model)
        rw [show MinimumClause.trim (SharedAffineDenialReplay.build F,r) = some s from hit] at law
        exact law)
      rw [sub.eq_of_length (Nat.le_antisymm sub.length_le bound)]
  have retained (f : CNF Nat) (within : f ⊆ q.2) : MinimumClause.body (b,f) = f := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      have h := each r (within List.mem_cons_self)
      have tail := ih (fun _ hc => within (List.mem_cons_of_mem _ hc))
      simpa only [MinimumClause.body,List.filterMap_cons,h] using congrArg (List.cons r) tail
  exact Prod.ext rfl (retained q.2 (fun _ h => h))

theorem normalize_idempotent (q : Query) : MinimumClause.normalize (MinimumClause.normalize q) =
    MinimumClause.normalize q := minimal_fixed (normalize_minimal q)

theorem convert_sublist (o : ImplicationAbsorption.Oracle) (f : CNF Nat) :
    (ImplicationAbsorption.convert (o,f)).2.Sublist f := by
  simp only [ImplicationAbsorption.convert,RankOneClosure.pending,ImplicationAbsorption.tag,List.filter_map,List.map_map]
  change ((f.filter fun c => (ImplicationAbsorption.mark o c).isNone).map id).Sublist f
  rw [List.map_id]
  exact List.filter_sublist

theorem compress_narrows (q : Query) : Narrows (ImplicationAbsorption.compress q).2 q.2 :=
  .of_sublist (convert_sublist _ _)

theorem compress_total (q : Query) :
    (ImplicationAbsorption.compress q).1.length + (ImplicationAbsorption.compress q).2.length =
      q.1.length + q.2.length := by
  have split (ts : List (Row × Option Eqn)) :
      (RankOneClosure.extracted ts).length + (RankOneClosure.pending ts).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons head rest ih =>
      obtain ⟨c,mark⟩ := head
      cases mark <;> simp [RankOneClosure.extracted,RankOneClosure.pending] at ih ⊢ <;> omega
  let ts := ImplicationAbsorption.tag (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build
    (ImplicationAbsorption.frame q),q.2)
  have count := split ts
  rw [show ts.length = q.2.length by simp [ts,ImplicationAbsorption.tag]] at count
  change (RankOneClosure.extracted ts ++ q.1).length + (RankOneClosure.pending ts).length = _
  rw [List.length_append]
  omega

theorem compress_eq_of_body {q : Query} (eq : (ImplicationAbsorption.compress q).2 = q.2) :
    ImplicationAbsorption.compress q = q := by
  have count := compress_total q
  rw [eq] at count
  let body := ImplicationAbsorption.convert (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build
    (ImplicationAbsorption.frame q),q.2)
  change (body.1 ++ q.1).length + q.2.length = _ at count
  rw [List.length_append] at count
  have empty : body.1 = [] := List.length_eq_zero_iff.mp (by omega)
  exact Prod.ext (by change body.1 ++ q.1 = q.1; simp [empty]) eq

theorem pool_mono_literals {f g : CNF Nat} (sub : f.flatMap id ⊆ g.flatMap id) :
    Saturation.pool f ⊆ Saturation.pool g := by
  intro e found
  rcases List.mem_append.mp found with single | link
  · apply List.mem_append_left
    simp only [RankOneClosure.pool,AffineUnitPropagation.available,List.mem_cons] at single ⊢
    rcases single with he | he | later
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · obtain ⟨l,used,rfl⟩ := List.mem_map.mp later
      exact Or.inr (Or.inr (List.mem_map_of_mem (sub used)))
  · obtain ⟨l,hl,rest⟩ := List.mem_flatMap.mp link
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,sub hl,List.mem_map_of_mem (sub hr)⟩)

private theorem pin_mem {f : CNF Nat} {r : Row} (used : r ∈ f) {l : Literal Nat} (inRow : l ∈ r) :
    AffineClauseLearning.pin l ∈ Saturation.pool f := by
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨r,used,inRow⟩))))

private theorem link_eq (l r : Literal Nat) :
    AffineUnion.link (l.negate,r) = Saturation.linkRow (l,r) := by
  obtain ⟨_,b⟩ := l
  obtain ⟨_,c⟩ := r
  cases b <;> cases c <;> rfl

theorem mark_scope {o : ImplicationAbsorption.Oracle} {f : CNF Nat} {r : Row} {e : Eqn}
    (used : r ∈ f) (hit : ImplicationAbsorption.mark o r = some e) : e ∈ Saturation.pool f := by
  rcases r with _ | ⟨l,_ | ⟨r,_ | ⟨_,_⟩⟩⟩
  · cases hit
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · cases hit
    exact pin_mem used (by simp)
  · change ImplicationAbsorption.markTwo o l r = some e at hit
    unfold ImplicationAbsorption.markTwo at hit
    split at hit
    · cases hit
      exact pin_mem used (by simp)
    · split at hit
      · cases hit
        exact pin_mem used (by simp)
      · split at hit
        · cases hit
          rw [link_eq]
          have left : l ∈ f.flatMap id := List.mem_flatMap.mpr ⟨[l,r],used,by simp⟩
          have right : r ∈ f.flatMap id := List.mem_flatMap.mpr ⟨[l,r],used,by simp⟩
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,left,List.mem_map_of_mem right⟩)
        · cases hit
  · cases hit

theorem compress_scope (q : Query) : (ImplicationAbsorption.compress q).1 ⊆ q.1 ++ Saturation.pool q.2 := by
  intro e he
  rcases List.mem_append.mp he with new | old
  · obtain ⟨r,used,hit⟩ := ImplicationAbsorption.convert_equation.mp new
    exact List.mem_append_right _ (mark_scope used hit)
  · exact List.mem_append_left _ old

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback
