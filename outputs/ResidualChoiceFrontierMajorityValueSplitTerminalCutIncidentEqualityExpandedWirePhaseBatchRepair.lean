import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseBatchNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsSingleAttachment

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch

open SignedSharing (Source)
open Merge (Edges)
open Ports (Ends)

namespace Repair

abbrev Scope := Ends × Ports.Names

def scopes (q : Query) (seed : Edges) : List Scope :=
  seed.map fun p => (p,Ports.Bundle.gathered q p)

def exposed (ns : Ports.Names) (g : Edges) (c : Ports.Names) (x : Nat) : Bool :=
  ns.any fun y => !(c.contains y) && Merge.connected g x y

def generates (ns : Ports.Names) (g : Edges) (e : Ends) (s : Scope) : Bool :=
  (e.2 == s.1.1) && s.2.contains e.1 && exposed ns g s.2 e.1

def advance (q : Query) (seed : Edges) (g : Edges) : Edges :=
  (Ports.BoundedFree.portPairs q).filter
    (fun e => seed.contains e || g.contains e || (scopes q seed).any (generates (Ports.Closure.keys q) g e))

def closure (q : Query) (seed : Edges) : Edges :=
  (advance q seed)^[(Ports.BoundedFree.portPairs q).length] []

theorem generates_exact {ns : Ports.Names} {g : Edges} {e : Ends} {s : Scope} :
    generates ns g e s = true ↔ e.2 = s.1.1 ∧ e.1 ∈ s.2 ∧
      ∃ y ∈ ns, y ∉ s.2 ∧ Merge.Walk g e.1 y := by
  simp only [generates,exposed,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Merge.connected_exact,and_assoc]

private def InPool (q : Query) (g : Edges) : Prop :=
  ∃ keep, g = (Ports.BoundedFree.portPairs q).filter keep

theorem advance_sublist (q : Query) (seed g : Edges) :
    (advance q seed g).Sublist (Ports.BoundedFree.portPairs q) := List.filter_sublist

private theorem advance_inPool (q : Query) (seed g : Edges) : InPool q (advance q seed g) := ⟨_,rfl⟩

private theorem same_of_members {q : Query} {a b : Edges} (ha : InPool q a) (hb : InPool q b)
    (same : ∀ e,e ∈ a ↔ e ∈ b) : a = b := by
  obtain ⟨l,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hb
  apply List.filter_congr
  intro e used
  exact Bool.eq_iff_iff.mpr (by simpa only [List.mem_filter,used,true_and] using same e)

private theorem advance_strict {q : Query} {seed g : Edges} (within : InPool q g)
    (changed : advance q seed g ≠ g) : g.length < (advance q seed g).length := by
  classical
  have sub : g ⊆ advance q seed g := by
    intro e eUse
    obtain ⟨keep,eq⟩ := within
    have h := List.mem_filter.mp (eq ▸ eUse)
    exact List.mem_filter.mpr ⟨h.1,by
      rw [Bool.or_eq_true,Bool.or_eq_true]
      exact .inl (.inr (List.contains_iff_mem.mpr eUse))⟩
  have larger : g.toFinset ⊆ (advance q seed g).toFinset := by
    intro e h
    exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
  have diff : g.toFinset ≠ (advance q seed g).toFinset := by
    intro same
    apply changed (same_of_members (advance_inPool ..) within _)
    intro e
    rw [← List.mem_toFinset,← List.mem_toFinset,same]
  have noDup : (Ports.BoundedFree.portPairs q).Nodup :=
    (List.nodup_dedup _).product (List.nodup_dedup _)
  have before : g.Nodup := by
    obtain ⟨keep,rfl⟩ := within
    exact noDup.filter _
  have after := (advance_sublist q seed g).nodup noDup
  have growth := Finset.card_lt_card (ssubset_of_subset_of_ne larger diff)
  rwa [List.toFinset_card_of_nodup before,List.toFinset_card_of_nodup after] at growth

private theorem fixed_in (q : Query) (seed g : Edges) (n : Nat) (within : InPool q g)
    (budget : (Ports.BoundedFree.portPairs q).length ≤ g.length+n) :
    advance q seed ((advance q seed)^[n] g) = (advance q seed)^[n] g := by
  induction n generalizing g with
  | zero =>
    change advance q seed g = g
    by_contra changed
    have grown := advance_strict within changed
    have upper := (advance_sublist q seed g).length_le
    omega
  | succ n ih =>
    by_cases stable : advance q seed g = g
    · rw [Function.iterate_fixed stable,stable]
    · rw [Function.iterate_succ_apply]
      exact ih _ (advance_inPool ..) (by have grown := advance_strict within stable; omega)

theorem closure_fixed (q : Query) (seed : Edges) :
    advance q seed (closure q seed) = closure q seed :=
  fixed_in q seed [] _ ⟨fun _ => false,by simp⟩ (by simp)

theorem closure_seed {q : Query} {seed : Edges} (inPool : seed ⊆ Ports.BoundedFree.portPairs q) :
    seed ⊆ closure q seed := by
  intro e he
  rw [← closure_fixed q seed]
  exact List.mem_filter.mpr ⟨inPool he,by rw [Bool.or_eq_true,Bool.or_eq_true,List.contains_iff_mem]; exact .inl (.inl he)⟩

theorem crossing_forces {q : Query} {p : Ends} {c : Ports.Names} {g : Edges}
    (sound : ∀ a, Source q.1 a → Anchors.Respect g a)
    (boundary : ∀ a, Source q.1 a → a p.1 = a p.2)
    (closed : Ports.Closed q.1 p c) {x y : Nat} (inside : x ∈ c) (outside : y ∉ c)
    (walk : Merge.Walk g x y) (a : Nat → Bool) (model : Source q.1 a) : a x = a p.1 := by
  let b (v : Nat) := if v ∈ c then a p.1 else a v
  have bModel : Source q.1 b := Ports.SingleAttachment.paint_source closed (boundary a model)
    (fun r h => model r (List.mem_filter.mp h).1)
  have crossing : b x = b y := Anchors.path_equal (sound b bModel) walk
  have agree : a p.1 = a y := by simpa [b,inside,outside] using crossing
  exact (Anchors.path_equal (sound a model) walk).trans agree.symm

theorem advance_sound {q : Query} {seed g : Edges}
    (seedSound : ∀ a, Source q.1 a → Anchors.Respect seed a)
    (sound : ∀ a, Source q.1 a → Anchors.Respect g a) :
    ∀ a, Source q.1 a → Anchors.Respect (advance q seed g) a := by
  intro a model e he
  obtain ⟨_,fire⟩ := List.mem_filter.mp he
  rw [Bool.or_eq_true] at fire
  rcases fire with prior | fresh
  · rw [Bool.or_eq_true] at prior
    rcases prior with h | h
    · exact seedSound a model e (List.contains_iff_mem.mp h)
    · exact sound a model e (List.contains_iff_mem.mp h)
  · obtain ⟨s,hs,gen⟩ := List.any_eq_true.mp fresh
    obtain ⟨p,ps,rfl⟩ := List.mem_map.mp hs
    obtain ⟨anchor,inside,y,_,outside,walk⟩ := generates_exact.mp gen
    have closed := ((Ports.checkRegion_exact ..).mp (Ports.Bundle.gathered_check q p)).2.2.2.2
    rw [anchor]
    exact crossing_forces sound (fun b works => seedSound b works p ps) closed inside outside walk a model

theorem closure_sound {q : Query} {seed : Edges}
    (seedSound : ∀ a, Source q.1 a → Anchors.Respect seed a) :
    ∀ a, Source q.1 a → Anchors.Respect (closure q seed) a := by
  have each (n : Nat) : ∀ a, Source q.1 a → Anchors.Respect ((advance q seed)^[n] []) a := by
    induction n with
    | zero => exact fun _ _ _ h => (List.not_mem_nil h).elim
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_sound seedSound ih
  exact each _

theorem closure_exposed {q : Query} {seed : Edges} {p : Ends}
    (seeded : p ∈ seed) (left : p.1 ∈ Ports.Closure.keys q)
    {x y : Nat} (inside : x ∈ Ports.Bundle.gathered q p) (keyX : x ∈ Ports.Closure.keys q)
    (outside : y ∉ Ports.Bundle.gathered q p) (keyY : y ∈ Ports.Closure.keys q)
    (same : Batch.representative (closure q seed) x = Batch.representative (closure q seed) y) :
    Batch.representative (closure q seed) x = Batch.representative (closure q seed) p.1 := by
  have pair : (x,p.1) ∈ Ports.BoundedFree.portPairs q := Ports.BoundedFree.portPairs_exact.mpr ⟨keyX,left⟩
  have actual : (p,Ports.Bundle.gathered q p) ∈ scopes q seed := List.mem_map_of_mem seeded
  have fires : generates (Ports.Closure.keys q) (closure q seed) (x,p.1)
      (p,Ports.Bundle.gathered q p) = true :=
    generates_exact.mpr ⟨rfl,inside,y,keyY,outside,(Batch.representative_exact ..).mp same⟩
  have completed : (x,p.1) ∈ closure q seed := by
    rw [← closure_fixed q seed]
    exact List.mem_filter.mpr ⟨pair,by rw [Bool.or_eq_true]; exact .inr (List.any_eq_true.mpr ⟨_,actual,fires⟩)⟩
  exact (Batch.representative_exact ..).mpr (Relation.ReflTransGen.single (.inl completed))

def quotient (limit : Nat) (q : Query) : Query := Batch.renameQuery q (Batch.aliases (closure q (edges limit q)))

theorem quotient_pinned (limit : Nat) (q : Query) : Pinned (quotient limit q) ↔ Pinned q :=
  rename_pinned q _ (closure_sound (fun _ model => edges_sound model))

def reduce (limit : Nat) (q : Query) : Query := Ports.SingleAttachment.reduce (quotient limit q)

theorem reduce_pinned (limit : Nat) (q : Query) : Pinned (reduce limit q) ↔ Pinned q :=
  (Ports.SingleAttachment.reduce_pinned _).trans (quotient_pinned ..)

end Repair
end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch
