import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosureSaturationBarrier
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge adjacent adjacent_iff)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15500
set_option maxHeartbeats 2600000

noncomputable section

def Agrees (s : Finset Nat) (p q : Nat → Color) : Prop := ∀ x ∈ s,p x = q x

/-- An extension system for partial proper three-colourings on at most ten vertices. -/
structure Strategy (g : ColourGraph) where
  position : Finset Nat → (Nat → Color) → Prop
  restrict {s t p} : s ⊆ t → position t p → position s p
  extend {s t p} : s ⊆ t → t.card ≤ 10 → position s p → ∃ q, position t q ∧ Agrees s q p
  separates {s p u v} : position s p → u ∈ s → v ∈ s → adjacent g u v = true → p u ≠ p v

def support (t : Test) : Finset Nat := {t.2.1,t.2.2}

theorem support_card (t : Test) : (support t).card ≤ 2 := Finset.card_le_two

private theorem support_fst (t : Test) : t.2.1 ∈ support t := by simp [support]
private theorem support_snd (t : Test) : t.2.2 ∈ support t := by simp [support]

private theorem support_subset {s : Finset Nat} (t : Test) (one : t.2.1 ∈ s) (two : t.2.2 ∈ s) :
    support t ⊆ s := Finset.insert_subset_iff.mpr ⟨one,Finset.singleton_subset_iff.mpr two⟩

@[simp] theorem support_other (t : Test) : support (other t) = support t := rfl

def readsTest (p : Nat → Color) (t : Test) : Prop :=
  if t.1 then p t.2.1 ≠ p t.2.2 else p t.2.1 = p t.2.2

theorem reads_other {p : Nat → Color} {t : Test} :
    readsTest p (other t) ↔ ¬ readsTest p t := by
  rcases t with ⟨kind,u,v⟩
  cases kind <;> simp [readsTest,other]

theorem reads_congr {p q : Nat → Color} {s : Finset Nat} (same : Agrees s p q)
    {t : Test} (within : support t ⊆ s) : readsTest p t ↔ readsTest q t := by
  unfold readsTest
  rw [same _ (within (support_fst t)),same _ (within (support_snd t))]

/-- Every extra edge is between two fixed vertices of distinct colours. -/
def ExtraEdges (g h : ColourGraph) (fixed : Finset Nat) (p : Nat → Color) : Prop :=
  ∀ u v, adjacent h u v = true →
    adjacent g u v = true ∨ (u ∈ fixed ∧ v ∈ fixed ∧ p u ≠ p v)

theorem extra_restrict {g h : ColourGraph} {s t : Finset Nat} {p q : Nat → Color}
    (extra : ExtraEdges g h s p) (sub : s ⊆ t) (same : Agrees s q p) : ExtraEdges g h t q := by
  intro u v edge
  rcases extra u v edge with before | ⟨uFixed,vFixed,apart⟩
  · exact .inl before
  · exact .inr ⟨sub uFixed,sub vFixed,fun eq => apart ((same _ uFixed).symm.trans (eq.trans (same _ vFixed)))⟩

theorem active_edge {g h : ColourGraph} (strategy : Strategy g) {fixed s : Finset Nat} {p q : Nat → Color}
    (extra : ExtraEdges g h fixed p) (position : strategy.position s q) (sub : fixed ⊆ s)
    (same : Agrees fixed q p) {u v : Nat} (hu : u ∈ s) (hv : v ∈ s)
    (edge : adjacent h u v = true) : q u ≠ q v := by
  rcases extra_restrict extra sub same u v edge with old | ⟨_,_,apart⟩
  · exact strategy.separates position hu hv old
  · exact apart

def Forces {g : ColourGraph} (strategy : Strategy g) (s : Finset Nat) (p : Nat → Color) (t : Test) : Prop :=
  ∀ q, strategy.position (s ∪ support t) q → Agrees s q p → readsTest q t

private def decode (n : Nat) : Test :=
  (n.unpair.1 != 0,n.unpair.2.unpair)

def model {g : ColourGraph} (strategy : Strategy g) (s : Finset Nat) (p : Nat → Color) (n : Nat) : Bool :=
  @decide (Forces strategy s p (decode n)) (Classical.propDecidable _)

private theorem decode_atom (t : Test) : decode (atomOf t) = t := by
  obtain ⟨k,a,b⟩ := t
  cases k <;> simp [decode,atomOf,atom,Nat.unpair_pair]

theorem model_true {g : ColourGraph} (strategy : Strategy g) (s : Finset Nat) (p : Nat → Color) (t : Test) :
    model strategy s p (atomOf t) = true ↔ Forces strategy s p t := by
  simp only [model,decide_eq_true_eq,decode_atom]

theorem model_pins_true {g : ColourGraph} {strategy : Strategy g} {s : Finset Nat} {p : Nat → Color}
    {t : Test} (within : support t ⊆ s) (holds : readsTest p t) :
    model strategy s p (atomOf t) = true := by
  apply (model_true _ _ _ _).mpr
  intro q _ same
  exact (reads_congr same within).mpr holds

theorem test_at_extension {g : ColourGraph} {strategy : Strategy g}
    {s u : Finset Nat} {p q : Nat → Color}
    (containsPins : s ⊆ u) (position : strategy.position u q) (same : Agrees s q p)
    {t : Test} (containsTest : support t ⊆ u) (value : model strategy s p (atomOf t) = true) :
    readsTest q t :=
  (model_true _ _ _ _).mp value q
    (strategy.restrict (Finset.union_subset containsPins containsTest) position) same

theorem lift_head {g : ColourGraph} (strategy : Strategy g) {fixed scope : Finset Nat} {p : Nat → Color}
    (budget : (fixed ∪ scope).card ≤ 10) {t : Test} (visible : support t ⊆ scope)
    (prove : ∀ q, strategy.position (fixed ∪ scope) q → Agrees fixed q p → readsTest q t) :
    model strategy fixed p (atomOf t) = true := by
  apply (model_true _ _ _ _).mpr
  intro q pos pins
  have sub : fixed ∪ support t ⊆ fixed ∪ scope := Finset.union_subset_union (fun _ a => a) visible
  obtain ⟨ext,live,same⟩ := strategy.extend sub budget pos
  have agreement : Agrees fixed ext p := fun x used => (same x (Finset.mem_union_left _ used)).trans (pins x used)
  exact (reads_congr same (Finset.subset_union_right)).mp (prove ext live agreement)

private theorem local_budget {fixed scope : Finset Nat} (n : fixed.card ≤ 6) (m : scope.card ≤ 4) :
    (fixed ∪ scope).card ≤ 10 := (Finset.card_union_le _ _).trans (by omega)

private theorem self_diff_false {g : ColourGraph} {strategy : Strategy g}
    {fixed : Finset Nat} {p : Nat → Color} (budget : fixed.card ≤ 6) (pos : strategy.position fixed p)
    (u : Nat) : model strategy fixed p (atom true u u) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let t : Test := (true,(u,u))
  obtain ⟨q,live,same⟩ := strategy.extend (Finset.subset_union_left : fixed ⊆ fixed ∪ support t)
    (local_budget budget ((support_card t).trans (by decide))) pos
  exact (test_at_extension Finset.subset_union_left live same Finset.subset_union_right (t := t) yes) rfl

private theorem two_colour_neighbours (a b c center : Color)
    (ab : a ≠ b) (bc : b ≠ c) (ca : center ≠ a) (cb : center ≠ b) (cc : center ≠ c) : a = c := by
  by_contra ac
  have impossible (a b c d : Fin 3) : a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c → False := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  exact impossible _ _ _ _ ab bc ac ca cb cc

attribute [local irreducible] model

theorem local_board_model {g h : ColourGraph} (strategy : Strategy g) {fixed : Finset Nat}
    (budget : fixed.card ≤ 6) {p : Nat → Color} (pos : strategy.position fixed p)
    (extra : ExtraEdges g h fixed p) : (board h).eval (model strategy fixed p) = true := by
  let m := model strategy fixed p
  have modelAtom (kind : Bool) (u v : Nat) (s : Finset Nat) (size : s.card ≤ 4)
      (uIn : u ∈ s) (vIn : v ∈ s)
      (derive : ∀ q, strategy.position (fixed ∪ s) q → Agrees fixed q p →
        readsTest q (kind,(u,v))) : m (atom kind u v) = true :=
    lift_head strategy (fixed := fixed) (scope := s) (p := p) (t := (kind,(u,v)))
      (local_budget budget size) (support_subset _ uIn vIn) derive
  have useAtom (kind : Bool) (u v : Nat) (s : Finset Nat) {q : Nat → Color}
      (position : strategy.position (fixed ∪ s) q) (same : Agrees fixed q p)
      (uIn : u ∈ s) (vIn : v ∈ s) (holds : m (atom kind u v) = true) :
      readsTest q (kind,(u,v)) :=
    test_at_extension (t := (kind,(u,v))) Finset.subset_union_left position same
      (support_subset _ (Finset.mem_union_right fixed uIn) (Finset.mem_union_right fixed vIn))
      holds
  have Adj (s : Finset Nat) {q : Nat → Color} (fit : strategy.position (fixed ∪ s) q)
      (same : Agrees fixed q p) {u v : Nat} (hu : u ∈ s) (hv : v ∈ s)
      (link : adjacent h u v = true) : q u ≠ q v :=
    active_edge strategy extra fit Finset.subset_union_left same
      (Finset.mem_union_right _ hu) (Finset.mem_union_right _ hv) link
  apply (board_exact h m).mpr
  intro r listed prem
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter] at listed
  rcases listed with ⟨u,_,record⟩ | ⟨⟨u,v⟩,edge,record⟩ | ⟨⟨u,v⟩,_,record⟩ |
    ⟨⟨u,v,w⟩,_,record⟩ | ⟨⟨u,v,w⟩,⟨_,star⟩,rfl⟩
  · simp only [factsAt,List.mem_cons,List.not_mem_nil,or_false] at record
    rcases record with rfl | rfl
    · exact modelAtom false u u {u} (by simp) (by simp) (by simp) (fun _ _ _ => rfl)
    · have live := prem _ List.mem_cons_self
      change model strategy fixed p (atom true u u) = true at live
      rw [self_diff_false budget pos u] at live
      cases live
  · have forward : adjacent h u v = true := adjacent_iff.mpr (.inl edge)
    have val := modelAtom true u v {u,v} ((Finset.card_le_two).trans (by decide))
      (by simp) (by simp) (fun _ fit same => Adj _ fit same (by simp) (by simp) forward)
    have reversed := modelAtom true v u {u,v} ((Finset.card_le_two).trans (by decide))
      (by simp) (by simp) (fun _ fit same => (Adj _ fit same (by simp) (by simp) forward).symm)
    simp only [across,List.mem_cons,List.not_mem_nil,or_false] at record
    rcases record with rfl | rfl <;> assumption
  · simp only [symmetric,List.mem_cons,List.not_mem_nil,or_false] at record
    rcases record with rfl | rfl
    · exact modelAtom false v u {u,v} ((Finset.card_le_two).trans (by decide)) (by simp) (by simp)
        (fun _ fit same => (useAtom false u v _ fit same (by simp) (by simp) (prem _ List.mem_cons_self)).symm)
    · exact modelAtom true v u {u,v} ((Finset.card_le_two).trans (by decide)) (by simp) (by simp)
        (fun _ fit same => (useAtom true u v _ fit same (by simp) (by simp) (prem _ List.mem_cons_self)).symm)
  · let s : Finset Nat := {u,v,w}
    have uIn : u ∈ s := by simp [s]
    have vIn : v ∈ s := by simp [s]
    have wIn : w ∈ s := by simp [s]
    have size : s.card ≤ 4 := Finset.card_le_three.trans (by decide)
    simp only [tripleRules,List.mem_cons,List.not_mem_nil,or_false] at record
    rcases record with rfl | rfl
    · exact modelAtom false u w s size uIn wIn (fun _ fit same =>
        (useAtom false u v s fit same uIn vIn (prem _ List.mem_cons_self)).trans
          (useAtom false v w s fit same vIn wIn (prem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact modelAtom true u w s size uIn wIn (fun _ fit same equal =>
        (useAtom true v w s fit same vIn wIn (prem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          ((useAtom false u v s fit same uIn vIn (prem _ List.mem_cons_self)).symm.trans equal))
  · obtain ⟨center,_,cu,cv,cw⟩ := has_star_exact.mp star
    let s : Finset Nat := {u,v,w,center}
    have uIn : u ∈ s := by simp [s]
    have vIn : v ∈ s := by simp [s]
    have wIn : w ∈ s := by simp [s]
    have cIn : center ∈ s := by simp [s]
    exact modelAtom false u w s Finset.card_le_four uIn wIn (fun _ fit same =>
      two_colour_neighbours _ _ _ _
        (useAtom true u v s fit same uIn vIn (prem _ List.mem_cons_self))
        (useAtom true v w s fit same vIn wIn (prem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (Adj s fit same cIn uIn cu) (Adj s fit same cIn vIn cv) (Adj s fit same cIn wIn cw))

end

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions
