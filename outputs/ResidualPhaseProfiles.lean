import ResidualConsequenceClosure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A projection with independent factors depends on the local patterns present in each type. -/
namespace CanonicalResidual.PhaseProfiles

open Cslib.Logic.PL
open scoped BigOperators

def Models {I T P J : Type} (kind : I → T) (accept : T → P → (J → Bool) → Prop)
    (a : I × J → Bool) : Prop :=
  ∃ p, ∀ i, accept (kind i) p (fun j => a (i,j))

def ClosedAt {X : Type} (w : Nat) (relation : (X → Bool) → Prop) (a : X → Bool) : Prop :=
  ∀ test : Finset X, test.card ≤ w → ∃ b, relation b ∧ ∀ x ∈ test, b x = a x

def PatternCoverage {I K T J : Type} (source : I → T) (target : K → T)
    (a : I × J → Bool) (b : K × J → Bool) : Prop :=
  ∀ i, ∃ k, target k = source i ∧ ∀ j, b (k,j) = a (i,j)

theorem models_of_coverage {I K T P J : Type} {source : I → T} {target : K → T}
    {accept : T → P → (J → Bool) → Prop} {a : I × J → Bool} {b : K × J → Bool}
    (covered : PatternCoverage source target a b) :
    Models target accept b → Models source accept a := by
  rintro ⟨p,model⟩
  refine ⟨p,fun i => ?_⟩
  obtain ⟨k,kind,bits⟩ := covered i
  have same : (fun j => b (k,j)) = (fun j => a (i,j)) := funext bits
  exact same ▸ kind ▸ model k

/-- A test on several equal local patterns may test their common representative once. -/
theorem closed_of_coverage {I K T P J : Type} {source : I → T} {target : K → T}
    {accept : T → P → (J → Bool) → Prop} {a : I × J → Bool} {b : K × J → Bool}
    (covered : PatternCoverage source target a b) (w : Nat) :
    ClosedAt w (Models target accept) b → ClosedAt w (Models source accept) a := by
  classical
  choose matchBlock matchesKind matchesLocal using covered
  intro closed test size
  let point (x : I × J) : K × J := (matchBlock x.1,x.2)
  obtain ⟨model,valid,agrees⟩ := closed (test.image point) (Finset.card_image_le.trans size)
  refine ⟨model ∘ point,models_of_coverage (fun i => ⟨matchBlock i,matchesKind i,fun _ => rfl⟩) valid,?_⟩
  intro x hx
  exact (agrees (point x) (Finset.mem_image_of_mem point hx)).trans (matchesLocal x.1 x.2)

theorem bad_of_matching_patterns {I K T P J : Type} {source : I → T} {target : K → T}
    {accept : T → P → (J → Bool) → Prop} {a : I × J → Bool} {b : K × J → Bool}
    (rs : PatternCoverage source target a b) (sr : PatternCoverage target source b a) (w : Nat) :
    (ClosedAt w (Models source accept) a ∧ ¬ Models source accept a) ↔
      (ClosedAt w (Models target accept) b ∧ ¬ Models target accept b) :=
  ⟨fun h => ⟨closed_of_coverage sr w h.1,fun model => h.2 (models_of_coverage rs model)⟩,
    fun h => ⟨closed_of_coverage rs w h.1,fun model => h.2 (models_of_coverage sr model)⟩⟩

theorem exact_width_iff_closed {X : Type} [Fintype X] (w : Nat) (relation : (X → Bool) → Prop) :
    (∃ g : CNF X, (∀ r ∈ g, r.length ≤ w) ∧ ∀ a, g.eval a = true ↔ relation a) ↔
      ∀ a, ClosedAt w relation a → relation a := by
  classical
  constructor
  · rintro ⟨g,wide,exactForm⟩ a closed
    apply (exactForm a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    let test := (r.map Prod.fst).toFinset
    have small : test.card ≤ w := (List.toFinset_card_le _).trans (by simpa using wide r hr)
    obtain ⟨b,model,agrees⟩ := closed test small
    have row := (CNF.eval_eq_true_iff ..).mp ((exactForm b).mpr model) r hr
    obtain ⟨l,hl,hlb⟩ := (Clause.eval_eq_true_iff ..).mp row
    have seen : l.1 ∈ test := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    have hit : a l.1 = l.2 := (agrees _ seen).symm.trans hlb
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,hit⟩
  · intro force
    let alphabet : List (Literal X) := (Finset.univ : Finset (Literal X)).toList
    let g : CNF X := (ConsequenceClosure.shortWords alphabet w).filter
      fun r => decide (∀ b, relation b → r.eval b = true)
    refine ⟨g,fun r hr => (ConsequenceClosure.mem_shortWords.mp (List.mem_filter.mp hr).1).1,fun a => ?_⟩
    constructor
    · intro model
      apply force a
      intro test small
      by_contra none
      let r : Clause X := test.toList.map fun x => (x,!a x)
      have candidate : r ∈ ConsequenceClosure.shortWords alphabet w :=
        ConsequenceClosure.mem_shortWords.mpr ⟨by simpa [r] using small,fun _ _ => by simp [alphabet]⟩
      have entailed (b : X → Bool) (allowed : relation b) : r.eval b = true := by
        by_contra misses
        apply none
        refine ⟨b,allowed,fun x hx => ?_⟩
        have entry : (x,!a x) ∈ r := List.mem_map_of_mem (Finset.mem_toList.mpr hx)
        cases ha : a x <;> cases hb : b x <;> try rfl
        all_goals exact (misses ((Clause.eval_eq_true_iff ..).mpr ⟨(x,!a x),entry,by simp [ha,hb]⟩)).elim
      have member : r ∈ g := List.mem_filter.mpr ⟨candidate,decide_eq_true entailed⟩
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp model r member)
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
      cases hx : a x <;> simp [hx] at truth
    · intro allowed
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact of_decide_eq_true (List.mem_filter.mp hr).2 a allowed

section Truncation

variable {I K T V : Type} [Fintype I] [Fintype K] [DecidableEq T]

def typeBlocks {A : Type} [Fintype A] (kind : A → T) (t : T) : Finset A :=
  Finset.univ.filter fun i => kind i = t

theorem mem_typeBlocks {A : Type} [Fintype A] {kind : A → T} {t : T} {i : A} :
    i ∈ typeBlocks kind t ↔ kind i = t := by simp [typeBlocks]

omit [Fintype I] in
theorem place_patterns (source : I → T) (target : K → T) (a : I → V)
    (values : T → Finset V) (offered : ∀ t v, v ∈ values t → ∃ i, source i = t ∧ a i = v)
    (counts : ∀ t, (values t).card ≤ (typeBlocks target t).card)
    (targetUsed : ∀ k, ∃ i, source i = target k) :
    ∃ b : K → V, (∀ t v, v ∈ values t → ∃ k, target k = t ∧ b k = v) ∧
      (∀ k, ∃ i, source i = target k ∧ a i = b k) := by
  classical
  have embed (t : T) : Nonempty (↥(values t) ↪ ↥(typeBlocks target t)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe] using counts t
  let place (t : T) : ↥(values t) ↪ ↥(typeBlocks target t) := (embed t).some
  choose copy copyKind using targetUsed
  let onType (t : T) (k : ↥(typeBlocks target t)) : V :=
    if h : ∃ v : ↥(values t), place t v = k then h.choose.1 else a (copy k.1)
  let b (k : K) := onType (target k) ⟨k,mem_typeBlocks.mpr rfl⟩
  have reads (t : T) (v : ↥(values t)) : b (place t v).1 = v.1 := by
    have eq : target (place t v).1 = t := mem_typeBlocks.mp (place t v).2
    have atType (s : T) (k : K) (same : target k = s) :
        b k = onType s ⟨k,mem_typeBlocks.mpr same⟩ := by subst s; rfl
    rw [atType t _ eq]
    have hit : ∃ x : ↥(values t), place t x = place t v := ⟨v,rfl⟩
    have same : (⟨(place t v).1,mem_typeBlocks.mpr eq⟩ : ↥(typeBlocks target t)) = place t v :=
      Subtype.ext rfl
    rw [same]
    simpa only [onType, dite_eq_left hit] using congrArg Subtype.val ((place t).injective hit.choose_spec)
  refine ⟨b,fun t v hv => ?_,fun k => ?_⟩
  · let placed := place t ⟨v,hv⟩
    exact ⟨placed.1,mem_typeBlocks.mp placed.2,reads t ⟨v,hv⟩⟩
  · change ∃ i, source i = target k ∧ a i = onType (target k) _
    dsimp only [onType]
    split
    · rename_i existsPlaced
      exact offered _ _ existsPlaced.choose.2
    · exact ⟨copy k,copyKind k,rfl⟩

/-- Equal clipped counts realize exactly the same sets of (table type, local valuation). -/
theorem transfer_patterns [Fintype V] (source : I → T) (target : K → T)
    (counts : ∀ t, min (Fintype.card V) (typeBlocks source t).card ≤ (typeBlocks target t).card)
    (targetUsed : ∀ k, ∃ i, source i = target k) (a : I → V) :
    ∃ b : K → V, (∀ i, ∃ k, target k = source i ∧ b k = a i) ∧
      (∀ k, ∃ i, source i = target k ∧ a i = b k) := by
  classical
  let values (t : T) := (typeBlocks source t).image a
  have offered (t : T) (v : V) (hv : v ∈ values t) : ∃ i, source i = t ∧ a i = v := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i,mem_typeBlocks.mp hi,rfl⟩
  have enough (t : T) : (values t).card ≤ (typeBlocks target t).card :=
    (le_min (Finset.card_le_univ _) Finset.card_image_le).trans (counts t)
  obtain ⟨b,cover,back⟩ := place_patterns source target a values offered enough targetUsed
  exact ⟨b,fun i => cover (source i) (a i) (Finset.mem_image_of_mem _ (mem_typeBlocks.mpr rfl)),back⟩

end Truncation

/-- A rejected assignment needs one blocking factor per phase. Retaining their local patterns
is enough to transport failure of any fixed-width representation. -/
theorem bad_of_phase_capacity {I K T P J : Type} [Fintype I] [Fintype K] [Fintype P] [DecidableEq T]
    (source : I → T) (target : K → T) (accept : T → P → (J → Bool) → Prop)
    (counts : ∀ t, min (Fintype.card P) (typeBlocks source t).card ≤ (typeBlocks target t).card)
    (targetUsed : ∀ k, ∃ i, source i = target k) (w : Nat) (a : I × J → Bool)
    (closed : ClosedAt w (Models source accept) a) (bad : ¬ Models source accept a) :
    ∃ b, ClosedAt w (Models target accept) b ∧ ¬ Models target accept b := by
  classical
  have reject (p : P) : ∃ i, ¬ accept (source i) p (fun j => a (i,j)) :=
    not_forall.mp (fun ok => bad ⟨p,ok⟩)
  choose witness fails using reject
  let marked := (Finset.univ : Finset P).image witness
  let chosen (t : T) := (typeBlocks source t).filter (· ∈ marked)
  let pattern (i : I) (j : J) := a (i,j)
  let required (t : T) := (chosen t).image pattern
  have offered (t : T) (v : J → Bool) (hv : v ∈ required t) :
      ∃ i, source i = t ∧ pattern i = v := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i,mem_typeBlocks.mp (Finset.mem_filter.mp hi).1,rfl⟩
  have enough (t : T) : (required t).card ≤ (typeBlocks target t).card := by
    have within : chosen t ⊆ marked := fun _ h => (Finset.mem_filter.mp h).2
    have groups : (chosen t).card ≤ (typeBlocks source t).card := Finset.card_le_card (Finset.filter_subset ..)
    have markedSize : marked.card ≤ Fintype.card P := by
      simpa only [marked,Finset.card_univ] using
        (Finset.card_image_le (s := (Finset.univ : Finset P)) (f := witness))
    have used : (chosen t).card ≤ Fintype.card P :=
      (Finset.card_le_card within).trans markedSize
    exact (Finset.card_image_le.trans (le_min used groups)).trans (counts t)
  obtain ⟨localBits,appears,inSource⟩ :=
    place_patterns source target pattern required offered enough targetUsed
  let b (q : K × J) := localBits q.1 q.2
  have coverage : PatternCoverage target source b a := fun k => by
    obtain ⟨i,h,eq⟩ := inSource k
    exact ⟨i,h,fun j => congrFun eq j⟩
  refine ⟨b,closed_of_coverage coverage w closed,?_⟩
  rintro ⟨p,good⟩
  have member : pattern (witness p) ∈ required (source (witness p)) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨mem_typeBlocks.mpr rfl,Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
  obtain ⟨k,same,bits⟩ := appears _ _ member
  have promoted : accept (target k) p (localBits k) := good k
  rw [same,bits] at promoted
  exact fails p promoted

/-- At most one copy per phase per type suffices for recognizing a fixed-width representation. -/
theorem width_iff_clipped_phases {I K T P J : Type} [Fintype I] [Fintype K] [Fintype P] [Nonempty P]
    [Fintype J] [DecidableEq T] (source : I → T) (target : K → T)
    (accept : T → P → (J → Bool) → Prop)
    (counts : ∀ t, min (Fintype.card P) (typeBlocks source t).card =
      min (Fintype.card P) (typeBlocks target t).card) (w : Nat) :
    (∃ g : CNF (I × J), (∀ r ∈ g, r.length ≤ w) ∧ ∀ a, g.eval a = true ↔ Models source accept a) ↔
    (∃ g : CNF (K × J), (∀ r ∈ g, r.length ≤ w) ∧ ∀ a, g.eval a = true ↔ Models target accept a) := by
  classical
  have forward {A B : Type} [Fintype A] [Fintype B] (left : A → T) (right : B → T)
      (same : ∀ t, min (Fintype.card P) (typeBlocks left t).card =
        min (Fintype.card P) (typeBlocks right t).card)
      (works : ∀ b, ClosedAt w (Models right accept) b → Models right accept b)
      (a : A × J → Bool) (closed : ClosedAt w (Models left accept) a) : Models left accept a := by
    by_contra wrong
    have fits t : min (Fintype.card P) (typeBlocks left t).card ≤ (typeBlocks right t).card :=
      (same t).trans_le (min_le_right ..)
    have used (k : B) : ∃ i, left i = right k := by
      have pos : 0 < (typeBlocks right (right k)).card :=
        Finset.card_pos.mpr ⟨k,mem_typeBlocks.mpr rfl⟩
      have both := lt_min (Fintype.card_pos (α := P)) pos
      rw [← same] at both
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (both.trans_le (min_le_right ..))
      exact ⟨i,mem_typeBlocks.mp hi⟩
    obtain ⟨b,h,miss⟩ := bad_of_phase_capacity left right accept fits used w a closed wrong
    exact miss (works b h)
  rw [exact_width_iff_closed,exact_width_iff_closed]
  exact ⟨forward target source (fun t => (counts t).symm),forward source target counts⟩

/-- The factor count can be clipped at the number of valuations, for any representation width. -/
theorem width_iff_clipped_types {I K T P J : Type} [Fintype I] [Fintype K] [Fintype J]
    [DecidableEq T] (source : I → T) (target : K → T) (accept : T → P → (J → Bool) → Prop)
    (counts : ∀ t, min (2 ^ Fintype.card J) (typeBlocks source t).card =
      min (2 ^ Fintype.card J) (typeBlocks target t).card) (w : Nat) :
    (∃ g : CNF (I × J), (∀ r ∈ g, r.length ≤ w) ∧ ∀ a, g.eval a = true ↔ Models source accept a) ↔
    (∃ g : CNF (K × J), (∀ r ∈ g, r.length ≤ w) ∧ ∀ a, g.eval a = true ↔ Models target accept a) := by
  classical
  let vals := Fintype.card (J → Bool)
  have cardVals : vals = 2 ^ Fintype.card J := by simp [vals]
  have equal t : min vals (typeBlocks source t).card = min vals (typeBlocks target t).card := by
    rw [cardVals,counts]
  have used {A B : Type} [Fintype A] [Fintype B] (kA : A → T) (kB : B → T)
      (same : ∀ t, min vals (typeBlocks kA t).card = min vals (typeBlocks kB t).card) (b : B) :
      ∃ a, kA a = kB b := by
    have pos : 0 < vals := by rw [cardVals]; positivity
    have bpos : 0 < (typeBlocks kB (kB b)).card :=
      Finset.card_pos.mpr ⟨b,mem_typeBlocks.mpr rfl⟩
    have both : 0 < min vals (typeBlocks kA (kB b)).card := by
      rw [same]; exact lt_min pos bpos
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (both.trans_le (min_le_right ..))
    exact ⟨a,mem_typeBlocks.mp ha⟩
  have forward {A B : Type} [Fintype A] [Fintype B] (kA : A → T) (kB : B → T)
      (same : ∀ t, min vals (typeBlocks kA t).card = min vals (typeBlocks kB t).card)
      (solveB : ∀ b, ClosedAt w (Models kB accept) b → Models kB accept b) :
      ∀ a, ClosedAt w (Models kA accept) a → Models kA accept a := by
    intro a closed
    have fits t : min vals (typeBlocks kA t).card ≤ (typeBlocks kB t).card :=
      (same t).trans_le (min_le_right ..)
    obtain ⟨b,found,back⟩ :=
      transfer_patterns kA kB fits (used kA kB same) (fun i j => a (i,j))
    let beta (p : B × J) := b p.1 p.2
    have rs : PatternCoverage kA kB a beta := fun i => by
      obtain ⟨k,hk,eq⟩ := found i
      exact ⟨k,hk,fun j => congrFun eq j⟩
    have sr : PatternCoverage kB kA beta a := fun k => by
      obtain ⟨i,hi,eq⟩ := back k
      exact ⟨i,hi,fun j => congrFun eq j⟩
    exact models_of_coverage rs (solveB beta (closed_of_coverage sr w closed))
  rw [exact_width_iff_closed,exact_width_iff_closed]
  exact ⟨forward target source (fun t => (equal t).symm),forward source target equal⟩

end CanonicalResidual.PhaseProfiles

#print axioms CanonicalResidual.PhaseProfiles.closed_of_coverage
#print axioms CanonicalResidual.PhaseProfiles.width_iff_clipped_types
#print axioms CanonicalResidual.PhaseProfiles.width_iff_clipped_phases
