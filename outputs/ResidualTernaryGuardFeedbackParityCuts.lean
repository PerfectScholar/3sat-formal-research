import ResidualSemanticSupportTseitin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-! A small edge cut is necessary for a local parity contradiction under edge pins. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.ParityCuts

open Cslib Cslib.Logic.PL Cslib.BitString CanonicalResidual.SemanticSupport Finset

section Pins

variable {V E : Type} [DecidableEq V] [DecidableEq E]

theorem extendPins {law : V → (E → Bool) → Prop} {cut : Finset V → Finset E}
    (repair : Repairable law cut) (U : Finset V) (pins : Finset E) (a : E → Bool)
    (small : ∀ t ⊆ U, cut t ⊆ pins → Satisfies law t a) :
    ∃ b, Satisfies law U b ∧ ∀ e ∈ pins, b e = a e := by
  classical
  by_contra failure
  let denial : Fact E :=
    ⟨pins,fun b => ¬ (∀ e ∈ pins, b e = a e),fun {b c} same => by
      apply not_congr
      exact ⟨fun x e he => (same e he).symm.trans (x e he),fun x e he => (same e he).trans (x e he)⟩⟩
  have force : SemanticSupport.Implies law U denial := fun b hb agree => failure ⟨b,hb,agree⟩
  obtain ⟨t,sub,entails,essential⟩ := trim_support force
  have bound : cut t ⊆ pins := cut_subset repair entails essential
  exact entails a (small t sub bound) (fun _ _ => rfl)

end Pins

namespace Bipartite

abbrev Vertex := Fin 6
abbrev Edge := Fin 9

def left (e : Edge) : Vertex := ⟨e.val / 3,by omega⟩

def right (e : Edge) : Vertex := ⟨3 + e.val % 3,by omega⟩

def ends (e : Edge) : Sym2 Vertex := s(left e,right e)

theorem endpoints_distinct (e : Edge) : left e ≠ right e := by
  intro eq
  have values := congrArg Fin.val eq
  change e.val / 3 = 3 + e.val % 3 at values
  omega

def endpoints (e : Edge) : Finset Vertex := {left e,right e}

def cut (U : Finset Vertex) : Finset Edge :=
  univ.filter fun e => decide (left e ∈ U) != decide (right e ∈ U)

theorem cut_eq (U : Finset Vertex) : cut U = Multigraph.edgeCut ends U := by
  ext e
  rw [Multigraph.mem_edgeCut]
  simp only [cut,mem_filter,mem_univ,true_and,ends,Sym2.eq_iff,mem_compl,bne_iff_ne]
  constructor
  · intro mixed
    by_cases hl : left e ∈ U <;> by_cases hr : right e ∈ U
    · exact (mixed (by simp [hl,hr])).elim
    · exact ⟨_,hl,_,hr,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,hr,_,hl,.inr ⟨rfl,rfl⟩⟩
    · exact (mixed (by simp [hl,hr])).elim
  · rintro ⟨u,hu,v,hv,eq⟩ equivalence
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [hu,hv] at equivalence
    · simp [hu,hv] at equivalence

theorem singleton_cut (v : Vertex) : cut {v} = Multigraph.incidence ends v := by
  ext e
  rw [Multigraph.mem_incidence_of_ends_eq (rfl : ends e = s(left e,right e))]
  by_cases hl : left e = v <;> by_cases hr : right e = v
  · exact (endpoints_distinct e (hl.trans hr.symm)).elim
  · simp [cut,hl,hr,Ne.symm hr]
  · simp [cut,hl,hr,Ne.symm hl]
  · simp [cut,hl,hr,Ne.symm hl,Ne.symm hr]

set_option maxRecDepth 10000 in
theorem cut_bounds (U : Finset Vertex) : (0 < U.card → 3 ≤ (cut U).card ∨ 4 < U.card) ∧
    (2 ≤ U.card → U.card ≤ 4 → 4 ≤ (cut U).card) := by
  revert U
  decide +kernel

set_option maxRecDepth 10000 in
theorem degree (v : Vertex) : (Multigraph.incidence ends v).card = 3 := by
  rw [← singleton_cut]
  revert v
  decide +kernel

private theorem pair_size {A : Type} [DecidableEq A] (x y : A) : ({x,y} : Finset A).card ≤ 2 := by
  exact (Finset.card_insert_le _ _).trans (by simp)

private theorem triple_size {A : Type} [DecidableEq A] (z x y : A) : ({z,x,y} : Finset A).card ≤ 3 := by
  exact (Finset.card_insert_le _ _).trans (by have := pair_size x y; omega)

theorem endpoints_extend (charge : Vertex → Bool) (e x y : Edge) (a : Edge → Bool) :
    ∃ b, Satisfies (parityLaw ends charge) (endpoints e) b ∧ b x = a x ∧ b y = a y := by
  have repair : Repairable (parityLaw ends charge) cut := by
    intro U
    rw [cut_eq]
    exact parity_repair ends charge U
  obtain ⟨b,good,same⟩ := extendPins repair (endpoints e) {x,y} a (by
    intro t within small
    have size : t.card ≤ 2 := (card_le_card within).trans (pair_size _ _)
    have border : (cut t).card ≤ 2 := (card_le_card small).trans (pair_size _ _)
    have empty : t = ∅ := Finset.card_eq_zero.mp (by
      by_contra! positive
      rcases (cut_bounds t).1 (Nat.pos_of_ne_zero positive) with big | big <;> omega)
    simp [empty,Satisfies])
  exact ⟨b,good,same x (by simp),same y (by simp)⟩

theorem pinned_pair_extends (charge : Vertex → Bool) (e x y : Edge) (i j : Vertex) (a : Edge → Bool)
    (base : Satisfies (parityLaw ends charge) (endpoints e) a) :
    ∃ b, Satisfies (parityLaw ends charge) (endpoints e) b ∧ b e = a e ∧ b x = a x ∧ b y = a y ∧
      parityLaw ends charge i b ∧ parityLaw ends charge j b := by
  have repair : Repairable (parityLaw ends charge) cut := by
    intro U
    rw [cut_eq]
    exact parity_repair ends charge U
  let vertices := insert i (insert j (endpoints e))
  have few : vertices.card ≤ 4 := by
    have cap : (endpoints e).card ≤ 2 := pair_size _ _
    have first := Finset.card_insert_le j (endpoints e)
    have second := Finset.card_insert_le i (insert j (endpoints e))
    dsimp [vertices]
    omega
  obtain ⟨b,good,same⟩ := extendPins repair vertices {e,x,y} a (by
    intro t within small
    have size : t.card ≤ 4 := (card_le_card within).trans few
    have border : (cut t).card ≤ 3 := (card_le_card small).trans (triple_size _ _ _)
    have tiny : t.card ≤ 1 := by
      by_contra! big
      have := (cut_bounds t).2 big size
      omega
    intro v hv
    have exactOne : t.card = 1 := by have := Finset.card_pos.mpr ⟨v,hv⟩; omega
    obtain ⟨k,eq⟩ := Finset.card_eq_one.mp exactOne
    have same : v = k := by simpa [eq] using hv
    subst k
    have included : Multigraph.incidence ends v ⊆ ({e,x,y} : Finset Edge) := by
      simpa only [eq,singleton_cut] using small
    have sameCut : Multigraph.incidence ends v = ({e,x,y} : Finset Edge) :=
      Finset.eq_of_subset_of_card_le included ((triple_size e x y).trans_eq (degree v).symm)
    have meets : e ∈ Multigraph.incidence ends v := by simp [sameCut]
    have endsHere := (Multigraph.mem_incidence_of_ends_eq (rfl : ends e = s(left e,right e))).mp meets
    exact base v (by simpa [endpoints] using endsHere.1))
  refine ⟨b,fun v hv => good v (by simp [vertices,hv]),same e (by simp),same x (by simp),same y (by simp),?_,?_⟩
  · exact good i (by simp [vertices])
  · exact good j (by simp [vertices])

end Bipartite
end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.ParityCuts
