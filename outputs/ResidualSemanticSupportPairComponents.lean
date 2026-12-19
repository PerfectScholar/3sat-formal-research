import CslibFrontier.Foundations.Combinatorics.Multigraph
import Mathlib.Combinatorics.Hall.Basic

/-! Exact visible constraints of a network of oppositely signed, private clause links. -/
namespace CanonicalResidual.SemanticSupport.PairComponents

open Cslib Finset

structure Network (V E : Type*) where
  plus : E → V
  minus : E → V

variable {V E : Type*}

def winner (g : Network V E) (choice : E → Bool) (e : E) : V :=
  if choice e then g.plus e else g.minus e

def Covers (g : Network V E) (visible : V → Bool) : Prop :=
  ∃ choice : E → Bool, ∀ v, visible v = true ∨ ∃ e, winner g choice e = v

def incident [Fintype E] [DecidableEq V] (g : Network V E) (S : Finset V) : Finset E :=
  univ.filter fun e => g.plus e ∈ S ∨ g.minus e ∈ S

def Closed (g : Network V E) (S : Finset V) : Prop := ∀ e, g.plus e ∈ S ↔ g.minus e ∈ S

theorem covers_iff_incident [Fintype E] [DecidableEq V] [DecidableEq E] (g : Network V E)
    (visible : V → Bool) : Covers g visible ↔
      ∀ S : Finset V, (∀ v ∈ S, visible v = false) → S.card ≤ (incident g S).card := by
  classical
  constructor
  · rintro ⟨orient,all⟩ S failed
    have has (v : {v // v ∈ S}) : ∃ e, winner g orient e = v.1 :=
      (all v.1).resolve_left (by simp [failed v.1 v.2])
    choose use picks using has
    let embed (v : {v // v ∈ S}) : {e // e ∈ incident g S} := ⟨use v,by
      have here : winner g orient (use v) ∈ S := picks v ▸ v.2
      simp only [incident,mem_filter,mem_univ,true_and]
      cases h : orient (use v)
      · exact Or.inr (by simpa [winner,h] using here)
      · exact Or.inl (by simpa [winner,h] using here)⟩
    have hinj : Function.Injective embed := by
      intro v w h
      apply Subtype.ext
      have eq : use v = use w := congrArg Subtype.val h
      exact (picks v).symm.trans (eq ▸ picks w)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed hinj
  · intro hall
    let U := {v : V // visible v = false}
    let edge (v : U) (e : E) : Prop := g.plus e = v.1 ∨ g.minus e = v.1
    have cond (A : Finset U) : A.card ≤ (univ.filter fun e => ∃ v ∈ A, edge v e).card := by
      let positions : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
      let S := A.map positions
      have dead (v : V) (hv : v ∈ S) : visible v = false := by
        obtain ⟨x,_,rfl⟩ := mem_map.mp hv
        exact x.2
      have same : incident g S = univ.filter fun e => ∃ v ∈ A, edge v e := by
        ext e
        simp only [incident,mem_filter,mem_univ,true_and,S,mem_map]
        constructor
        · rintro (⟨x,hx,eq⟩ | ⟨x,hx,eq⟩)
          · exact ⟨x,hx,Or.inl eq.symm⟩
          · exact ⟨x,hx,Or.inr eq.symm⟩
        · rintro ⟨x,hx,eq | eq⟩
          · exact Or.inl ⟨x,hx,eq.symm⟩
          · exact Or.inr ⟨x,hx,eq.symm⟩
      have sizes := hall S dead
      rw [same] at sizes
      simpa only [S,card_map] using sizes
    obtain ⟨use,unique,belongs⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp cond
    let orient (e : E) := decide (∃ v : U, use v = e ∧ g.plus e = v.1)
    refine ⟨orient,fun v => ?_⟩
    cases hv : visible v
    · right
      let x : U := ⟨v,hv⟩
      refine ⟨use x,?_⟩
      by_cases plus : g.plus (use x) = v
      · have selected : orient (use x) = true := decide_eq_true ⟨x,rfl,plus⟩
        simp [winner,selected,plus]
      · have selected : orient (use x) = false := decide_eq_false fun ⟨y,e,hit⟩ =>
          plus (hit.trans (congrArg Subtype.val (unique e)))
        have minus := (belongs x).resolve_left (show g.plus (use x) ≠ x.1 from plus)
        simp [winner,selected,show g.minus (use x) = v from minus]
    · exact Or.inl rfl

theorem covers_iff_closed [Fintype E] [DecidableEq V] [DecidableEq E] (g : Network V E)
    (visible : V → Bool) : Covers g visible ↔
      ∀ S : Finset V, Closed g S → (∀ v ∈ S, visible v = false) → S.card ≤ (incident g S).card := by
  rw [covers_iff_incident]
  refine ⟨fun h S _ => h S,fun closed S dead => ?_⟩
  have expand (n : Nat) : ∀ S : Finset V, S.card ≤ n → (∀ v ∈ S, visible v = false) →
      S.card ≤ (incident g S).card := by
    induction n with
    | zero => intro S h _; omega
    | succ n ih =>
      intro S hS fail
      by_cases boundary : ∃ e, (g.plus e ∈ S ∧ g.minus e ∉ S) ∨ (g.minus e ∈ S ∧ g.plus e ∉ S)
      · obtain ⟨e,boundary⟩ := boundary
        have marked : ∃ v ∈ S, e ∈ incident g S ∧ e ∉ incident g (S.erase v) := by
          simp only [incident,mem_filter,mem_univ,true_and,mem_erase]
          rcases boundary with ⟨pos,neg⟩ | ⟨pos,neg⟩
          · exact ⟨g.plus e,pos,Or.inl pos,by simp [neg]⟩
          · exact ⟨g.minus e,pos,Or.inr pos,by simp [neg]⟩
        obtain ⟨v,hv,hOld,hNew⟩ := marked
        have size : (S.erase v).card + 1 = S.card := card_erase_add_one hv
        have small : (S.erase v).card ≤ (incident g (S.erase v)).card :=
          ih _ (by omega) (fun w hw => fail w (mem_of_mem_erase hw))
        have more : (incident g (S.erase v)).card + 1 ≤ (incident g S).card := by
          have subset : incident g (S.erase v) ⊆ (incident g S).erase e := by
            intro d hd
            apply mem_erase.mpr
            refine ⟨fun eq => hNew (eq ▸ hd),?_⟩
            simp only [incident,mem_filter,mem_univ,true_and] at hd ⊢
            exact hd.imp mem_of_mem_erase mem_of_mem_erase
          have counted := card_le_card subset
          have erased := card_erase_add_one hOld
          omega
        omega
      · have proper : Closed g S := by
          intro e
          exact ⟨fun inside => by_contra fun out => boundary ⟨e,Or.inl ⟨inside,out⟩⟩,
            fun inside => by_contra fun out => boundary ⟨e,Or.inr ⟨inside,out⟩⟩⟩
        exact closed S proper fail
  exact expand S.card S le_rfl dead

def Network.ends (g : Network V E) (e : E) : Sym2 V := s(g.plus e,g.minus e)

theorem closed_connected [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : Network V E) (connected : (Multigraph.toSimpleGraph g.ends).Connected)
    {S : Finset V} (closed : Closed g S) : S = ∅ ∨ S = univ := by
  by_cases vacant : S = ∅
  · exact Or.inl vacant
  · right
    by_contra proper
    have occupied : S.Nonempty := nonempty_iff_ne_empty.mpr vacant
    obtain ⟨e,he⟩ := ((Multigraph.connected_toSimpleGraph_iff g.ends).mp connected).2 S occupied proper
    obtain ⟨a,ha,b,hb,endsEq⟩ := Multigraph.mem_edgeCut.mp he
    have shape : s(g.plus e,g.minus e) = s(a,b) := endsEq
    rcases Sym2.eq_iff.mp shape with ⟨hp,hm⟩ | ⟨hp,hm⟩
    · exact (mem_compl.mp hb) (hm ▸ (closed e).mp (hp ▸ ha))
    · exact (mem_compl.mp hb) (hp ▸ (closed e).mpr (hm ▸ ha))

theorem covers_connected [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : Network V E) (connected : (Multigraph.toSimpleGraph g.ends).Connected) (visible : V → Bool) :
    Covers g visible ↔ (∃ v, visible v = true) ∨ Fintype.card V ≤ Fintype.card E := by
  rw [covers_iff_closed]
  have allEdges : incident g (univ : Finset V) = (univ : Finset E) := by ext; simp [incident]
  constructor
  · intro h
    by_cases hit : ∃ v, visible v = true
    · exact Or.inl hit
    · right
      have dark (v : V) (_ : v ∈ (univ : Finset V)) : visible v = false :=
        Bool.eq_false_iff.mpr fun yes => hit ⟨v,yes⟩
      simpa only [allEdges,card_univ] using h univ (fun _ => by simp) dark
  · intro formula S closed dead
    rcases closed_connected g connected closed with rfl | rfl
    · simp
    · rcases formula with ⟨v,hit⟩ | h
      · have lost := dead v (mem_univ v)
        simp [hit] at lost
      · simpa only [allEdges,card_univ] using h

end CanonicalResidual.SemanticSupport.PairComponents
