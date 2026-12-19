import ResidualSignedChoiceHallCoverageAnchorMarking
import ResidualTernaryPairEvidence

/-! Ternary witness sets are preserved by the exact occurrence quotient. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL
open TernaryPairEvidence (Witness witnesses witnesses_iff rowWitness_iff)

set_option maxHeartbeats 1300000

def decodeWitness (f : CNF Nat) (w : Witness) : Witness :=
  ((parent f w.1.1,parent f w.1.2.1,w.1.2.2),parent f w.2)

theorem witness_names {g : CNF Nat} {u v t : Nat} {b : Bool}
    (used : ((u,v,b),t) ∈ witnesses g) : u ∈ g.vars ∧ v ∈ g.vars ∧ t ∈ g.vars := by
  obtain ⟨r,hr,hit⟩ := (witnesses_iff ..).mp used
  obtain ⟨_,l,hl,m,hm,n,hn,_,_,_,asNames⟩ := (rowWitness_iff ..).mp hit
  obtain ⟨rfl,rfl,_,rfl⟩ := (show u = l.1 ∧ v = m.1 ∧ b = (l.2 ^^ m.2) ∧ t = n.1 by
    simpa only [Prod.mk.injEq,and_assoc] using asNames)
  exact ⟨CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩,CNF.mem_vars.mpr ⟨r,hr,m.2,hm⟩,
    CNF.mem_vars.mpr ⟨r,hr,n.2,hn⟩⟩

theorem witness_decodes {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {w : Witness}
    (used : w ∈ witnesses (rawQuotient f)) : decodeWitness f w ∈ witnesses (sourceCore f) := by
  obtain ⟨r,hr,hit⟩ := (witnesses_iff ..).mp used
  obtain ⟨s,hs,m⟩ := source_of_quotient_row three hr
  obtain ⟨_,a,ha,b,hb,c,hc,ab,ac,bc,rfl⟩ := (rowWitness_iff ..).mp hit
  have preserve (l p : Literal Nat) (hl : l ∈ r) (hp : p ∈ r) (ne : l.1 ≠ p.1) :
      parent f l.1 ≠ parent f p.1 := fun eq =>
    ne (quotient_parent_injective three (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
      (CNF.mem_vars.mpr ⟨r,hr,p.2,hp⟩) eq)
  apply (witnesses_iff ..).mpr
  refine ⟨s,hs,(rowWitness_iff ..).mpr ⟨three s (List.mem_filter.mp hs).1,
    (parent f a.1,a.2),quotient_literal_survives m ha,
    (parent f b.1,b.2),quotient_literal_survives m hb,
    (parent f c.1,c.2),quotient_literal_survives m hc,
    preserve a b ha hb ab,preserve a c ha hc ac,preserve b c hb hc bc,rfl⟩⟩

theorem witness_lifts {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {w : Witness}
    (used : w ∈ witnesses (sourceCore f)) :
    ∃ v ∈ witnesses (rawQuotient f), decodeWitness f v = w := by
  classical
  obtain ⟨s,hs,hit⟩ := (witnesses_iff ..).mp used
  obtain ⟨r,hr,m⟩ := quotient_of_source_row three hs
  obtain ⟨wide,a,ha,b,hb,c,hc,ab,ac,bc,rfl⟩ := (rowWitness_iff ..).mp hit
  have abLit : a ≠ b := fun eq => ab (congrArg Prod.fst eq)
  have acLit : a ≠ c := fun eq => ac (congrArg Prod.fst eq)
  have bcLit : b ≠ c := fun eq => bc (congrArg Prod.fst eq)
  have threeLits : ({a,b,c} : Finset (Literal Nat)).card = 3 := by simp [abLit,acLit,bcLit]
  have included : ({a,b,c} : Finset (Literal Nat)) ⊆ s.toFinset := by
    intro l used
    simp only [Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb
    · exact List.mem_toFinset.mpr hc
  have count : s.toFinset.card = 3 := by
    have lower := Finset.card_le_card included
    have upper := List.toFinset_card_le s
    omega
  obtain ⟨u,hu,readsU⟩ := (matches_literal m a.1 a.2).mp ha
  obtain ⟨v,hv,readsV⟩ := (matches_literal m b.1 b.2).mp hb
  obtain ⟨t,ht,readsT⟩ := (matches_literal m c.1 c.2).mp hc
  have distinct (x y p q : Nat) (hx : parent f x = p) (hy : parent f y = q) (h : p ≠ q) :
      x ≠ y := fun eq => h (hx.symm.trans ((congrArg (parent f) eq).trans hy))
  refine ⟨((u,v,a.2 ^^ b.2),t), (witnesses_iff ..).mpr ⟨r,hr,(rowWitness_iff ..).mpr
    ⟨(quotient_row_card three hr m).trans count,(u,a.2),hu,(v,b.2),hv,(t,c.2),ht,
      distinct u v _ _ readsU readsV ab,distinct u t _ _ readsU readsT ac,
      distinct v t _ _ readsV readsT bc,rfl⟩⟩,?_⟩
  simp only [decodeWitness,readsU,readsV,readsT]

theorem witness_tails_decode {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3)
    {u v : Nat} (liveU : u ∈ (rawQuotient f).vars) (liveV : v ∈ (rawQuotient f).vars)
    (b : Bool) (s : Nat) :
    (∃ t, ((u,v,b),t) ∈ witnesses (rawQuotient f) ∧ parent f t = s) ↔
      ((parent f u,parent f v,b),s) ∈ witnesses (sourceCore f) := by
  constructor
  · rintro ⟨t,used,read⟩
    have expected := witness_decodes three used
    change ((parent f u,parent f v,b),parent f t) ∈ witnesses (sourceCore f) at expected
    rwa [read] at expected
  · intro used
    obtain ⟨⟨⟨u',v',bit⟩,t⟩,seen,decoded⟩ := witness_lifts three used
    simp only [decodeWitness,Prod.mk.injEq] at decoded
    obtain ⟨⟨uEq,vEq,rfl⟩,tEq⟩ := decoded
    obtain ⟨atU,atV,_⟩ := witness_names seen
    have first := quotient_parent_injective three atU liveU uEq
    have second := quotient_parent_injective three atV liveV vEq
    exact ⟨t,by simpa only [first,second] using seen,tEq⟩

def observedTails (g : CNF Nat) (e : ParityReach.Edge) : Finset Nat :=
  (((witnesses g).filter (fun w => w.1 == e)).map Prod.snd).toFinset

theorem observed_iff (g : CNF Nat) (e : ParityReach.Edge) (t : Nat) :
    t ∈ observedTails g e ↔ (e,t) ∈ witnesses g := by
  simp only [observedTails,List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨used,eq⟩,same⟩
    have pairEq : (a,b) = (e,t) := Prod.ext eq same
    exact pairEq ▸ used
  · intro used
    exact ⟨(e,t),⟨used,rfl⟩,rfl⟩

theorem cardinal_observed_tails {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3)
    {u v : Nat} (liveU : u ∈ (rawQuotient f).vars) (liveV : v ∈ (rawQuotient f).vars) (b : Bool) :
    (observedTails (rawQuotient f) (u,v,b)).card =
      (observedTails (sourceCore f) (parent f u,parent f v,b)).card := by
  let observed := observedTails (rawQuotient f) (u,v,b)
  have transported : observed.image (parent f) = observedTails (sourceCore f) (parent f u,parent f v,b) := by
    ext s
    simp only [Finset.mem_image,observed,observed_iff]
    exact witness_tails_decode three liveU liveV b s
  have separate : Set.InjOn (parent f) observed := by
    intro a ha c hc eq
    exact quotient_parent_injective three
      (witness_names ((observed_iff _ _ _).mp ha)).2.2
      (witness_names ((observed_iff _ _ _).mp hc)).2.2 eq
  exact (Finset.card_image_of_injOn separate).symm.trans (congrArg Finset.card transported)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
