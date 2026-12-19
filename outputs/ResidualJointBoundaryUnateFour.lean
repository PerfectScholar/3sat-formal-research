import ResidualJointBoundaryTwoSharedEncode
import ResidualJointBoundaryMajority

/-! One-selector width-three representation of a unate uniform four-CNF. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour

open Cslib.Logic.PL BoundaryStates

set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

abbrev Row := Finset Nat
abbrev Board := Finset Row

def Hits (sign a : Nat → Bool) (r : Row) : Prop := ∃ v ∈ r, a v = sign v

def Target (f : Board) (sign a : Nat → Bool) : Prop := ∀ r ∈ f, Hits sign a r

def Shape (f : Board) : Prop := f.Nonempty ∧ ∀ r ∈ f,r.card = 4

def product (l r : Board) : Board := (l ×ˢ r).image (fun e => e.1 ∪ e.2)

theorem mem_product {l r : Board} {c : Row} :
    c ∈ product l r ↔ ∃ s ∈ l,∃ t ∈ r,s ∪ t = c := by
  simp only [product,Finset.mem_image,Finset.mem_product,Prod.exists]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,eq⟩
    exact ⟨a,ha,b,hb,eq⟩
  · rintro ⟨a,ha,b,hb,eq⟩
    exact ⟨a,b,⟨ha,hb⟩,eq⟩

def Factor (f l r : Board) : Prop :=
  (∀ s ∈ l,s.card = 2) ∧ (∀ t ∈ r,t.card = 2) ∧
  (∀ s ∈ l,∀ t ∈ r,Disjoint s t) ∧ f = product l r

def HasFactor (f : Board) : Prop := ∃ l r : Board,Factor f l r

theorem extends_triples {f : Board} (shape : Shape f) (sign : Nat → Bool) :
    ExtendsTriples (Target f sign) := by
  intro pins few a
  let b (v : Nat) := if v ∈ pins then a v else sign v
  refine ⟨b,fun _ h => by simp [b,h],?_⟩
  intro r hr
  obtain ⟨v,used,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := pins) (t := r) (by rw [shape.2 r hr]; omega)
  exact ⟨v,used,by simp [b,off]⟩

theorem entails_iff_contains (f : Board) (sign : Nat → Bool) (c : Row) :
    (∀ a,Target f sign a → Hits sign a c) ↔ ∃ r ∈ f,r ⊆ c := by
  constructor
  · intro forces
    by_contra no
    let a (v : Nat) := if v ∈ c then !(sign v) else sign v
    have model : Target f sign a := by
      intro r used
      have notSub : ¬ r ⊆ c := fun hin => no ⟨r,used,hin⟩
      obtain ⟨v,hr,off⟩ := Finset.not_subset.mp notSub
      exact ⟨v,hr,by simp [a,off]⟩
    obtain ⟨v,used,yes⟩ := forces a model
    simp [a,used] at yes
  · rintro ⟨r,hr,sub⟩ a model
    obtain ⟨v,hv,yes⟩ := model r hr
    exact ⟨v,sub hv,yes⟩

theorem majority_entails_pair {R : (Nat → Bool) → Prop} (closed : MajorityClosed R)
    (sign : Nat → Bool) (r : Row) (forces : ∀ a,R a → Hits sign a r) :
    ∃ s : Row, s ⊆ r ∧ s.card ≤ 2 ∧ ∀ a,R a → Hits sign a s := by
  classical
  by_contra no
  let pins : List (Binding Nat) := r.sort.map (fun v => (v,!(sign v)))
  have info {k : Binding Nat} (used : k ∈ pins) :
      k.1 ∈ r ∧ k.2 = !(sign k.1) := by
    obtain ⟨v,inside,rfl⟩ := List.mem_map.mp used
    exact ⟨by simpa using inside,rfl⟩
  have passes : PairTests R pins := by
    intro ks few included
    let support := (ks.map Prod.fst).toFinset
    have small : support.card ≤ 2 := by
      have le := List.toFinset_card_le (ks.map Prod.fst)
      simp only [List.length_map] at le
      exact le.trans few
    have sub : support ⊆ r := by
      intro v used
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      exact (info (included _ hk)).1
    have missing : ¬ ∀ a,R a → Hits sign a support := fun yes => no ⟨support,sub,small,yes⟩
    obtain ⟨a,h⟩ := not_forall.mp missing
    obtain ⟨hm,bad⟩ := not_imp.mp h
    refine ⟨a,hm,fun k hk => ?_⟩
    have off : a k.1 ≠ sign k.1 := fun yes =>
      bad ⟨k.1,List.mem_toFinset.mpr (List.mem_map_of_mem hk),yes⟩
    exact (Bool.eq_not_of_ne off).trans (info (included _ hk)).2.symm
  obtain ⟨a,ok,pinned⟩ := extendFromPairTests R closed pins passes
  obtain ⟨v,hv,yes⟩ := forces a ok
  have selected : (v,!(sign v)) ∈ pins := List.mem_map.mpr ⟨v,by simpa using hv,rfl⟩
  have contradiction : sign v = !(sign v) := yes.symm.trans (pinned _ selected)
  exact (by decide : ∀ b : Bool,b ≠ !b) _ contradiction

def PhaseModel (enc : CNF Nat) (aux : Finset Nat) (bit : Bool) (a : Nat → Bool) : Prop :=
  ∃ b, (∀ v ∉ aux,b v = a v) ∧ InPhase enc aux (fun _ => bit) b

theorem phase_model_majority {enc : CNF Nat} {aux : Finset Nat} {f : Board} {sign : Nat → Bool}
    (shape : Shape f) (exact : RepresentsRelation enc aux (Target f sign))
    (width : ∀ r ∈ enc,r.length ≤ 3) (bit : Bool) : MajorityClosed (PhaseModel enc aux bit) := by
  rintro a₀ a₁ a₂ ⟨b₀,h₀,p₀⟩ ⟨b₁,h₁,p₁⟩ ⟨b₂,h₂,p₂⟩
  have closed := phase_majority_of_triples exact (extends_triples shape sign) width (fun _ => bit)
  exact ⟨fun v => majority (b₀ v) (b₁ v) (b₂ v),fun v out => by simp only [h₀ v out,h₁ v out,h₂ v out],
    closed b₀ b₁ b₂ p₀ p₁ p₂⟩

theorem phase_covers {enc : CNF Nat} {aux : Finset Nat} {f : Board} {sign : Nat → Bool}
    (exact : RepresentsRelation enc aux (Target f sign)) (few : aux.card ≤ 1) (a : Nat → Bool) :
    Target f sign a ↔ PhaseModel enc aux false a ∨ PhaseModel enc aux true a := by
  constructor
  · intro yes
    obtain ⟨b,agree,model⟩ := (exact a).mpr yes
    by_cases live : aux.Nonempty
    · obtain ⟨v,used⟩ := live
      have constant (w : Nat) (h : w ∈ aux) : b w = b v :=
        congrArg b (Finset.card_le_one.mp few w h v used)
      cases bit : b v
      · exact Or.inl ⟨b,agree,fun w h => (constant w h).trans bit,model⟩
      · exact Or.inr ⟨b,agree,fun w h => (constant w h).trans bit,model⟩
    · exact Or.inl ⟨b,agree,fun w used => (live ⟨w,used⟩).elim,model⟩
  · rintro (⟨b,agree,_,model⟩ | ⟨b,agree,_,model⟩) <;> exact (exact _).mp ⟨b,agree,model⟩

private theorem forced_cross {f : Board} (shape : Shape f) {sign : Nat → Bool}
    {A B : (Nat → Bool) → Prop}
    (cover : ∀ a,Target f sign a → A a ∨ B a)
    {s t : Row} (smallS : s.card ≤ 2) (smallT : t.card ≤ 2)
    (forcedS : ∀ a,A a → Hits sign a s) (forcedT : ∀ a,B a → Hits sign a t) :
    s.card = 2 ∧ t.card = 2 ∧ Disjoint s t ∧ s ∪ t ∈ f := by
  have entailed (a : Nat → Bool) (yes : Target f sign a) : Hits sign a (s ∪ t) := by
    rcases cover a yes with left | right
    · obtain ⟨v,hv,on⟩ := forcedS a left
      exact ⟨v,Finset.mem_union_left _ hv,on⟩
    · obtain ⟨v,hv,on⟩ := forcedT a right
      exact ⟨v,Finset.mem_union_right _ hv,on⟩
  obtain ⟨r,used,sub⟩ := (entails_iff_contains f sign (s ∪ t)).mp entailed
  have size := shape.2 r used
  have min := Finset.card_le_card sub
  have max := Finset.card_union_le s t
  have eq : r = s ∪ t := Finset.eq_of_subset_of_card_le sub (by omega)
  have add : (s ∪ t).card = s.card + t.card := by omega
  exact ⟨by omega,by omega,Finset.card_union_eq_card_add_card.mp add,eq ▸ used⟩

theorem one_aux_factors {f : Board} (shape : Shape f) (sign : Nat → Bool)
    {enc : CNF Nat} {aux : Finset Nat} (few : aux.card ≤ 1)
    (exact : RepresentsRelation enc aux (Target f sign)) (width : ∀ r ∈ enc,r.length ≤ 3) :
    HasFactor f := by
  classical
  let φ := PhaseModel enc aux
  have offer (bit : Bool) (r : ↥f) : ∃ s : Row,s ⊆ r.val ∧ s.card ≤ 2 ∧
      ∀ a,φ bit a → Hits sign a s := by
    apply majority_entails_pair (phase_model_majority shape exact width bit)
    intro a yes
    have target : Target f sign a := (phase_covers exact few a).mpr (by cases bit <;> simp_all)
    exact target r r.property
  choose picked info using offer
  let l := (Finset.univ : Finset ↥f).image (picked false)
  let r := (Finset.univ : Finset ↥f).image (picked true)
  have pairs (s : ↥f) (t : ↥f) := forced_cross shape (fun a v => (phase_covers exact few a).mp v)
    (info false s).2.1 (info true t).2.1 (info false s).2.2 (info true t).2.2
  obtain ⟨anchor,hAnchor⟩ := shape.1
  refine ⟨l,r,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hs
    exact (pairs q ⟨anchor,hAnchor⟩).1
  · intro t ht
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ht
    exact (pairs ⟨anchor,hAnchor⟩ q).2.1
  · intro s hs t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    exact (pairs a b).2.2.1
  · ext c
    constructor
    · intro hc
      let q : ↥f := ⟨c,hc⟩
      have has := (pairs q q).2.2.2
      have sub : picked false q ∪ picked true q ⊆ c := Finset.union_subset
        (info false q).1 (info true q).1
      have eq := Finset.eq_of_subset_of_card_le sub (by rw [shape.2 c hc,shape.2 _ has])
      exact mem_product.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ q),
        _,Finset.mem_image_of_mem _ (Finset.mem_univ q),eq⟩
    · intro hc
      obtain ⟨s,hs,t,ht,rfl⟩ := mem_product.mp hc
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
      exact (pairs a b).2.2.2

theorem target_product (l r : Board) (sign a : Nat → Bool) :
    Target (product l r) sign a ↔ Target l sign a ∨ Target r sign a := by
  constructor
  · intro model
    by_cases left : Target l sign a
    · exact Or.inl left
    · right
      have miss : ∃ s ∈ l,¬ Hits sign a s := by
        by_contra no
        apply left
        intro s hs
        by_contra failed
        exact no ⟨s,hs,failed⟩
      obtain ⟨s,hs,no⟩ := miss
      intro t ht
      obtain ⟨v,hv,on⟩ := model (s ∪ t) (mem_product.mpr ⟨s,hs,t,ht,rfl⟩)
      rcases Finset.mem_union.mp hv with inL | inR
      · exact (no ⟨v,inL,on⟩).elim
      · exact ⟨v,inR,on⟩
  · intro yes c hc
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_product.mp hc
    rcases yes with left | right
    · obtain ⟨v,hv,on⟩ := left s hs
      exact ⟨v,Finset.mem_union_left _ hv,on⟩
    · obtain ⟨v,hv,on⟩ := right t ht
      exact ⟨v,Finset.mem_union_right _ hv,on⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour
