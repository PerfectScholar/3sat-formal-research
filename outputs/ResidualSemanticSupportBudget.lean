import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CanonicalResidual.SemanticSupport

open Finset

structure Fact (A : Type*) where
  scope : Finset A
  holds : (A → Bool) → Prop
  equalOn : ∀ {a b : A → Bool}, (∀ x∈scope, a x=b x) → (holds a ↔ holds b)

inductive Derivation {A : Type*} (input : Fact A → Prop) (fanIn width : Nat) : Fact A → Prop
  | input {p : Fact A} (source : input p) (fits : p.scope.card≤width) : Derivation input fanIn width p
  | infer {p : Fact A} (premises : List (Fact A)) (small : premises.length≤fanIn) (fits : p.scope.card≤width)
      (earlier : ∀ q∈premises, Derivation input fanIn width q)
      (valid : ∀ a : A → Bool, (∀ q∈premises, q.holds a) → p.holds a) : Derivation input fanIn width p

structure Read (E : Type*) where
  scope : Finset E
  bit : (E → Bool) → Bool
  equalOn : ∀ {a b : E → Bool}, (∀ e∈scope, a e=b e) → bit a=bit b

variable {V E A : Type*} [DecidableEq V] [DecidableEq E]

def readAssignment (read : A → Read E) (a : E → Bool) (x : A) : Bool := (read x).bit a

def pull (read : A → Read E) (p : Fact A) : Fact E where
  scope := p.scope.biUnion (fun x => (read x).scope)
  holds a := p.holds (readAssignment read a)
  equalOn agree := p.equalOn (fun x hx => (read x).equalOn
    (fun e he => agree e (mem_biUnion.mpr ⟨x,hx,he⟩)))

theorem pull_width {read : A → Read E} {p : Fact A} {width spread : Nat}
    (fits : p.scope.card≤width) (local_ : ∀ x, (read x).scope.card≤spread) :
    (pull read p).scope.card≤width*spread := by
  exact (card_biUnion_le_card_mul _ _ _ (fun x _ => local_ x)).trans (Nat.mul_le_mul_right spread fits)

def Satisfies (law : V → (E → Bool) → Prop) (s : Finset V) (a : E → Bool) : Prop :=
  ∀ v∈s, law v a

def Implies (law : V → (E → Bool) → Prop) (s : Finset V) (p : Fact E) : Prop :=
  ∀ a, Satisfies law s a → p.holds a

def Repairable (law : V → (E → Bool) → Prop) (cut : Finset V → Finset E) : Prop :=
  ∀ s e, e∈cut s → ∃ v∈s, ∀ a, Satisfies law (s.erase v) a →
      ∃ b, Satisfies law s b ∧ ∀ i, i≠e → a i=b i

theorem cut_subset {law : V → (E → Bool) → Prop} {cut : Finset V → Finset E}
    (repair : Repairable law cut) {s : Finset V} {p : Fact E} (forces : Implies law s p)
    (minimal : ∀ v∈s, ¬Implies law (s.erase v) p) : cut s ⊆ p.scope := by
  intro e he
  by_contra outside
  obtain ⟨v,hv,fix⟩ := repair s e he
  apply minimal v hv
  intro a model
  obtain ⟨b,right,same⟩ := fix a model
  exact (p.equalOn (fun i hi => same i (fun eq => outside (eq ▸ hi)))).mpr (forces b right)

omit [DecidableEq V] [DecidableEq E] in
private theorem mono {law : V → (E → Bool) → Prop} {s t : Finset V} {p : Fact E}
    (sub : s⊆t) (implies_ : Implies law s p) : Implies law t p :=
  fun a model => implies_ a (fun v hv => model v (sub hv))

omit [DecidableEq E] in
theorem trim_support {law : V → (E → Bool) → Prop} {s : Finset V} {p : Fact E}
    (entails : Implies law s p) :
    ∃ t⊆s, Implies law t p ∧ ∀ v∈t, ¬Implies law (t.erase v) p := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases smaller : ∃ v∈s, Implies law (s.erase v) p
  · obtain ⟨v,hv,imp⟩ := smaller
    obtain ⟨t,sub,yes,minimal⟩ := ih (s.erase v) (erase_ssubset hv) imp
    exact ⟨t,sub.trans (erase_subset _ _),yes,minimal⟩
  · exact ⟨s,Subset.rfl,entails,fun v hv imp => smaller ⟨v,hv,imp⟩⟩

private theorem merge {law : V → (E → Bool) → Prop} {read : A → Read E} {cap : Nat}
    {premises : List (Fact A)}
    (witnesses : ∀ q∈premises, ∃ s : Finset V, s.card≤cap ∧ Implies law s (pull read q)) :
    ∃ s : Finset V, s.card≤premises.length*cap ∧ ∀ q∈premises, Implies law s (pull read q) := by
  induction premises with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons q qs ih =>
    obtain ⟨s,small,left⟩ := witnesses q List.mem_cons_self
    obtain ⟨t,size,right⟩ := ih (fun p hp => witnesses p (List.mem_cons_of_mem _ hp))
    refine ⟨s∪t,(card_union_le ..).trans ?_,?_⟩
    · change s.card+t.card≤(qs.length+1)*cap
      rw [Nat.add_mul,Nat.one_mul,add_comm (qs.length*cap)]
      exact Nat.add_le_add small size
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | inTail
      · exact mono subset_union_left left
      · exact mono subset_union_right (right p inTail)

variable [Fintype V]

def ScaledExpansion (cut : Finset V → Finset E) (scale : Nat) : Prop :=
  ∀ s, min s.card (Fintype.card V-s.card)≤scale*(cut s).card

theorem support_invariant {input : Fact A → Prop} {fanIn width spread scale : Nat}
    {law : V → (E → Bool) → Prop} {cut : Finset V → Finset E} {read : A → Read E}
    (repair : Repairable law cut) (expand : ScaledExpansion cut scale)
    (localRead : ∀ x, (read x).scope.card≤spread)
    (origin : ∀ p, input p → ∃ v, Implies law {v} (pull read p))
    (gap : (fanIn+1)*max 1 (scale*(width*spread))<Fintype.card V)
    {p : Fact A} (proof : Derivation input fanIn width p) :
    ∃ s : Finset V, s.card≤max 1 (scale*(width*spread)) ∧ Implies law s (pull read p) := by
  let cap := max 1 (scale*(width*spread))
  change (fanIn+1)*cap<Fintype.card V at gap
  induction proof with
  | input source fits =>
    obtain ⟨v,plan⟩ := origin _ source
    exact ⟨{v},by simp,plan⟩
  | infer premises small fits earlier valid ih =>
    obtain ⟨s,size,all⟩ := merge (cap := cap) ih
    have im : Implies law s (pull read _) := fun a model =>
      valid (readAssignment read a) (fun q hq => all q hq a model)
    obtain ⟨t,sub,forces,minimal⟩ := trim_support im
    refine ⟨t,?_,forces⟩
    have cost := card_le_card (cut_subset repair forces minimal)
    have widthBound := pull_width fits localRead
    have near := (expand t).trans ((Nat.mul_le_mul_left scale (cost.trans widthBound)).trans (le_max_right 1 _))
    have few := (card_le_card sub).trans (size.trans (Nat.mul_le_mul_right cap small))
    rcases min_le_iff.mp near with good | large
    · exact good
    · rw [Nat.succ_mul] at gap
      omega

theorem refutation_budget {input : Fact A → Prop} {fanIn width spread scale : Nat}
    {law : V → (E → Bool) → Prop} {cut : Finset V → Finset E} {read : A → Read E}
    (repair : Repairable law cut) (expand : ScaledExpansion cut scale)
    (localRead : ∀ x, (read x).scope.card≤spread)
    (origin : ∀ p, input p → ∃ v, Implies law {v} (pull read p))
    (properModel : ∀ s : Finset V, s≠univ → ∃ a, Satisfies law s a)
    {p : Fact A} (proof : Derivation input fanIn width p) (contradiction_ : ∀ a, ¬p.holds a) :
    Fintype.card V≤(fanIn+1)*max 1 (scale*(width*spread)) := by
  by_contra! gap
  obtain ⟨s,small,forced⟩ := support_invariant repair expand localRead origin gap proof
  have cap : max 1 (scale*(width*spread))≤(fanIn+1)*max 1 (scale*(width*spread)) := by
    rw [Nat.succ_mul]
    omega
  have proper : s≠univ := by
    intro eq
    rw [eq,card_univ] at small
    omega
  obtain ⟨a,model⟩ := properModel s proper
  exact contradiction_ (readAssignment read a) (forced a model)

end CanonicalResidual.SemanticSupport
