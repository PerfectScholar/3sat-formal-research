import ResidualScopeGuardStarTriangleFreeWitness
import ResidualScopeGuardStarLinearEncoding

/-! A private copy of a satisfiable subformula supplies one forced-false literal. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)

def Shape (f : CNF Nat) : Prop := HornPair.LinearThree f ∧ NoTriangle f

theorem Shape.subset {f g : CNF Nat} (h : Shape g) (sub : f ⊆ g) : Shape f := by
  refine ⟨⟨fun r hr => h.1.1 r (sub hr),fun r hr s hs => h.1.2 r (sub hr) s (sub hs)⟩,?_⟩
  intro r hr s hs t ht
  exact h.2 r (sub hr) s (sub hs) t (sub ht)

theorem singleton_cap {s : Finset Nat} (v : Nat) (only : ∀ a ∈ s, a = v) : s.card ≤ 1 := by
  have sub : s ⊆ {v} := fun a ha => Finset.mem_singleton.mpr (only a ha)
  simpa using Finset.card_le_card sub

theorem Shape.append {f g : CNF Nat} (a : Shape f) (b : Shape g) (v : Nat)
    (shared : ∀ r ∈ f, ∀ s ∈ g, ∀ x ∈ support r ∩ support s, x = v) : Shape (f ++ g) := by
  constructor
  · constructor
    · intro r hr
      exact (List.mem_append.mp hr).elim (a.1.1 r) (b.1.1 r)
    · intro r hr s hs different
      rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
      · exact a.1.2 r hr s hs different
      · exact singleton_cap v (shared r hr s hs)
      · rw [Finset.inter_comm]
        exact singleton_cap v (shared s hs r hr)
      · exact b.1.2 r hr s hs different
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    have cross (r s : Clause Nat) (hr : r ∈ g) (hs : s ∈ f)
        (x : Nat) (hx : x ∈ support r ∩ support s) : x = v :=
      shared s hs r hr x (by simpa only [Finset.inter_comm] using hx)
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs <;>
      rcases List.mem_append.mp ht with ht | ht
    · exact a.2 r hr s hs t ht rs st tr x hx y hy z hz
    · exact .inr (.inl ((shared s hs t ht y hy).trans (cross t r ht hr z hz).symm))
    · exact .inl ((shared r hr s hs x hx).trans (cross s t hs ht y hy).symm)
    · exact .inr (.inr ((cross t r ht hr z hz).trans (shared r hr s hs x hx).symm))
    · exact .inr (.inr ((shared t ht r hr z hz).trans (cross r s hr hs x hx).symm))
    · exact .inl ((cross r s hr hs x hx).trans (shared s hs t ht y hy).symm)
    · exact .inr (.inl ((cross s t hs ht y hy).trans (shared t ht r hr z hz).symm))
    · exact b.2 r hr s hs t ht rs st tr x hx y hy z hz

theorem Shape.relabel {f : CNF Nat} {name : Nat → Nat} (h : Shape f)
    (inj : Function.Injective name) : Shape (f.relabel name) := by
  refine ⟨LinearEncoding.relabel_linear h.1 inj,?_⟩
  intro r hr s hs t ht rs st tr x hx y hy z hz
  obtain ⟨r,fromR,rfl⟩ := List.mem_map.mp hr
  obtain ⟨s,fromS,rfl⟩ := List.mem_map.mp hs
  obtain ⟨t,fromT,rfl⟩ := List.mem_map.mp ht
  have pull (r s : Clause Nat) {v : Nat} (h : v ∈ support (r.relabel name) ∩ support (s.relabel name)) :
      ∃ u ∈ support r ∩ support s, name u = v := by
    rwa [LinearEncoding.support_relabel,LinearEncoding.support_relabel,← Finset.image_inter _ _ inj,
      Finset.mem_image] at h
  obtain ⟨u,hu,rfl⟩ := pull r s hx
  obtain ⟨v,hv,rfl⟩ := pull s t hy
  obtain ⟨w,hw,rfl⟩ := pull t r hz
  have low := h.2 r fromR s fromS t fromT
    (fun eq => rs (congrArg (Clause.relabel name) eq))
    (fun eq => st (congrArg (Clause.relabel name) eq))
    (fun eq => tr (congrArg (Clause.relabel name) eq)) u hu v hv w hw
  exact low.imp (congrArg name) (fun x => x.imp (congrArg name) (congrArg name))

structure Gadget where
  formula : CNF Nat
  port : Literal Nat
  bound : Nat
  shape : Shape formula
  live : formula.Satisfiable
  forced : ∀ a : Nat → Bool, formula.eval a = true → port.eval a = false
  range : ∀ v ∈ formula.vars, v < bound
  portBound : port.1 < bound

private theorem critical_tail {f : CNF Nat} (dead : ¬ f.Satisfiable) :
    ∃ r : Clause Nat, ∃ g : CNF Nat, r :: g ⊆ f ∧ g.Satisfiable ∧ ¬CNF.Satisfiable (r :: g) := by
  classical
  induction f with
  | nil => exact (dead ⟨fun _ => false,rfl⟩).elim
  | cons r g ih =>
    by_cases sat : CNF.Satisfiable g
    · exact ⟨r,g,fun _ h => h,sat,dead⟩
    · obtain ⟨c,q,sub,yes,no⟩ := ih sat
      exact ⟨c,q,fun _ h => List.mem_cons_of_mem _ (sub h),yes,no⟩

theorem gadget_exists : Nonempty Gadget := by
  obtain ⟨f,linear,triangle,dead⟩ := Witness.exists_unsat
  obtain ⟨r,g,sub,live,bad⟩ := critical_tail dead
  have listed : r ∈ f := sub List.mem_cons_self
  have notEmpty : r ≠ [] := by
    intro eq
    have len := (linear.1 r listed).1
    simp [eq] at len
  obtain ⟨p,tail,rfl⟩ := List.exists_cons_of_ne_nil notEmpty
  let bound := max p.1 (g.vars.toFinset.sup id) + 1
  refine ⟨⟨g,p,bound,(Shape.subset ⟨linear,triangle⟩ (fun _ hr => sub (List.mem_cons_of_mem _ hr))),
    live,?_,?_,?_⟩⟩
  · intro a model
    apply Bool.eq_false_iff.mpr
    intro good
    have rowGood : Clause.eval a (p :: tail) = true := by simp [Clause.eval_cons,good]
    exact bad ⟨a,by simp [CNF.eval_cons,rowGood,model]⟩
  · intro v hv
    have le : v ≤ g.vars.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hv)
    exact Nat.lt_succ_of_le (le.trans (Nat.le_max_right ..))
  · exact Nat.lt_succ_of_le (Nat.le_max_left ..)

def freshName (g : Gadget) (k t : Nat) : Nat := 4*(g.bound*k+t)+3

theorem newName_tag (g : Gadget) (k t : Nat) : freshName g k t % 4 = 3 := by
  unfold freshName
  omega

theorem freshName_injective (g : Gadget) (k : Nat) : Function.Injective (freshName g k) := by
  intro v w same
  unfold freshName at same
  omega

theorem freshName_decode (g : Gadget) (k : Nat) {t : Nat} (inside : t < g.bound) :
    (freshName g k t / 4) / g.bound = k ∧ (freshName g k t / 4) % g.bound = t := by
  have q : freshName g k t / 4 = g.bound*k+t := by unfold freshName; omega
  have positive := (Nat.zero_le g.port.1).trans_lt g.portBound
  simp only [q,Nat.mul_add_div positive,Nat.div_eq_of_lt inside,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt inside,and_self]

theorem freshName_eq {g : Gadget} {k l t u : Nat} (ht : t < g.bound) (hu : u < g.bound)
    (eq : freshName g k t = freshName g l u) : k = l ∧ t = u := by
  have left := freshName_decode g k ht
  have right := freshName_decode g l hu
  rw [eq] at left
  exact ⟨left.1.symm.trans right.1,left.2.symm.trans right.2⟩

def pad (g : Gadget) (k : Nat) : CNF Nat := g.formula.relabel (freshName g k)

theorem pad_shape (g : Gadget) (k : Nat) : Shape (pad g k) :=
  g.shape.relabel (freshName_injective g k)

theorem pad_names {g : Gadget} {k v : Nat} {r : Clause Nat}
    (listed : r ∈ pad g k) (member : v ∈ support r) : ∃ t < g.bound, v = freshName g k t := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
  rw [LinearEncoding.support_relabel] at member
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp member
  obtain ⟨l,hl,eq⟩ := support_mem.mp ht
  have seen : t ∈ g.formula.vars := CNF.mem_vars.mpr ⟨q,hq,l.2,by
    obtain ⟨x,b⟩ := l
    change x = t at eq
    subst x
    exact hl⟩
  exact ⟨t,g.range t seen,rfl⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
