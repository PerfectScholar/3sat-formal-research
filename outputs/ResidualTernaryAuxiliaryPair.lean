import ResidualSelectorJointProjection

/-! Two private bits suffice for an exact ternary disjunction. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor (Assignment)
open PhaseJoin.AffineRows (Eqn)
open PhaseJoin.AffineDenialFusion (Query)
open PhaseJoin.AffinePropagationBarrier (original selector pickLiteral pick_exact lifted)
open PhaseJoin.AffinePropagationBarrier.Joint (selectName selectName_original selectName_selectors)

def chooseU (x y : Bool) : Bool := if y then x else true

def chooseV (x y : Bool) : Bool := chooseU x y ^^ x

def Gadget (x y z u v : Bool) : Prop := (u ^^ v) = x ∧ (y || u) = true ∧ (z || !v) = true

theorem witnesses (x y z : Bool) (sat : (x || y || z) = true) :
    Gadget x y z (chooseU x y) (chooseV x y) := by
  cases x <;> cases y <;> cases z <;> simp_all [Gadget,chooseU,chooseV]

theorem reflects (x y z u v : Bool) (model : Gadget x y z u v) : (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> simp_all [Gadget]

theorem gadget_exact (x y z : Bool) : (∃ u v, Gadget x y z u v) ↔ (x || y || z) = true :=
  ⟨fun ⟨u,v,h⟩ => reflects x y z u v h,fun h => ⟨_,_,witnesses x y z h⟩⟩

def affineRow (p : Clause Nat × Nat) : Eqn :=
  let x := pickLiteral p.1 0
  ⟨[original x.1,selector p.2 0,selector p.2 1],!x.2⟩

def positiveLink (p : Clause Nat × Nat) : Clause Nat :=
  [lifted (pickLiteral p.1 1),(selector p.2 0,true)]

def negativeLink (p : Clause Nat × Nat) : Clause Nat :=
  [lifted (pickLiteral p.1 2),(selector p.2 1,false)]

def links (p : Clause Nat × Nat) : CNF Nat := [positiveLink p,negativeLink p]

def encode (f : CNF Nat) : Query := (f.zipIdx.map affineRow,f.zipIdx.flatMap links)

theorem parity_eval (s sign u v : Bool) :
    (s ^^ (u ^^ v)) = !sign ↔ (u ^^ v) = (s == sign) := by
  cases s <;> cases sign <;> cases u <;> cases v <;> decide

theorem local_exact (p : Clause Nat × Nat) (b : Assignment) :
    (affineRow p).Holds b ∧ (links p).eval b = true ↔
      Gadget ((pickLiteral p.1 0).eval (b ∘ original)) ((pickLiteral p.1 1).eval (b ∘ original))
        ((pickLiteral p.1 2).eval (b ∘ original)) (b (selector p.2 0)) (b (selector p.2 1)) := by
  have parity : (affineRow p).Holds b ↔
      (b (selector p.2 0) ^^ b (selector p.2 1)) = (pickLiteral p.1 0).eval (b ∘ original) := by
    simpa only [affineRow,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,Bool.add_eq_xor,Literal.eval,Function.comp_apply] using
      parity_eval (b (original (pickLiteral p.1 0).1)) (pickLiteral p.1 0).2
        (b (selector p.2 0)) (b (selector p.2 1))
  simp [parity,Gadget,links,positiveLink,negativeLink,lifted,CNF.eval_cons,Clause.eval_cons,Literal.eval,
    Function.comp_apply]

private theorem encode_eval (f : CNF Nat) (b : Assignment) : PhaseJoin.AffineUnitPropagation.Holds (encode f) b ↔
    ∀ p ∈ f.zipIdx, (affineRow p).Holds b ∧ (links p).eval b = true := by
  simp only [PhaseJoin.AffineUnitPropagation.Holds,encode,AffineSystem.Holds,List.forall_mem_map,
    CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  constructor
  · intro h p hp
    exact ⟨h.1 p hp,h.2 p hp⟩
  · intro h
    exact ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩

private def chosen (c : Clause Nat) (a : Assignment) : Bool × Bool × Bool :=
  let x := (pickLiteral c 0).eval a
  let y := (pickLiteral c 1).eval a
  (chooseU x y,chooseV x y,false)

def extend (f : CNF Nat) (a : Assignment) : Assignment := selectName a fun i => chosen (f.getD i []) a

theorem extend_original (f : CNF Nat) (a : Assignment) : extend f a ∘ original = a :=
  selectName_original _ _

private theorem extend_aux {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) (a : Assignment) :
    (extend f a (selector p.2 0),extend f a (selector p.2 1),extend f a (selector p.2 2)) = chosen p.1 a := by
  obtain ⟨c,i⟩ := p
  obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
  have get : f.getD i [] = c := (List.getD_eq_getElem _ _ hi).trans eq.symm
  simpa only [extend,get] using selectName_selectors a (fun j => chosen (f.getD j []) a) i

private theorem indexed_of_mem {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) : ∃ i, (c,i) ∈ f.zipIdx := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have slot : i < f.zipIdx.length := by simpa using hi
  exact ⟨i,by simpa using (List.getElem_mem slot)⟩

set_option maxHeartbeats 1200000 in
theorem pointwise (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (a : Assignment) :
    (∃ b, b ∘ original = a ∧ PhaseJoin.AffineUnitPropagation.Holds (encode f) b) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,rfl,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨i,indexed⟩ := indexed_of_mem hc
    rw [pick_exact _ (valid c hc).1 (valid c hc).2]
    exact reflects _ _ _ _ _ ((local_exact _ _).mp ((encode_eval f b).mp model _ indexed))
  · intro model
    refine ⟨extend f a,extend_original f a,(encode_eval _ _).mpr ?_⟩
    intro p hp
    obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
    have hc : p.1 ∈ f := eq.symm ▸ (List.getElem_mem hi)
    have ok := (CNF.eval_eq_true_iff ..).mp model p.1 hc
    rw [pick_exact _ (valid _ hc).1 (valid _ hc).2] at ok
    apply (local_exact _ _).mpr
    have aux := extend_aux hp a
    rw [extend_original,
      show extend f a (selector p.2 0) = (chosen p.1 a).1 from congrArg Prod.fst aux,
      show extend f a (selector p.2 1) = (chosen p.1 a).2.1 from congrArg (fun s => s.2.1) aux]
    exact witnesses _ _ _ ok

theorem sat_iff (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    PhaseJoin.AffineClauseVolume.Satisfiable (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b ∘ original,(pointwise f valid _).mp ⟨b,rfl,h⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨b,_,hb⟩ := (pointwise f valid a).mpr h
    exact ⟨b,hb⟩

theorem private_names (i j k l v : Nat) (hk : k ≤ 1) (hl : l ≤ 1) :
    selector i k ≠ original v ∧ (selector i k = selector j l ↔ i = j ∧ k = l) := by
  unfold selector original
  omega

theorem counts (f : CNF Nat) : (encode f).1.length = f.length ∧ (encode f).2.length = 2 * f.length := by
  simp [encode,List.length_flatMap,links]
  omega

theorem widths (f : CNF Nat) :
    (∀ e ∈ (encode f).1, e.vars.length = 3) ∧ (∀ r ∈ (encode f).2, r.length = 2) := by
  constructor
  · intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    rfl
  · intro r hr
    obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp hr
    have cases' : r = positiveLink p ∨ r = negativeLink p := by simpa [links] using hit
    rcases cases' with rfl | rfl <;> rfl

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair
