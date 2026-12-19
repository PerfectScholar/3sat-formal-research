import ResidualNAEQuadraticCliqueFourSpectrum
import ResidualNAEQuadraticCliquePortPartition

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Iteration (evalInteger)
open TripleBoundary (pairOptions pair_read)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup expand)

set_option maxHeartbeats 2700000

def Ordered (p : Ports) : Prop := p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2

def portNames (p : Ports) : List Nat := [p.1,p.2.1,p.2.2.1,p.2.2.2]

def IsConditionalMinimum (p : Ports) (s : State) (xs : List Coupling) (m : Int) : Prop :=
  (∃ a, agreement p a = s ∧ evalInteger xs a = m) ∧ ∀ a, agreement p a = s → m ≤ evalInteger xs a

def identification (p : Ports) (s : State) : Table :=
  [(p.2.1,(p.1,!s.1)),(p.2.2.1,(p.1,!s.2.1)),(p.2.2.2,(p.1,!s.2.2))]

def conditioned (p : Ports) (s : State) (xs : List Coupling) : Energy :=
  Budget.transport (identification p s) (0,xs)

private theorem expand_first {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    expand (identification p s) a p.1 = a p.1 := by
  simp [expand,lookup,identification,Nat.ne_of_gt h.1,Nat.ne_of_gt (h.1.trans h.2.1),
    Nat.ne_of_gt (h.1.trans (h.2.1.trans h.2.2))]

private theorem expand_second (p : Ports) (s : State) (a : Nat → Bool) :
    expand (identification p s) a p.2.1 = (a p.1 ^^ !s.1) := by
  simp [expand,lookup,identification]

private theorem expand_third {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    expand (identification p s) a p.2.2.1 = (a p.1 ^^ !s.2.1) := by
  simp [expand,lookup,identification,Nat.ne_of_lt h.2.1]

private theorem expand_fourth {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    expand (identification p s) a p.2.2.2 = (a p.1 ^^ !s.2.2) := by
  simp [expand,lookup,identification,Nat.ne_of_lt (h.2.1.trans h.2.2),Nat.ne_of_lt h.2.2]

private theorem expand_agreement {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    agreement p (expand (identification p s) a) = s := by
  unfold agreement
  rw [expand_first h,expand_second,expand_third h,expand_fourth h]
  rcases s with ⟨x,y,z⟩
  cases a p.1 <;> cases x <;> cases y <;> cases z <;> rfl

private theorem expand_fixed {p : Ports} {s : State} {a : Nat → Bool} (h : Ordered p) (state : agreement p a = s) :
    expand (identification p s) a = a := by
  have bit (x y : Bool) : (x ^^ !(x == y)) = y := by cases x <;> cases y <;> rfl
  funext v
  by_cases y : v = p.2.1
  · rw [y,expand_second,← state]
    exact bit _ _
  · by_cases z : v = p.2.2.1
    · rw [z,expand_third h,← state]
      exact bit _ _
    · by_cases w : v = p.2.2.2
      · rw [w,expand_fourth h,← state]
        exact bit _ _
      · simp [expand,lookup,identification,Ne.symm y,Ne.symm z,Ne.symm w]

def localCost (clauses : Nat) (p : Ports) (s : State) (xs : List Coupling) : Option Int :=
  let c := conditioned p s xs
  (Articulation.minimum clauses c.2).map (· - c.1)

theorem local_cost_exact {clauses : Nat} {p : Ports} (ordered : Ordered p) {s : State} {xs : List Coupling} {v : Int}
    (answer : localCost clauses p s xs = some v) : IsConditionalMinimum p s xs v := by
  let c := conditioned p s xs
  change (Articulation.minimum clauses c.2).map (· - c.1) = some v at answer
  cases got : Articulation.minimum clauses c.2 with
  | none => simp [got] at answer
  | some k =>
    have hv : k - c.1 = v := by simpa only [got,Option.map_some,Option.some.injEq] using answer
    have canon : Fixed.Canonical c.2 := Fixed.transport_canonical ..
    obtain ⟨⟨a,exactA⟩,lower⟩ := Articulation.minimum_exact canon got
    have exactValue (w : Nat → Bool) : evalInteger xs (expand (identification p s) w) = evalInteger c.2 w - c.1 :=
      PairBoundary.transported_value (identification p s) xs w
    refine ⟨⟨expand (identification p s) a,expand_agreement ordered a,by rw [exactValue,exactA,hv]⟩,?_⟩
    intro b hb
    have read := exactValue b
    rw [expand_fixed ordered hb] at read
    have bound := lower b
    omega

def slice (clauses : Nat) (p : Ports) (b : Bool) (xs : List Coupling) : Option TripleBoundary.Profile :=
  pairOptions (localCost clauses p (b,false,false) xs)
    (pairOptions (localCost clauses p (b,false,true) xs)
      (pairOptions (localCost clauses p (b,true,false) xs) (localCost clauses p (b,true,true) xs)))

def profile (clauses : Nat) (p : Ports) (xs : List Coupling) : Option Profile :=
  pairOptions (slice clauses p false xs) (slice clauses p true xs)

private theorem slice_exact {clauses : Nat} {p : Ports} (ordered : Ordered p) {b : Bool} {xs : List Coupling}
    {m : TripleBoundary.Profile} (h : slice clauses p b xs = some m) (s : TripleBoundary.State) :
    IsConditionalMinimum p (b,s) xs (TripleBoundary.read m s) := by
  obtain ⟨a,r⟩ := pair_read h
  obtain ⟨c,r⟩ := pair_read r
  obtain ⟨d,e⟩ := pair_read r
  rcases s with ⟨_ | _,_ | _⟩
  · exact local_cost_exact ordered a
  · exact local_cost_exact ordered c
  · exact local_cost_exact ordered d
  · exact local_cost_exact ordered e

theorem profile_exact {clauses : Nat} {p : Ports} (ordered : Ordered p) {xs : List Coupling} {m : Profile}
    (h : profile clauses p xs = some m) (s : State) : IsConditionalMinimum p s xs (read m s) := by
  obtain ⟨a,b⟩ := pair_read h
  rcases s with ⟨_ | _,t⟩
  · exact slice_exact ordered a t
  · exact slice_exact ordered b t

theorem profile_parity {clauses : Nat} {p : Ports} (ordered : Ordered p) {xs : List Coupling} {m : Profile}
    (h : profile clauses p xs = some m) : UniformParity m := by
  intro s
  obtain ⟨a,_,ha⟩ := (profile_exact ordered h s).1
  obtain ⟨b,_,hb⟩ := (profile_exact ordered h (false,false,false)).1
  have parity := PairBoundary.Summary.eval_parity xs a b
  rw [ha,hb] at parity
  exact parity

def pieces (p : Ports) (xs : List Coupling) : Articulation.Blocks := PortPartition.pieces (portNames p) xs

private def pins (p : Ports) (s : State) (v : Nat) : Bool :=
  if v = p.2.1 then !s.1 else if v = p.2.2.1 then !s.2.1 else if v = p.2.2.2 then !s.2.2 else false

private theorem agreement_of_pins {p : Ports} (ordered : Ordered p) {s : State} {a : Nat → Bool}
    (h : ∀ v ∈ portNames p, a v = pins p s v) : agreement p a = s := by
  have a₁ := h p.1 (by simp [portNames])
  have a₂ := h p.2.1 (by simp [portNames])
  have a₃ := h p.2.2.1 (by simp [portNames])
  have a₄ := h p.2.2.2 (by simp [portNames])
  rw [agreement,a₁,a₂,a₃,a₄]
  simp [pins,Nat.ne_of_lt ordered.1,Nat.ne_of_lt (ordered.1.trans ordered.2.1),
    Nat.ne_of_lt (ordered.1.trans (ordered.2.1.trans ordered.2.2)),Nat.ne_of_gt ordered.2.1,
    Nat.ne_of_gt ordered.2.2,Nat.ne_of_gt (ordered.2.1.trans ordered.2.2)]

theorem agreement_surjective {p : Ports} (ordered : Ordered p) (s : State) :
    ∃ a, agreement p a = s :=
  ⟨pins p s,agreement_of_pins ordered (fun _ _ => rfl)⟩

private theorem orient_pins {p : Ports} (ordered : Ordered p) {s : State} {a : Nat → Bool}
    (h : agreement p a = s) : ∀ v ∈ portNames p, PortPartition.orient p.1 a v = pins p s v := by
  have bit (x y : Bool) : (y ^^ x) = !(x == y) := by cases x <;> cases y <;> rfl
  intro v used
  simp only [portNames,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · simp [PortPartition.orient,pins,Nat.ne_of_lt ordered.1,Nat.ne_of_lt (ordered.1.trans ordered.2.1),
      Nat.ne_of_lt (ordered.1.trans (ordered.2.1.trans ordered.2.2))]
  · rw [← h]
    simp only [pins,ite_true,PortPartition.orient,agreement,bit]
  · rw [← h]
    simp [pins,Nat.ne_of_gt ordered.2.1,PortPartition.orient,agreement,bit]
  · rw [← h]
    simp [pins,Nat.ne_of_gt (ordered.2.1.trans ordered.2.2),Nat.ne_of_gt ordered.2.2,PortPartition.orient,agreement,bit]

theorem realize_piece_values {p : Ports} (ordered : Ordered p) {xs : List Coupling} {s : State}
    {cost : List Coupling → Int} (h : ∀ ys ∈ pieces p xs, ∃ a, agreement p a = s ∧ evalInteger ys a = cost ys) :
    ∃ a, agreement p a = s ∧ evalInteger xs a = ((pieces p xs).map cost).sum := by
  have each (ys : List Coupling) (hy : ys ∈ PortPartition.pieces (portNames p) xs) :
      ∃ a, (∀ v ∈ portNames p,a v = pins p s v) ∧ evalInteger ys a = cost ys := by
    obtain ⟨a,state,eq⟩ := h ys hy
    exact ⟨PortPartition.orient p.1 a,orient_pins ordered state,by rw [PortPartition.orient_value,eq]⟩
  obtain ⟨a,fixed,read⟩ := PortPartition.realize each
  exact ⟨a,agreement_of_pins ordered fixed,read⟩

#print axioms local_cost_exact
#print axioms profile_exact
#print axioms profile_parity
#print axioms realize_piece_values

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
