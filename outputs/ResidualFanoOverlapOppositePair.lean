import ResidualFanoOverlapPhaseCofactorSaturationNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair

open Cslib.Logic.PL Cslib.Complexity
open Projection (packet equations triangles)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Feedback (Base)

set_option maxHeartbeats 1650000

abbrev Split := Nat × Nat × Nat × Nat
abbrev Query := GuardImplicationTable.Oracle × Located

def splits (s : Site) : List Split :=
  let ((x,y,z),w,_,_,_) := s
  [(x,y,z,w),(x,z,y,w),(x,w,y,z),(y,z,x,w),(y,w,x,z),(z,w,x,y)]

def opposite (q : GuardImplicationTable.Oracle × (Nat × Nat)) : Bool :=
  GuardImplicationTable.precedes q.1 (q.2.1,false) (q.2.2,true) &&
    GuardImplicationTable.precedes q.1 (q.2.1,true) (q.2.2,false)

def choose (q : Query) : Option Split :=
  (splits q.2.1).find? (fun s => opposite (q.1,s.1,s.2.1))

def pairRows (q : Nat × Nat) : CNF Nat :=
  [[(q.1,false),(q.2,false)],[(q.1,true),(q.2,true)]]

def reduced (g : Nat) (s : Split) : CNF Nat :=
  pairRows (g,s.2.2.1) ++ pairRows (g,s.2.2.2)

def fragment (q : Query) : CNF Nat :=
  match choose q with
  | none => packet q.2.1
  | some s => reduced q.2.2 s

def fragments (q : GuardImplicationTable.Oracle × List Located) : CNF Nat :=
  q.2.flatMap (fun p => fragment (q.1,p))

def compile (q : Base) : CNF Nat :=
  let base := frame q
  base ++ fragments (GuardImplicationTable.build (HornHull.binaryPart base),q.2)

def prepare (f : CNF Nat) : CNF Nat :=
  let ss := catalog f
  compile (exterior (f,ss),locate ss)

def decidePrepared (f : CNF Nat) : Option Bool :=
  if ClauseMinimum.narrow f then some (TwoSAT.solve f) else Feedback.Cofactor.Saturation.solve f

def solve (f : CNF Nat) : Option Bool := decidePrepared (prepare f)

theorem opposite_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (u v : Nat) :
    opposite (GuardImplicationTable.build f,u,v) = true ↔
      ∀ a, f.eval a = true → a u ≠ a v := by
  simp only [opposite,Bool.and_eq_true,GuardImplicationTable.precedes_exact width,
    GuardAnchorOrder.Precedes,Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨lo,hi⟩ a model
    cases bit : a u
    · have other := lo a model bit
      simp [other]
    · have other := hi a model bit
      simp [other]
  · intro rules
    constructor
    · intro a model bit
      have different := rules a model
      cases b : a v <;> simp_all
    · intro a model bit
      have different := rules a model
      cases b : a v <;> simp_all

theorem pairRows_exact (a : Nat → Bool) (u v : Nat) :
    (pairRows (u,v)).eval a = true ↔ a u ≠ a v := by
  cases x : a u <;> cases y : a v <;>
    simp [pairRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]

theorem reduced_exact (a : Nat → Bool) (g : Nat) (s : Split) :
    (reduced g s).eval a = true ↔ a g ≠ a s.2.2.1 ∧ a g ≠ a s.2.2.2 := by
  rw [reduced,CNF.eval_append,Bool.and_eq_true,pairRows_exact,pairRows_exact]

private def within (g a b c d : Bool) : Prop :=
  (a ≠ g ∨ b ≠ g) ∧ (c ≠ g ∨ d ≠ g) ∧ (a ≠ g ∨ c ≠ g) ∧
    (b ≠ g ∨ d ≠ g) ∧ (a ≠ g ∨ d ≠ g) ∧ (b ≠ g ∨ c ≠ g)

private theorem reorder (g x y z w : Bool) :
    (within g x y z w ↔ within g x z y w) ∧
    (within g x y z w ↔ within g x w y z) ∧
    (within g x y z w ↔ within g y z x w) ∧
    (within g x y z w ↔ within g y w x z) ∧
    (within g x y z w ↔ within g z w x y) := by
  unfold within
  tauto

private theorem split_shape {s : Site} {t : Split} (placed : t ∈ splits s) (a : Nat → Bool) :
    (packet s).eval a = true ↔ (equations s).eval a = true ∧
      within (a (anchor s)) (a t.1) (a t.2.1) (a t.2.2.1) (a t.2.2.2) := by
  have sorted : (packet s).eval a = true ↔ (equations s).eval a = true ∧
      within (a (anchor s)) (a s.1.1) (a s.1.2.1) (a s.1.2.2) (a s.2.1) := by
    simp only [packet_pairs,triangles,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,within]
  rw [sorted]
  apply and_congr Iff.rfl
  have h := reorder (a (anchor s)) (a s.1.1) (a s.1.2.1) (a s.1.2.2) (a s.2.1)
  simp only [splits,List.mem_cons,List.not_mem_nil,or_false] at placed
  rcases placed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

private theorem complemented (g a b c d : Bool) (op : a ≠ b) :
    within g a b c d ↔ g ≠ c ∧ g ≠ d := by
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [within]

theorem replacement_exact {s : Site} {t : Split} (placed : t ∈ splits s)
    {a : Nat → Bool} {g : Nat} (same : a g = a (anchor s)) (ports : (equations s).eval a = true)
    (op : a t.1 ≠ a t.2.1) : (reduced g t).eval a = true ↔ (packet s).eval a = true := by
  rw [reduced_exact,split_shape placed,same,complemented _ _ _ _ _ op,ports]
  simp

theorem same_pair_exact {s : Site} {t : Split} (placed : t ∈ splits s)
    {a : Nat → Bool} {g : Nat} (same : a g = a (anchor s)) (ports : (equations s).eval a = true)
    (equal : a t.1 = a t.2.1) :
    (packet s).eval a = true ↔ a g ≠ a t.1 ∧ (a t.2.2.1 ≠ a g ∨ a t.2.2.2 ≠ a g) := by
  have counted (g x y z : Bool) : within g x x y z ↔ g ≠ x ∧ (y ≠ g ∨ z ≠ g) := by
    unfold within
    cases g <;> cases x <;> cases y <;> cases z <;> decide
  rw [split_shape placed,ports,← same,← equal,counted]
  simp

theorem choose_covered {q : Query} {s : Split} (offered : s ∈ splits q.2.1)
    (proved : opposite (q.1,s.1,s.2.1) = true) : (choose q).isSome = true := by
  cases answer : choose q with
  | none =>
    have missing := List.find?_eq_none.mp (show (splits q.2.1).find? _ = none from answer)
    exact (missing s offered proved).elim
  | some v => rfl

theorem fragment_exact {q : Base} {p : Located} (seen : p ∈ q.2) {a : Nat → Bool}
    (kept : (frame q).eval a = true) :
    (fragment (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p)).eval a = true ↔
      (packet p.1).eval a = true := by
  let query : Query := (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p)
  change (fragment query).eval a = true ↔ _
  unfold fragment
  cases found : choose query with
  | none => rfl
  | some s =>
    have chosen : (splits p.1).find? (fun t => opposite (query.1,t.1,t.2.1)) = some s := found
    have shape := List.mem_of_find?_eq_some chosen
    have op := List.find?_some chosen
    have width := Obstruction.binary_width (frame q)
    have bin : (HornHull.binaryPart (frame q)).eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r h => (CNF.eval_eq_true_iff ..).mp kept r (List.mem_filter.mp h).1)
    have diff := (opposite_exact width s.1 s.2.1).mp op a bin
    obtain ⟨same,ports⟩ := frame_has_tie kept seen
    exact replacement_exact shape same ports diff

theorem compile_exact (outer : CNF Nat) (sites : List Site) (a : Nat → Bool) :
    (compile (outer,locate sites)).eval a = true ↔
      outer.eval a = true ∧ ∀ s ∈ sites,(packet s).eval a = true := by
  simp only [compile,CNF.eval_append,Bool.and_eq_true,fragments,CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨base,h⟩
    have head := base
    change (outer ++ (locate sites).flatMap tie).eval a = true at head
    rw [CNF.eval_append,Bool.and_eq_true] at head
    refine ⟨head.1,?_⟩
    intro s hs
    let p : Located := (s,Batch.representative (network sites) (anchor s))
    have seen : p ∈ locate sites := located_iff.mpr ⟨hs,rfl⟩
    exact (fragment_exact seen base).mp (h p seen)
  · rintro ⟨outside,models⟩
    have kept := Feedback.good_frame outside models
    exact ⟨kept,fun p hp => (fragment_exact hp kept).mpr (models _ (located_iff.mp hp).1)⟩

theorem compile_binary {q : Base} (outside : ∀ r ∈ q.1,r.length ≤ 2)
    (covered : ∀ p ∈ q.2,(choose (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p)).isSome = true) :
    ∀ r ∈ compile q,r.length ≤ 2 := by
  intro r seen
  rcases List.mem_append.mp seen with stays | new
  · rcases List.mem_append.mp stays with old | ties
    · exact outside _ old
    · obtain ⟨_,_,hr⟩ := List.mem_flatMap.mp ties
      exact tie_width hr
  · obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp new
    let query : Query := (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p)
    have status := covered p hp
    change (choose query).isSome = true at status
    change r ∈ fragment query at hr
    cases h : choose query with
    | none => simp [h] at status
    | some s =>
      rw [fragment,h] at hr
      rcases List.mem_append.mp hr with left | right <;>
        simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at *
      · rcases left with rfl | rfl <;> exact Nat.le_refl 2
      · rcases right with rfl | rfl <;> exact Nat.le_refl 2

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (compile_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem decidePrepared_exact {f : CNF Nat} {b : Bool} (hit : decidePrepared f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases narrow : ClauseMinimum.narrow f = true
  · have decision : SignedPacket.decideNarrow f = some b := by
      simpa [decidePrepared,SignedPacket.decideNarrow,narrow] using hit
    exact SignedPacket.decideNarrow_exact decision
  · exact Feedback.Cofactor.Saturation.solve_exact (by simpa [decidePrepared,narrow] using hit)

theorem decidePrepared_binary {f : CNF Nat} (short : ∀ r ∈ f,r.length ≤ 2) :
    decidePrepared f = some (TwoSAT.solve f) := by
  simp [decidePrepared,(ClauseMinimum.narrow_exact _).mpr short]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decidePrepared_exact hit).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair
