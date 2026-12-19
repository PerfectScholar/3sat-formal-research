import ResidualParityReach

/-! Anchors identify exactly their components. Closed walks can contradict any orientation. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL

theorem xor_cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem xor_flip (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem not_self_neg (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem opposite_of_ne (a b : Bool) : a ≠ b → (!a) = b := by
  cases a <;> cases b <;> decide

theorem edge_step {edges : List Edge} {u v : Nat} {k : Bool}
    (used : (u,v,k) ∈ edges) (b : Bool) : adjacent edges (u,b) (v,b ^^ k) = true := by
  apply (adjacent_iff ..).mpr
  exact Or.inl (by simpa only [xor_cancel] using used)

theorem shiftStep {edges : List Edge} {a b : Mark}
    (step : adjacent edges a b = true) (s : Bool) :
    adjacent edges (a.1,s) (b.1,s ^^ (a.2 ^^ b.2)) = true := by
  apply (adjacent_iff ..).mpr
  simpa only [xor_cancel] using (adjacent_iff ..).mp step

private theorem anchors_active (p : Problem) : p.2 ⊆ states p :=
  fun a ha => anchor_live ha a.2

def NameAnchored (p : Problem) (v : Nat) : Prop := ∃ b : Bool, (v,b) ∈ anchored p

def Component (p : Problem) (r v : Nat) : Prop :=
  ∃ b : Bool, Reach p.1 [(r,false)] (v,b)

theorem component_root (p : Problem) (r : Nat) : Component p r r :=
  ⟨false,Reach.start (by simp)⟩

private theorem component_step {p : Problem} {r : Nat} {a b : Mark}
    (hit : Component p r a.1) (step : adjacent p.1 a b = true) : Component p r b.1 := by
  obtain ⟨s,path⟩ := hit
  exact ⟨_,Reach.step path (shiftStep step s)⟩

theorem component_edge {p : Problem} {root u v : Nat} {k : Bool} (e : (u,v,k) ∈ p.1) :
    Component p root u ↔ Component p root v := by
  have adjacent := edge_step e false
  exact ⟨fun h => component_step h adjacent,fun h => component_step h (adjacent_symm adjacent)⟩

private theorem anchored_back {p : Problem} {root : Nat} {a : Mark}
    (path : Reach p.1 [(root,false)] a) : NameAnchored p a.1 → NameAnchored p root := by
  induction path with
  | start hit =>
    have eq := List.mem_singleton.mp hit
    rw [eq]
    exact id
  | @step a b _ edge ih =>
    rintro ⟨s,known⟩
    exact ih ⟨_,closure_closed (anchors_active p) known (shiftStep (adjacent_symm edge) s)⟩

theorem unanchored_component {p : Problem} {root : Nat} (noAnchor : ¬ NameAnchored p root) :
    ∀ a ∈ p.2, ¬ Component p root a.1 := by
  intro a use ⟨_,path⟩
  exact noAnchor (anchored_back path ⟨a.2,(closure_exact (anchors_active p) a).mpr (Reach.start use)⟩)

theorem flip_component {p : Problem} {m : Nat → Bool} (model : Solves p m) {root : Nat}
    (noAnchor : ¬ NameAnchored p root) :
    ∃ n, Solves p n ∧ n root = !m root := by
  classical
  let n (v : Nat) := if Component p root v then !m v else m v
  refine ⟨n,⟨?_,?_⟩,by simp [n,component_root]⟩
  · rintro ⟨u,v,k⟩ use
    have eq := model.1 (u,v,k) use
    have same := component_edge (root := root) use
    change (n u ^^ n v) = k
    by_cases left : Component p root u
    · simpa [n,left,same.mp left,xor_flip] using eq
    · have right : ¬ Component p root v := fun hit => left (same.mpr hit)
      simpa [n,left,right] using eq
  · intro a ha
    simpa [n,unanchored_component noAnchor a ha] using model.2 a ha

theorem identifiable_iff {p : Problem} (consistent : ∃ m, Solves p m) (v : Nat) :
    (∀ m n, Solves p m → Solves p n → m v = n v) ↔ NameAnchored p v := by
  constructor
  · intro always
    by_contra no
    obtain ⟨m,ms⟩ := consistent
    obtain ⟨n,ns,flip⟩ := flip_component ms no
    exact not_self_neg (m v) ((always m n ms ns).trans flip)
  · rintro ⟨b,seen⟩ m n ms ns
    exact (anchored_forces ms seen).trans (anchored_forces ns seen).symm

def selfConflict (p : Problem) : Bool :=
  (states p).any fun a => (closure p [a]).contains (a.1,!a.2)

theorem selfConflict_iff (p : Problem) : selfConflict p = true ↔
    ∃ a ∈ states p, Reach p.1 [a] (a.1,!a.2) := by
  constructor
  · intro hit
    obtain ⟨a,live,found⟩ := List.any_eq_true.mp hit
    exact ⟨a,live,(closure_exact (by simpa) _).mp (List.contains_iff_mem.mp found)⟩
  · rintro ⟨a,live,path⟩
    exact List.any_eq_true.mpr ⟨a,live,List.contains_iff_mem.mpr ((closure_exact (by simpa) _).mpr path)⟩

theorem selfConflict_no_model {p : Problem} (bad : selfConflict p = true) :
    ¬ ∃ m, Solves p m := by
  rintro ⟨m,model⟩
  obtain ⟨a,_,path⟩ := (selfConflict_iff ..).mp bad
  have no (n : Nat → Bool) (eqs : ∀ e ∈ p.1, (n e.1 ^^ n e.2.1) = e.2.2)
      (start : n a.1 = a.2) : False := by
    have h : n a.1 = !a.2 := reach_forces eqs (by simpa using start) path
    exact not_self_neg a.2 (start.symm.trans h)
  by_cases h : m a.1 = a.2
  · exact no m model.1 h
  · apply no (fun v => !m v)
    · intro e he
      exact (xor_flip ..).trans (model.1 e he)
    · exact opposite_of_ne _ _ h

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.identifiable_iff
#print axioms CanonicalResidual.ParityReach.selfConflict_no_model
