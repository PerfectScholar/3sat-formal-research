import ResidualBorrowedStarProjectionSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open PeerMatrix (positive)

set_option maxRecDepth 15000
set_option maxHeartbeats 1350000

def CrossFree (left right : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ x ∈ left, ∀ y ∈ right, a x = false ∨ a y = false

noncomputable def starRows (left right : Finset Nat) (h : Nat) : CNF Nat :=
  (left.toList.map fun x => [(x,false),positive h]) ++
    (right.toList.map fun y => [(h,false),(y,false)])

theorem star_row_count (left right : Finset Nat) (h : Nat) :
    (starRows left right h).length = left.card + right.card := by
  simp [starRows]

private theorem entrance_clause (a : Nat → Bool) (x h : Nat) :
    Clause.eval a [(x,false),positive h] = true ↔ a x = false ∨ a h = true := by
  simp [positive,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

private theorem negative_clause (a : Nat → Bool) (h y : Nat) :
    Clause.eval a [(h,false),(y,false)] = true ↔ a h = false ∨ a y = false := by
  simp [Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

theorem star_projection_exact {left right : Finset Nat} {h : Nat} {a : Nat → Bool}
    (newLeft : h ∉ left) (newRight : h ∉ right) :
    (∃ b : Nat → Bool, (starRows left right h).eval b = true ∧ ∀ x, x ≠ h → b x = a x) ↔
      CrossFree left right a := by
  classical
  constructor
  · rintro ⟨b,model,agree⟩ x hx y hy
    have ent := (entrance_clause b x h).mp ((CNF.eval_eq_true_iff ..).mp model _
      (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hx))))
    have out := (negative_clause b h y).mp ((CNF.eval_eq_true_iff ..).mp model _
      (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hy))))
    have hx' : x ≠ h := fun same => newLeft (same ▸ hx)
    have hy' : y ≠ h := fun same => newRight (same ▸ hy)
    rw [agree x hx'] at ent
    rw [agree y hy'] at out
    rcases ent with zero | one
    · exact Or.inl zero
    · exact Or.inr (out.resolve_left (by rw [one]; decide))
  · intro relation
    let b (x : Nat) := if x = h then left.toList.any a else a x
    have agree (x : Nat) (apart : x ≠ h) : b x = a x := by simp [b,apart]
    have atGate : b h = left.toList.any a := by simp [b]
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,agree⟩
    intro r used
    rcases List.mem_append.mp used with i | o
    · obtain ⟨x,xIn,rfl⟩ := List.mem_map.mp i
      have apart : x ≠ h := fun same => newLeft (same ▸ Finset.mem_toList.mp xIn)
      apply (entrance_clause b x h).mpr
      rw [agree x apart,atGate]
      by_cases on : a x = true
      · exact Or.inr (List.any_eq_true.mpr ⟨x,xIn,on⟩)
      · exact Or.inl (Bool.eq_false_iff.mpr on)
    · obtain ⟨y,yIn,rfl⟩ := List.mem_map.mp o
      have apart : y ≠ h := fun same => newRight (same ▸ Finset.mem_toList.mp yIn)
      apply (negative_clause b h y).mpr
      rw [agree y apart,atGate]
      by_cases hit : left.toList.any a = true
      · obtain ⟨x,xIn,on⟩ := List.any_eq_true.mp hit
        exact Or.inr ((relation x (Finset.mem_toList.mp xIn) y (Finset.mem_toList.mp yIn)).resolve_left
          (by rw [on]; decide))
      · exact Or.inl (Bool.eq_false_iff.mpr hit)

private def one (x : Nat) (u : Nat) : Bool := u == x

private def pair (x y : Nat) (u : Nat) : Bool := u == x || u == y

private theorem false_row_literal {a : Nat → Bool} {r : Key} (bad : r.eval a = false)
    {l : Lit} (used : l ∈ r) : l.eval a ≠ true := by
  intro yes
  have contradiction := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Literal.eval_eq_true_iff ..).mp yes⟩
  rw [bad] at contradiction
  exact Bool.false_ne_true contradiction

private theorem separating_literal {x y : Nat} (apart : x ≠ y) {r : Key}
    (passes : r.eval (one x) = true) (fails : r.eval (pair x y) = false) : (y,false) ∈ r := by
  obtain ⟨⟨v,s⟩,used,read⟩ := (Clause.eval_eq_true_iff ..).mp passes
  have isY : v = y := by
    by_contra no
    have same : pair x y v = one x v := by simp [pair,one,no]
    exact false_row_literal fails used ((Literal.eval_eq_true_iff ..).mpr (same.trans read))
  subst v
  have sign : s = false := read.symm.trans (by simp [one,apart.symm])
  subst s
  exact used

private theorem counter_clause {left right : Finset Nat} {f : CNF Nat}
    (separate : ∀ x ∈ left,x ∉ right)
    (exactly : ∀ a : Nat → Bool, f.eval a = true ↔ CrossFree left right a)
    {x y : Nat} (hx : x ∈ left) (hy : y ∈ right) :
    ∃ r ∈ f, (x,false) ∈ r ∧ (y,false) ∈ r ∧ r.eval (pair x y) = false := by
  have different : x ≠ y := fun same => separate x hx (same.symm ▸ hy)
  have fails : f.eval (pair x y) ≠ true := by
    intro sat
    have contra := (exactly _).mp sat x hx y hy
    simp [pair] at contra
  have existsRow : ∃ r ∈ f,r.eval (pair x y) = false := by
    by_contra! no
    apply fails
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases value : r.eval (pair x y)
    · exact (no r hr value).elim
    · rfl
  obtain ⟨r,hr,bad⟩ := existsRow
  have singleX : f.eval (one x) = true := (exactly _).mpr (by
    intro l hl t ht
    have notTail : t ≠ x := fun same => separate x hx (same ▸ ht)
    exact Or.inr (by simp [one,notTail]))
  have singleY : f.eval (one y) = true := (exactly _).mpr (by
    intro l hl t ht
    have notHead : l ≠ y := fun same => separate l hl (same.symm ▸ hy)
    exact Or.inl (by simp [one,notHead]))
  have swap : pair y x = pair x y := by
    funext w
    simp [pair,Bool.or_comm]
  exact ⟨r,hr,separating_literal different.symm ((CNF.eval_eq_true_iff ..).mp singleY r hr) (swap ▸ bad),
    separating_literal different ((CNF.eval_eq_true_iff ..).mp singleX r hr) bad,bad⟩

private theorem neg_in_false_row {r : Key} {x y z : Nat} (used : (z,false) ∈ r)
    (fails : r.eval (pair x y) = false) : z = x ∨ z = y := by
  have yes : pair x y z = true := by
    by_contra no
    exact false_row_literal fails used ((Literal.eval_eq_true_iff ..).mpr (Bool.eq_false_iff.mpr no))
  simpa [pair,Bool.or_eq_true] using yes

/-- Over the original variables, one clause is needed for every forbidden pair. -/
theorem projected_clause_lower_bound {left right : Finset Nat} {f : CNF Nat}
    (separate : ∀ x ∈ left,x ∉ right)
    (exactly : ∀ a : Nat → Bool, f.eval a = true ↔ CrossFree left right a) :
    left.card * right.card ≤ f.length := by
  classical
  let Edge := (↥left × ↥right)
  have witnesses (p : Edge) := counter_clause separate exactly p.1.property p.2.property
  let takeRow (p : Edge) : Key := Classical.choose (witnesses p)
  have evidence (p : Edge) := Classical.choose_spec (witnesses p)
  have injective : Function.Injective takeRow := by
    intro p q same
    have pLeft : ((p.1 : Nat),false) ∈ takeRow p := (evidence p).2.1
    have pRight : ((p.2 : Nat),false) ∈ takeRow p := (evidence p).2.2.1
    rw [same] at pLeft pRight
    have fails : (takeRow q).eval (pair (q.1 : Nat) (q.2 : Nat)) = false := (evidence q).2.2.2
    have head := (neg_in_false_row pLeft fails).resolve_right
      (fun eq => separate _ p.1.property (eq.symm ▸ q.2.property))
    have tail := (neg_in_false_row pRight fails).resolve_left
      (fun eq => separate _ q.1.property (eq ▸ p.2.property))
    exact Prod.ext (Subtype.ext head) (Subtype.ext tail)
  have subset : Finset.univ.map (⟨takeRow,injective⟩ : Edge ↪ Key) ⊆ f.toFinset := by
    intro r used
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp used
    exact List.mem_toFinset.mpr (evidence p).1
  have size := (Finset.card_le_card subset).trans (List.toFinset_card_le f)
  simpa [Edge] using size

theorem star_has_quadratic_elimination_bound {left right : Finset Nat} {h : Nat} {f : CNF Nat}
    (separate : ∀ x ∈ left,x ∉ right) (newLeft : h ∉ left) (newRight : h ∉ right)
    (faithful : ∀ a : Nat → Bool, f.eval a = true ↔
      ∃ b, (starRows left right h).eval b = true ∧ ∀ x, x ≠ h → b x = a x) :
    left.card * right.card ≤ f.length :=
  projected_clause_lower_bound separate (fun a => (faithful a).trans (star_projection_exact newLeft newRight))

noncomputable def pairRows (left right : Finset Nat) : CNF Nat :=
  left.toList.flatMap fun x => right.toList.map fun y => normalizedNegative (x,y)

theorem pair_rows_count (left right : Finset Nat) :
    (pairRows left right).length = left.card * right.card := by
  simp [pairRows]

theorem pair_rows_exact (left right : Finset Nat) (a : Nat → Bool) :
    (pairRows left right).eval a = true ↔ CrossFree left right a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro model x hx y hy
    apply (edge_eval (x,y) a).mp
    exact model _ (List.mem_flatMap.mpr
      ⟨x,Finset.mem_toList.mpr hx,List.mem_map_of_mem (Finset.mem_toList.mpr hy)⟩)
  · intro relation r used
    obtain ⟨x,hx,rows⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rows
    exact (edge_eval ..).mpr (relation x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy))

#print axioms pair_rows_count
#print axioms pair_rows_exact
#print axioms star_row_count
#print axioms star_projection_exact
#print axioms projected_clause_lower_bound
#print axioms star_has_quadratic_elimination_bound

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars
