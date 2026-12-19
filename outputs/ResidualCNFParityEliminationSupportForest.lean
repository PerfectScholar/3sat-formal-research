import ResidualCNFParityEliminationWidthTwo

/-! Characterize independent labels on an undirected parity-support graph. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest

abbrev Edge := Nat × Nat
abbrev Potential := Nat → Bool
abbrev Labels := Edge → Bool

def edgeBit (p : Potential) (e : Edge) : Bool := p e.1 ^^ p e.2

def Linked (edges : List Edge) : Nat → Nat → Prop :=
  Relation.EqvGen (fun u v => (u,v) ∈ edges)

def Forest : List Edge → Prop
  | [] => True
  | e :: es => ¬ Linked es e.1 e.2 ∧ Forest es

def Realizes (edges : List Edge) (labels : Labels) (p : Potential) : Prop :=
  ∀ e ∈ edges, edgeBit p e = labels e

def FreeLabels (edges : List Edge) : Prop := ∀ labels, ∃ p, Realizes edges labels p

def unitLabel (e : Edge) (d : Edge) : Bool := decide (d = e)

def UnitRealizable (edges : List Edge) : Prop :=
  ∀ e ∈ edges, ∃ p, Realizes edges (unitLabel e) p

private theorem xor_zero_eq {u v : Bool} (same : (u ^^ v) = false) : u = v := by
  cases u <;> cases v <;> simp_all

theorem linked_zero {edges : List Edge} {p : Potential}
    (zero : Realizes edges (fun _ => false) p) {u v : Nat} (linked : Linked edges u v) : p u = p v := by
  induction linked with
  | rel x y used => exact xor_zero_eq (zero (x,y) used)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first last => exact first.trans last

theorem cycle_blocks_unit {edges : List Edge} {e : Edge}
    (separate : e ∉ edges) (path : Linked edges e.1 e.2) :
    ¬ ∃ p, Realizes (e :: edges) (unitLabel e) p := by
  rintro ⟨p,labels⟩
  have zero : Realizes edges (fun _ => false) p := by
    intro d used
    have different : d ≠ e := fun same => separate (same ▸ used)
    simpa [unitLabel,different] using labels d (List.mem_cons_of_mem _ used)
  have same := linked_zero zero path
  have one := labels e List.mem_cons_self
  simp [edgeBit,same,unitLabel] at one

theorem add_free_edge {edges : List Edge} {e : Edge} (free : ¬ Linked edges e.1 e.2)
    {labels : Labels} {p : Potential} (known : Realizes edges labels p) :
    ∃ q, Realizes (e :: edges) labels q := by
  classical
  by_cases right : edgeBit p e = labels e
  · exact ⟨p, fun d used => (List.mem_cons.mp used).elim (fun eq => eq ▸ right) (known d)⟩
  let q : Potential := fun v => if Linked edges e.1 v then !p v else p v
  have changed : edgeBit q e = !(edgeBit p e) := by
    have starts : Linked edges e.1 e.1 := Relation.EqvGen.refl _
    simp only [edgeBit,q,starts,free,↓reduceIte]
    cases p e.1 <;> cases p e.2 <;> rfl
  have kept (d : Edge) (used : d ∈ edges) : edgeBit q d = edgeBit p d := by
    have step : Linked edges d.1 d.2 := Relation.EqvGen.rel _ _ (by simpa using used)
    by_cases near : Linked edges e.1 d.1
    · have also : Linked edges e.1 d.2 := Relation.EqvGen.trans _ _ _ near step
      simp only [edgeBit,q,near,also,↓reduceIte]
      cases p d.1 <;> cases p d.2 <;> rfl
    · have away : ¬ Linked edges e.1 d.2 := fun link =>
        near (Relation.EqvGen.trans _ _ _ link (Relation.EqvGen.symm _ _ step))
      simp [edgeBit,q,near,away]
  refine ⟨q, ?_⟩
  intro d used
  rcases List.mem_cons.mp used with first | later
  · subst d
    rw [changed]
    cases bit : edgeBit p e <;> cases want : labels e <;> simp_all
  · exact (kept d later).trans (known d later)

theorem forest_realizes {edges : List Edge} (forest : Forest edges) : FreeLabels edges := by
  intro labels
  induction edges with
  | nil => exact ⟨fun _ => false, by simp [Realizes]⟩
  | cons e es ih =>
    obtain ⟨free,forestTail⟩ := forest
    obtain ⟨p,known⟩ := ih forestTail
    exact add_free_edge free known

theorem freeLabels_forest {edges : List Edge} (distinct : edges.Nodup)
    (free : FreeLabels edges) : Forest edges := by
  induction edges with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨separate,nd⟩ := List.nodup_cons.mp distinct
    refine ⟨fun path => cycle_blocks_unit separate path (free (unitLabel e)),?_⟩
    apply ih nd
    intro labels
    obtain ⟨p,known⟩ := free labels
    exact ⟨p,fun d used => known d (List.mem_cons_of_mem _ used)⟩

theorem forest_iff_freeLabels {edges : List Edge} (distinct : edges.Nodup) :
    Forest edges ↔ FreeLabels edges := ⟨forest_realizes,freeLabels_forest distinct⟩

private theorem xor_potentials (p q : Potential) (e : Edge) :
    edgeBit (fun v => p v ^^ q v) e = (edgeBit p e ^^ edgeBit q e) := by
  unfold edgeBit
  dsimp only
  cases p e.1 <;> cases p e.2 <;> cases q e.1 <;> cases q e.2 <;> rfl

theorem freeLabels_iff_units {edges : List Edge} (distinct : edges.Nodup) :
    FreeLabels edges ↔ UnitRealizable edges := by
  refine ⟨fun known e _ => known (unitLabel e),?_⟩
  intro units labels
  induction edges with
  | nil => exact ⟨fun _ => false, by simp [Realizes]⟩
  | cons e es ih =>
    obtain ⟨unused,nd⟩ := List.nodup_cons.mp distinct
    have tailUnits : UnitRealizable es := by
      intro d used
      obtain ⟨p,yes⟩ := units d (List.mem_cons_of_mem _ used)
      exact ⟨p,fun r usedR => yes r (List.mem_cons_of_mem _ usedR)⟩
    obtain ⟨p,known⟩ := ih nd tailUnits
    by_cases right : edgeBit p e = labels e
    · exact ⟨p,fun d used => (List.mem_cons.mp used).elim (fun eq => eq ▸ right) (known d)⟩
    obtain ⟨q,one⟩ := units e List.mem_cons_self
    refine ⟨fun v => p v ^^ q v,?_⟩
    intro d used
    rw [xor_potentials p q d,one d used]
    rcases List.mem_cons.mp used with first | later
    · subst d
      simp only [unitLabel,decide_true]
      cases bit : edgeBit p e <;> cases want : labels e <;> simp_all
    · have apart : d ≠ e := fun same => unused (same ▸ later)
      simp [unitLabel,apart,known d later]

def ground (a : Potential) : Potential
  | 0 => false
  | v + 1 => a v

def readGround (p : Potential) : Potential := fun v => p (v + 1) ^^ p 0

theorem ground_readGround (p : Potential) : ground (readGround p) = fun v => p v ^^ p 0 := by
  funext v
  cases v <;> simp [ground,readGround]

theorem edgeBit_ground_readGround (p : Potential) (e : Edge) :
    edgeBit (ground (readGround p)) e = edgeBit p e := by
  rw [ground_readGround]
  unfold edgeBit
  dsimp only
  cases p e.1 <;> cases p e.2 <;> cases p 0 <;> rfl

theorem forest_realizes_grounded {edges : List Edge} (forest : Forest edges) (labels : Labels) :
    ∃ a, Realizes edges labels (ground a) := by
  obtain ⟨p,known⟩ := forest_realizes forest labels
  exact ⟨readGround p,fun e used => (edgeBit_ground_readGround p e).trans (known e used)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest

#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.forest_iff_freeLabels
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.freeLabels_iff_units
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.forest_realizes_grounded
