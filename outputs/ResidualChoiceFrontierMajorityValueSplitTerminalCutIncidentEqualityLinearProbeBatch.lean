import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearProbe

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source)
open Merge (Edges Walk)
open Cslib.Logic.PL

def equalityEdges (f : Form) : Edges :=
  ((HornPair.evidenceAt 1 (body f)).filter fun e => !e.2.2).map fun e => (e.1,e.2.1)

theorem equalityEdges_exact {f : Form} {u v : Nat} :
    (u,v) ∈ equalityEdges f ↔ (u,v,false) ∈ HornPair.evidenceAt 1 (body f) := by
  constructor
  · intro used
    obtain ⟨⟨a,b,c⟩,live,same⟩ := List.mem_map.mp used
    obtain ⟨seen,eq⟩ := List.mem_filter.mp live
    change !c = true at eq
    have bit : c = false := by cases c <;> simp_all
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact bit ▸ seen
  · intro used
    exact List.mem_map.mpr ⟨(u,v,false),List.mem_filter.mpr ⟨used,rfl⟩,rfl⟩

theorem equalityEdges_sound {f : Form} {a : Nat → Bool} (valid : Source f a) :
    Anchors.Respect (equalityEdges f) a := by
  rintro ⟨u,v⟩ used
  have edge := (List.mem_filter.mp (equalityEdges_exact.mp used)).2
  have fact := HornPair.detectsAt_sound edge ((body_exact ..).mpr valid)
  change (a u ^^ a v) = false at fact
  change a u = a v
  cases hu : a u <;> cases hv : a v <;> simp_all

def name (f : Form) (v : Nat) : Nat := Batch.representative (equalityEdges f) v

theorem name_sound {f : Form} {a : Nat → Bool} (valid : Source f a) (v : Nat) :
    a (name f v) = a v :=
  (Anchors.path_equal (equalityEdges_sound valid) (Batch.representative_walk ..)).symm

theorem name_fixed (f : Form) (v : Nat) : name f (name f v) = name f v := by
  exact (Batch.representative_exact (equalityEdges f) (name f v) v).mpr
    (walk_reverse (Batch.representative_walk (equalityEdges f) v))

def contract (q : Query) : Query := Batch.renameQuery q (Batch.aliases (equalityEdges q.1))

theorem contract_projection (q : Query) : Projection q (contract q) (name q.1) :=
  ⟨rfl,rfl⟩

theorem rename_pinned (q : Query) (es : Edges)
    (sound : ∀ a, Source q.1 a → Anchors.Respect es a) :
    Pinned (Batch.renameQuery q (Batch.aliases es)) ↔ Pinned q := by
  let ρ := Batch.representative es
  have view : Projection q (Batch.renameQuery q (Batch.aliases es)) ρ := ⟨rfl,rfl⟩
  have pins := view.pins
  have value (a : Nat → Bool) (valid : Source q.1 a) (v : Nat) : a (ρ v) = a v :=
    (Anchors.path_equal (sound a valid) (Batch.representative_walk es v)).symm
  constructor
  · rintro ⟨a,model,yes,no⟩
    rw [pins] at yes no
    exact ⟨a ∘ ρ,(view.source_exact a).mp model,yes,no⟩
  · rintro ⟨a,model,yes,no⟩
    have agrees : a ∘ ρ = a := funext (value a model)
    have model' : Source q.1 (a ∘ ρ) := by
      rw [agrees]
      exact model
    refine ⟨a,(view.source_exact a).mpr model',?_,?_⟩
    all_goals rw [pins]
    · exact (value a model q.2.1).trans yes
    · exact (value a model q.2.2).trans no

theorem contract_exact (q : Query) : Pinned (contract q) ↔ Pinned q := by
  unfold contract
  exact rename_pinned q (equalityEdges q.1) (fun _ model => equalityEdges_sound model)

theorem joined_names_of_gadget {f : Form} {g : Nat → Nat} (inj : Function.Injective g)
    (inside : gadgetRows.map (Pivot.rename g) ⊆ f) : name f (g 0) = name f (g 1) := by
  have seen : (body gadgetRows).relabel g ⊆ body f := by
    rw [← body_relabel]
    exact body_subset inside
  have arc := equalityEdges_exact.mpr (renamed_gadget_evidence inj seen)
  apply (Batch.representative_exact ..).mpr
  rcases Nat.le_total (g 0) (g 1) with l | r
  · rw [min_eq_left l,max_eq_right l] at arc
    exact Relation.ReflTransGen.single (Or.inl arc)
  · rw [min_eq_right r,max_eq_left r] at arc
    exact Relation.ReflTransGen.single (Or.inr arc)

theorem expanded_port_merged {f : Form} {r : Triple} (used : r ∈ f) {j : Nat} (role : j < 3) :
    name (expanded f) (wireName r j 1) = name (expanded f) (master (column r j)) := by
  have seen := joined_names_of_gadget (f := expanded f) (wireName_injective r j) (by
    intro t live
    obtain ⟨a,aIn,rfl⟩ := List.mem_map.mp live
    exact copy_used used role aIn)
  exact seen.symm

theorem lifted_row_recovers {f : Form} {r : Triple} (used : r ∈ f) :
    Pivot.rename (name (expanded f)) (lifted r) =
      Pivot.rename (name (expanded f) ∘ master) r := by
  have x := expanded_port_merged used (j := 0) (by decide)
  have y := expanded_port_merged used (j := 1) (by decide)
  have z := expanded_port_merged used (j := 2) (by decide)
  simp only [Pivot.rename,lifted,Function.comp_apply,x,y,z,column]

private theorem missing_from_rename {f : Form} (ρ : Nat → Nat) (fixed : ∀ v, ρ (ρ v) = ρ v)
    {w : Nat} (different : ρ w ≠ w) : w ∉ Pivot.names (f.map (Pivot.rename ρ)) := by
  intro listed
  obtain ⟨s,live,wAt⟩ := List.mem_flatMap.mp listed
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp live
  change w ∈ (Pivot.rowNames t).map ρ at wAt
  obtain ⟨n,_,same⟩ := List.mem_map.mp wAt
  have idempotent := fixed n
  rw [same] at idempotent
  exact different idempotent

theorem occurrence_name_disappears {q : Query} {r : Triple} (used : r ∈ q.1) {j : Nat} (role : j < 3) :
    wireName r j 1 ∉ Pivot.names (contract (transform q)).1 := by
  let f := expanded q.1
  let w := wireName r j 1
  let v := master (column r j)
  have smaller : v < w := by
    apply Nat.pair_lt_pair_left
    simp
  have merged : name f w = name f v := expanded_port_merged used role
  have minBound : name f v ≤ v := Batch.representative_min _ (show Walk (equalityEdges f) v v from .refl)
  have lost : name f w < w := by rw [merged]; exact minBound.trans_lt smaller
  change w ∉ Pivot.names (f.map (Pivot.rename (name f)))
  exact missing_from_rename (name f) (name_fixed f) (Nat.ne_of_lt lost)

theorem comparison_names :
    (contract (gadgetRows,0,1)).2.1 = (contract (gadgetRows,0,1)).2.2 ∧
      (contract (controlRows,0,1)).2.1 ≠ (contract (controlRows,0,1)).2.2 := by
  constructor
  · change name gadgetRows 0 = name gadgetRows 1
    have hit : (0,1,false) ∈ HornPair.evidenceAt 1 (body gadgetRows) := by
      exact List.mem_filter.mpr ⟨(HornPair.pair_iff ..).mpr ⟨by decide,by decide,by decide⟩,
        gadget_depth_exact.2⟩
    exact (Batch.representative_exact ..).mpr (Relation.ReflTransGen.single
      (Or.inl (equalityEdges_exact.mpr hit)))
  · intro eq
    obtain ⟨a,_,yes,no⟩ := (contract_exact _).mpr control_pinned_yes
    exact Bool.noConfusion (yes.symm.trans ((congrArg a eq).trans no))

def decide (q : Query) : Option Bool := Anchors.decide (contract q)

theorem decide_sound {q : Query} {b : Bool} (result : decide q = some b) :
    b = true ↔ Pinned q :=
  (Anchors.decide_sound result).trans (contract_exact _)

theorem comparison_gadget_rejected : decide (gadgetRows,0,1) = some false := by
  unfold decide Anchors.decide
  have same := comparison_names.1
  have loop : Merge.connected (Anchors.saturated (contract (gadgetRows,0,1)))
      (contract (gadgetRows,0,1)).2.1 (contract (gadgetRows,0,1)).2.2 = true := by
    rw [same]
    exact (Merge.connected_exact ..).mpr .refl
  dsimp only
  simp only [loop,ite_true]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
