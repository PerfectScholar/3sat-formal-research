import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWiredGeometry
import ResidualNAESparseExistence

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NAE (Hypergraph ThreeUniform LargeUnions Coloring)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev L := encList N
private abbrev F := encForm
private abbrev T := encTriple
private abbrev Q := encPair F E

private theorem labelRow_poly : ComputableInPolyTime labelRow T (encList (encPair N encBool)) := by
  let t := snd N E
  exact cons' ((fst N E).prod (const true))
    (cons' (t.fst'.prod (const true)) (cons' (t.snd'.prod (const true)) (const [])))

theorem labels_poly : ComputableInPolyTime labels F encCNF := by
  unfold labels
  exact map labelRow_poly

private theorem rowOfNames_poly : ComputableInPolyTime rowOfNames L T := by
  have atIndex (k : Nat) : ComputableInPolyTime (fun ns : List Nat => ns.getD k 0) L N :=
    listGetDWithInput id' (const (encOut := encUnary) k) 0
  exact (atIndex 0).prod ((atIndex 1).prod (atIndex 2))

theorem wiredForm_poly {limit : Nat} (g : OrientedWire limit) : ComputableInPolyTime (wiredForm g) F F := by
  unfold wiredForm
  exact (map rowOfNames_poly).comp ((NAE.wiredRows_poly g.gadget).comp labels_poly)

theorem wireTransform_poly {limit : Nat} (g : OrientedWire limit) : ComputableInPolyTime (wireTransform g) Q Q := by
  have roots : ComputableInPolyTime NAE.rootName N N := binary_mul' (const 2) id'
  exact ((wiredForm_poly g).comp (fst F E)).prod
    ((roots.comp (snd F E).fst').prod (roots.comp (snd F E).snd'))

private theorem flat_length {A B : Type} (xs : List A) (func : A → List B) (k : Nat)
    (same : ∀ x ∈ xs, (func x).length = k) : (xs.flatMap func).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [same x List.mem_cons_self,ih (fun y hy => same y (List.mem_cons_of_mem _ hy)),Nat.add_comm]

theorem wiredForm_row_count {limit : Nat} (g : OrientedWire limit) (f : Form) :
    (wiredForm g f).length = f.length*(1+3*g.gadget.rows.length) := by
  have wiresCount : (NAE.wires (labels f)).length = f.length*3 := by
    unfold NAE.wires
    rw [flat_length _ _ 3 (fun _ _ => rfl)]
    simp [labels]
  unfold wiredForm NAE.wiredRows NAE.baseRows
  simp only [List.length_map,List.length_append,List.length_zipIdx]
  rw [flat_length _ _ g.gadget.rows.length (fun w _ => by simp [NAE.wireRows]),wiresCount]
  simp [labels,Nat.mul_add,Nat.mul_assoc]

def FixedAt (cap : Nat) (q : Query) : Prop :=
  JointFixed q ∧ (∀ d ≤ cap, HornPair.evidenceAt d (body q.1) = []) ∧ LocalPinFreedom (cap+2) q.1

theorem fixedAt_static {cap : Nat} {q : Query} (known : FixedAt cap q) : Static.Ground.run q = q :=
  joint_static_fixed known.1

theorem fixedAt_saturates {cap d : Nat} {q : Query} (known : FixedAt cap q) (covered : d ≤ cap) :
    HornPair.runWith (HornPair.evidenceAt d) (body q.1) = body q.1 :=
  HornPair.runWith_fixed_of_empty (known.2.1 d covered)

theorem wireTransform_fixed {cap : Nat} (g : OrientedWire (cap+2)) {q : Query}
    (apart : q.2.1 ≠ q.2.2) (present : q.1 ≠ []) : FixedAt cap (wireTransform g q) :=
  ⟨⟨wiredForm_linear g q.1,wireTransform_anchors_decline g apart present⟩,
    fun _ covered => wired_no_evidence g q.1 covered,wired_local_pin_freedom g q.1⟩

def wireImage {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) : Query :=
  wireTransform g (Anchors.stalledImage f)

theorem wireImage_exact {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) :
    Pinned (wireImage g f) ↔ f ∈ NAEEUThreeSAT :=
  (wireTransform_exact g _).trans (Anchors.image_exact f)

theorem wireImage_poly {cap : Nat} (g : OrientedWire (cap+2)) : ComputableInPolyTime (wireImage g) encCNF Q :=
  (wireTransform_poly g).comp Anchors.image_poly

theorem wireImage_fixed {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) :
    FixedAt cap (wireImage g f) := by
  apply wireTransform_fixed
  · change (2 : Nat) ≠ 3
    decide
  · simp [Anchors.stalledImage,Ports.joined,Ports.wire]

theorem wireImage_pin_probe {cap depth : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat)
    (bounded : depth ≤ cap) {u v : Nat} (apart : u ≠ v) (s t : Bool) :
    Probe.scan depth (((body (wireImage g f).1).restrict u s).restrict v t) = false :=
  wired_pin_probe g (Anchors.stalledImage f).1 bounded apart s t

def FixedAtPinned (cap : Nat) : Set Query := {q | FixedAt cap q ∧ Pinned q}

theorem fixedAt_reduction {cap : Nat} (g : OrientedWire (cap+2)) :
    PolyTimeReducible encCNF Q NAEEUThreeSAT (FixedAtPinned cap) :=
  ⟨wireImage g,wireImage_poly g,fun f => by
    change _ ↔ FixedAt cap (wireImage g f) ∧ Pinned (wireImage g f)
    rw [and_iff_right (wireImage_fixed g f),wireImage_exact]⟩

theorem fixedAt_npHard_under_expansion (cap : Nat) (edges : Hypergraph)
    (size : ThreeUniform edges) (expand : LargeUnions edges (cap+2))
    (bad : ¬ ∃ a, Coloring edges a) : NPHard Q (FixedAtPinned cap) := by
  obtain ⟨g⟩ := exists_orientedWire size expand bad
  exact NAEEUThreeSAT_npComplete.2.trans (fixedAt_reduction g)

def FixedAtEquality (cap : Nat) : Set Query :=
  {q | FixedAt cap q ∧ Wires.RoleExpansion.PinsEqualInAllModels q}

theorem fixedAt_equality_coNPHard {cap : Nat} (g : OrientedWire (cap+2)) :
    coNPHard Q (FixedAtEquality cap) := by
  apply (NPHard.compl NAEEUThreeSAT_npComplete.2).trans
  refine ⟨wireImage g,wireImage_poly g,fun f => ?_⟩
  change f ∉ NAEEUThreeSAT ↔ FixedAt cap (wireImage g f) ∧
    Wires.RoleExpansion.PinsEqualInAllModels (wireImage g f)
  rw [and_iff_right (wireImage_fixed g f),Wires.RoleExpansion.all_models_equal_iff_no_pinned,wireImage_exact]

theorem P_eq_NP_of_fixedAt_solver {cap : Nat} (g : OrientedWire (cap+2))
    (answer : Query → Bool) (native : ComputableInPolyTime answer Q encBool)
    (exactOnClass : ∀ q, FixedAt cap q → (answer q = true ↔ Pinned q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have inP : NAEEUThreeSAT ∈ P encCNF :=
    ⟨answer ∘ wireImage g,native.comp (wireImage_poly g),fun f =>
      (wireImage_exact g f).symm.trans (exactOnClass _ (wireImage_fixed g f)).symm⟩
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

theorem exists_orientedWire_unconditional (limit : Nat) : Nonempty (OrientedWire limit) := by
  obtain ⟨edges,size,expand,bad⟩ := NAE.SparseConstruction.exists_expanding_uncolorable limit
  exact exists_orientedWire size expand bad

theorem expansion_depth_boundary_unconditional (cap : Nat) : ∃ f g u v, DepthBoundary cap f g u v := by
  obtain ⟨edges,size,expand,bad⟩ := NAE.SparseConstruction.exists_expanding_uncolorable (cap+2)
  exact expansion_depth_boundary edges cap size expand bad

theorem fixedAt_npHard (cap : Nat) : NPHard Q (FixedAtPinned cap) := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (cap+2)
  exact NAEEUThreeSAT_npComplete.2.trans (fixedAt_reduction g)

theorem fixedAt_equality_coNPHard_unconditional (cap : Nat) : coNPHard Q (FixedAtEquality cap) := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (cap+2)
  exact fixedAt_equality_coNPHard g

theorem P_eq_NP_of_fixedAt_solver_unconditional {cap : Nat}
    (answer : Query → Bool) (native : ComputableInPolyTime answer Q encBool)
    (exactOnClass : ∀ q, FixedAt cap q → (answer q = true ↔ Pinned q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (cap+2)
  exact P_eq_NP_of_fixedAt_solver g answer native exactOnClass enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
