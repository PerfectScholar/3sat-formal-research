import ResidualColourNeighbourhoodBoundaryNAEAffineGuideReducedComponentsReduction
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideCoupledComponentsNative

namespace CanonicalResidual.PhaseJoin.AffineRows.PivotReduction

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

abbrev Assignment := Nat → Bool

def mix (side : Nat → Bool) (a b : Assignment) (v : Nat) : Bool :=
  if side v then a v else b v

def MixClosed (g : Equations) (side : Nat → Bool) : Prop :=
  ∀ a b : Assignment, g.Holds a → g.Holds b → g.Holds (mix side a b)

private theorem other_free {ns : List Nat} {s : State} (ok : Valid ns s) {p : Pivot}
    (used : p ∈ s.1) {v : Nat} (seen : v ∈ p.2.vars) (different : v ≠ p.1) :
    ¬ ∃ q ∈ s.1, q.1 = v := by
  rintro ⟨q,hq,rfl⟩
  exact ok.separate q hq p used different seen

private theorem same_on_support {e : Eqn} {a b : Assignment} (same : ∀ v ∈ e.vars,a v = b v) :
    e.Holds a ↔ e.Holds b := by
  simp only [AffineEquation.Holds,List.map_congr_left same]

private theorem determined_at {e : Eqn} {v : Nat} (unique : e.vars.Nodup) (seen : v ∈ e.vars)
    {a b : Assignment} (off : ∀ w ∈ e.vars,w ≠ v → a w = b w) (ha : e.Holds a) (hb : e.Holds b) :
    a v = b v := by
  obtain ⟨l,r,shape,missing⟩ := List.eq_append_cons_of_mem seen
  have nd : (l ++ v :: r).Nodup := shape ▸ unique
  have offRight : v ∉ r := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have agreeL : l.map a = l.map b := List.map_congr_left (fun w hw => off w (shape.symm ▸
    List.mem_append_left _ hw) (fun eq => missing (eq ▸ hw)))
  have agreeR : r.map a = r.map b := List.map_congr_left (fun w hw => off w (shape.symm ▸
    List.mem_append_right _ (List.mem_cons_of_mem _ hw)) (fun eq => offRight (eq ▸ hw)))
  simp only [AffineEquation.Holds,shape,List.map_append,List.map_cons,List.sum_append,
    List.sum_cons,agreeL,agreeR] at ha
  simp only [AffineEquation.Holds,shape,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hb
  exact add_right_cancel (add_left_cancel (ha.trans hb.symm))

/-- In a feasible reduced system the free coordinates can be chosen independently. -/
theorem realize_free {ns : List Nat} {s : State} (nd : ns.Nodup) (ok : Valid ns s)
    (constant : ∀ e ∈ s.2,e.vars = []) (feasible : ∃ a, (equations s).Holds a) (b : Assignment) :
    ∃ a, (equations s).Holds a ∧ ∀ v, (¬ ∃ p ∈ s.1,p.1 = v) → a v = b v := by
  classical
  obtain ⟨base,model⟩ := feasible
  have choice (p : Pivot) (used : p ∈ s.1) : ∃ value, p.2.Holds (Function.update b p.1 value) :=
    witness ((ok.chosen p used).nodup nd) (ok.own p used) b
  let has (v : Nat) := ∃ p ∈ s.1,p.1 = v
  let a (v : Nat) : Bool := if h : has v then (choice h.choose h.choose_spec.1).choose else b v
  have independent (v : Nat) (free : ¬ has v) : a v = b v := dite_eq_right free
  have chosen (p : Pivot) (used : p ∈ s.1) : a p.1 = (choice p used).choose := by
    have h : has p.1 := ⟨p,used,rfl⟩
    have same : h.choose = p := List.inj_on_of_nodup_map ok.unique h.choose_spec.1 used h.choose_spec.2
    unfold a
    rw [dite_eq_left h]
    simp only [same]
  refine ⟨a,?_,independent⟩
  intro e used
  rcases List.mem_append.mp used with selected | pending
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp selected
    apply (same_on_support (b := Function.update b p.1 (choice p hp).choose) ?_).mpr
      (choice p hp).choose_spec
    intro v seen
    by_cases eq : v = p.1
    · subst v
      rw [Function.update_self]
      exact chosen p hp
    · rw [Function.update_of_ne eq]
      exact independent v (other_free ok hp seen eq)
  · have hold := model e (List.mem_append_right _ pending)
    simpa only [AffineEquation.Holds,constant e pending,List.map_nil] using hold

/-- A reduced pivot row must lie entirely on one side of any exact product cut.
    The converse also holds, and the statement quantifies over arbitrary cuts. -/
theorem cut_iff {g : Equations} (feasible : ∃ a, g.Holds a) (side : Nat → Bool) :
    MixClosed g side ↔ ∀ p ∈ (reduce g).1, ∀ v ∈ p.2.vars,side v = side p.1 := by
  let s := reduce g
  have ok := reduce_valid g
  have nd := XORSAT.nodup_labels g
  obtain ⟨a,model⟩ := feasible
  have hA := (reduce_exact g a).mpr model
  constructor
  · intro closed p hp v seen
    by_contra apart
    have away : v ≠ p.1 := fun eq => apart (congrArg side eq)
    have free := other_free ok hp seen away
    obtain ⟨b,hB,reads⟩ := realize_free nd ok (reduce_constants g) ⟨a,hA⟩
      (Function.update a v (!a v))
    let splice := mix side (if side p.1 then a else b) (if side p.1 then b else a)
    have hSplice : g.Holds splice := by
      have fromB := (reduce_exact g b).mp hB
      cases h : side p.1
      · simpa only [splice,h,Bool.false_eq_true,ite_false] using closed b a fromB model
      · simpa only [splice,h,ite_true] using closed a b model fromB
    have same (w : Nat) (hw : w ∈ p.2.vars) (different : w ≠ v) : splice w = a w := by
      by_cases key : w = p.1
      · subst w
        cases h : side p.1 <;> simp [splice,mix,h]
      · have read := reads w (other_free ok hp hw key)
        rw [Function.update_of_ne different] at read
        cases first : side p.1 <;> cases next : side w <;> simp [splice,mix,first,next,read]
    have flips : splice v = !a v := by
      have read := reads v free
      rw [Function.update_self] at read
      cases first : side p.1 <;> cases next : side v <;> simp_all [splice,mix]
    have pos : p.2 ∈ equations s := List.mem_append_left _ (List.mem_map_of_mem hp)
    have eq := determined_at ((ok.chosen p hp).nodup nd) seen same
      ((reduce_exact g splice).mpr hSplice _ pos) (hA _ pos)
    rw [flips] at eq
    cases value : a v <;> simp [value] at eq
  · intro uniform b c hb hc
    have hB := (reduce_exact g b).mpr hb
    have hC := (reduce_exact g c).mpr hc
    apply (reduce_exact g (mix side b c)).mp
    intro e used
    rcases List.mem_append.mp used with selected | pending
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp selected
      cases on : side p.1
      · exact (same_on_support (fun v hv => by simp [mix,uniform p hp v hv,on])).mpr
          (hC _ (List.mem_append_left _ selected))
      · exact (same_on_support (fun v hv => by simp [mix,uniform p hp v hv,on])).mpr
          (hB _ (List.mem_append_left _ selected))
    · have constant := reduce_constants g e pending
      simpa only [AffineEquation.Holds,constant,List.map_nil] using hB e (List.mem_append_right _ pending)

#print axioms realize_free
#print axioms cut_iff

end CanonicalResidual.PhaseJoin.AffineRows.PivotReduction

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ReducedComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open FourBoundary.Affine.Joint (carrier footprint localBoard)
open PhaseJoin.AffineRows.PivotReduction (equations reduce_exact reduce_valid reduce_constants MixClosed cut_iff)
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed block_walk discover_mem)

set_option maxRecDepth 22500
set_option maxHeartbeats 11500000

def visible (s : Board) : Board := CoupledComponents.visibleBoard s

def board (s : Board) : Board := (equations (PhaseJoin.AffineRows.PivotReduction.reduce (visible s).1),s.2)

def components (s : Board) : List Names := CoupledComponents.components (board s)

theorem board_sat (s : Board) : BoardSat (board s) ↔ BoardSat s := by
  refine Iff.trans ?_ (CoupledComponents.visible_sat s)
  exact exists_congr (fun a => and_congr_left' (reduce_exact (visible s).1 a))

private theorem footprint_mem {s : Board} {p : PhaseJoin.AffineRows.PivotReduction.Pivot}
    (used : p ∈ (PhaseJoin.AffineRows.PivotReduction.reduce (visible s).1).1) :
    footprint p.2 ∈ carrier (board s) :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem used)))

/-- Every component found by reduced supports is an exact product cut of the visible affine relation. -/
theorem component_cut {s : Board} (feasible : ∃ a, (visible s).1.Holds a)
    {h : Names} (listed : h ∈ components s) : MixClosed (visible s).1 h.contains := by
  apply (cut_iff feasible _).mpr
  intro p hp v hv
  have own := (reduce_valid (visible s).1).own p hp
  have fits {x y : Nat} (hx : x ∈ p.2.vars) (hy : y ∈ p.2.vars) (near : x ∈ h) : y ∈ h :=
    ResidualProduct.row_lives_in_group listed
      (mem_local.mpr ⟨footprint_mem hp,(x,true),List.mem_map_of_mem hx,near⟩)
      (List.mem_map_of_mem hy)
  exact Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using
    (show v ∈ h ↔ p.1 ∈ h from ⟨fits hv own,fits own hv⟩))

/-- Any partition that keeps raw rows intact and admits every blockwise splice
    must keep each computed component intact. -/
theorem finest_components {s : Board} (feasible : ∃ a, (visible s).1.Holds a)
    (color : Nat → Nat) (raw : ∀ r ∈ s.2,∀ l ∈ r,∀ k ∈ r,color l.1 = color k.1)
    (closed : ∀ c, MixClosed (visible s).1 (fun v => color v == c))
    {h : Names} (listed : h ∈ components s) {x y : Nat} (hx : x ∈ h) (hy : y ∈ h) :
    color x = color y := by
  let q := ResidualProduct.query (carrier (board s))
  obtain ⟨root,live,eq⟩ := Blocks.block_cases (discover_mem.mp listed)
  have monochrome (r : Row) (used : r ∈ q.1) (l : Lit) (hl : l ∈ r) (k : Lit) (hk : k ∈ r) :
      color l.1 = color k.1 := by
    rcases List.mem_append.mp used with src | support
    · exact raw r src l hl k hk
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp support
      rcases List.mem_append.mp he with pivot | constant
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp pivot
        have label (u : Lit) (hu : u ∈ footprint p.2) : color u.1 = color p.1 := by
          obtain ⟨v,hv,who⟩ := List.mem_map.mp hu
          have same := (cut_iff feasible (fun w => color w == color p.1)).mp (closed (color p.1)) p hp v hv
          simpa [← who] using same
        exact (label l hl).trans (label k hk).symm
      · have none := reduce_constants (visible s).1 e constant
        simp [footprint,none] at hl
  have along {v : Nat}
      (walk : Relation.ReflTransGen (TwoTerminal.SignedIncidence.Components.hop q) root v) :
      color root = color v := by
    induction walk with
    | refl => rfl
    | tail _ hop ih =>
      obtain ⟨_,row,hr,⟨b,here⟩,⟨c,there⟩⟩ := hop
      exact ih.trans (monochrome row hr _ here _ there)
  exact (along (block_walk live eq hx)).symm.trans (along (block_walk live eq hy))

def certified (k : Nat) (s : Board) : Bool := CoupledComponents.checkBundle k (board s)

theorem certified_sound {k : Nat} {s : Board} (yes : certified k s = true) : BoardSat s := by
  obtain ⟨flags,every⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨nonempty,feasible⟩ := Bool.and_eq_true_iff.mp flags
  have legal : ∀ r ∈ (board s).2,r ≠ [] := by
    simpa [ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff] using nonempty
  apply (board_sat s).mp
  exact (CoupledComponents.component_sat_iff (s := board s) legal).mpr ⟨feasible,fun h listed =>
    CoupledComponents.local_sound (List.all_eq_true.mp every _ (List.mem_map_of_mem listed))⟩

theorem complete_at_reduced_width {k : Nat} {s : Board} (charted : RankSearch.Charted s)
    (width : ∀ r ∈ s.2,r.length ≤ 3) (legal : ∀ r ∈ s.2,r ≠ [])
    (small : ∀ h ∈ components s,ResidualProduct.ternaryCount (localRows s.2 h) ≤ k) :
    certified k s = true ↔ BoardSat s := by
  refine ⟨certified_sound,fun ⟨a,base,raw⟩ => ?_⟩
  have projected : (visible s).1.Holds a :=
    CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.projected_preserves base _
  have visibleReduced : (board s).1.Holds a := (reduce_exact (visible s).1 a).mpr projected
  have rows : ResidualProduct.noEmpty (board s).2 = true := by
    simpa [board,ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff] using legal
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨rows,(XORSAT.solve_eq_true_iff _).mpr ⟨a,visibleReduced⟩⟩,List.all_eq_true.mpr ?_⟩
  intro b used
  obtain ⟨h,listed,rfl⟩ := List.mem_map.mp used
  refine CoupledComponents.local_complete (fun r owned => width r (mem_local.mp owned).1) (small h listed) ⟨a,?_,?_⟩
  · apply (RankSearch.append_holds ..).mpr
    refine ⟨?_,fun e near => visibleReduced e (FourBoundary.Affine.Joint.mem_local_eq.mp near).1⟩
    intro e eq
    obtain ⟨r,owned,rfl⟩ := List.mem_map.mp eq
    exact base _ (charted (List.mem_map_of_mem (mem_local.mp owned).1))
  · exact (models_iff ..).mpr (fun r owned => (models_iff ..).mp raw r (mem_local.mp owned).1)

#print axioms board_sat
#print axioms component_cut
#print axioms finest_components
#print axioms certified_sound
#print axioms complete_at_reduced_width

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ReducedComponents
