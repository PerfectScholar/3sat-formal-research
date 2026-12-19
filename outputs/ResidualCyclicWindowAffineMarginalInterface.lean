import ResidualCyclicWindowRelativeBinaryArmParityBridgePairNative

/-! Remove every affine restriction already visible on a clause component before
choosing the equations shared across components. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Marginal

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1850000
set_option maxRecDepth 15000

def ambient (s : State) : CNF Nat :=
  s.2 ++ marks (XORSAT.labels s.1)

def layout (s : State) : List Names :=
  Joint.groups ([],ambient s)

def projectTo (es : Rows) (g : Names) : Rows :=
  AffineRows.project es (outsideNames es g)

def marginalRows (s : State) : Rows :=
  (layout s).flatMap (projectTo s.1)

def interfaceRows (s : State) : Rows :=
  AffineRelativeBasis.select (marginalRows s) s.1

def package (s : State) : State × Rows :=
  let h := marginalRows s
  let es := AffineRelativeBasis.select h s.1
  ((es ++ h,ambient s),es)

theorem projectTo_scope {es : Rows} {g : Names} {e : Eqn} (used : e ∈ projectTo es g) :
    e.vars ⊆ g := by
  intro v hv
  by_contra absent
  have inLabels := (AffineRows.project_board es (outsideNames es g) e used).subset hv
  have hidden : v ∈ outsideNames es g := by simp [outsideNames,inLabels,absent]
  exact AffineRows.project_omits es (outsideNames es g) hidden e used hv

theorem marginals_local {s : State} {e : Eqn} (used : e ∈ marginalRows s) :
    ∃ g ∈ layout s, e.vars ⊆ g := by
  obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp used
  exact ⟨g,hg,projectTo_scope he⟩

theorem source_entails_marginals (s : State) {a : Nat → Bool} (source : s.1.Holds a) :
    (marginalRows s).Holds a := by
  intro e he
  obtain ⟨g,_,inProjection⟩ := List.mem_flatMap.mp he
  exact ((AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,source⟩) e inProjection

/-- Any implied row supported on one clause component is already implied by its projection. -/
theorem local_consequence {s : State} {e : Eqn} {a : Nat → Bool} {g : Names}
    (localGroup : g ∈ layout s) (localScope : e.vars ⊆ g)
    (entailed : ∀ b, s.1.Holds b → e.Holds b) (projected : (marginalRows s).Holds a) :
    e.Holds a := by
  have here : (projectTo s.1 g).Holds a :=
    fun r hr => projected r (List.mem_flatMap.mpr ⟨g,localGroup,hr⟩)
  obtain ⟨b,agrees,source⟩ := (AffineRows.project_exact ..).mp here
  have same (v : Nat) (hv : v ∈ e.vars) : b v = a v :=
    agrees v (by simp [outsideNames,localScope hv])
  have valid := entailed b source
  unfold AffineEquation.Holds at valid ⊢
  rwa [← List.map_congr_left same]

theorem interface_exact (s : State) (a : Nat → Bool) :
    ((interfaceRows s ++ marginalRows s) : Rows).Holds a ↔ s.1.Holds a := by
  rw [holds_append]
  have presents := AffineRelativeBasis.select_exact (marginalRows s) s.1 a
  exact ⟨fun ⟨rest,base⟩ => (presents base).mp rest,
    fun source =>
      let base := source_entails_marginals s source
      ⟨(presents base).mpr source,base⟩⟩

/-- A rearrangement of the affine equations that preserves exactly the same assignments
cannot use fewer crossing rows on the chosen clause partition. -/
theorem interface_minimal (s : State) (live : XORSAT.Satisfiable s.1) {loc cross : Rows}
    (localized : ∀ e ∈ loc, ∃ g ∈ layout s, e.vars ⊆ g)
    (same : ∀ a, ((cross ++ loc) : Rows).Holds a ↔ s.1.Holds a) :
    (interfaceRows s).length ≤ cross.length := by
  have consistent : XORSAT.Satisfiable (s.1 ++ marginalRows s) := by
    obtain ⟨a,model⟩ := live
    exact ⟨a,(holds_append ..).mpr ⟨model,source_entails_marginals s model⟩⟩
  have presents : AffineRelativeBasis.Presents (marginalRows s) s.1 cross := by
    intro a base
    refine ⟨fun crossing => (same _).mp ((holds_append ..).mpr ⟨crossing,?_⟩),
      fun source => ((holds_append ..).mp ((same _).mpr source)).1⟩
    intro e he
    obtain ⟨g,hg,support⟩ := localized e he
    exact local_consequence hg support
      (fun b hb => ((holds_append ..).mp ((same b).mpr hb)).2 e he) base
  exact AffineRelativeBasis.select_minimal _ _ cross consistent presents

theorem interface_cap_iff (s : State) (live : XORSAT.Satisfiable s.1) (k : Nat) :
    (interfaceRows s).length ≤ k ↔
      ∃ loc cross : Rows, cross.length ≤ k ∧
        (∀ e ∈ loc, ∃ g ∈ layout s, e.vars ⊆ g) ∧
        (∀ a, ((cross ++ loc) : Rows).Holds a ↔ s.1.Holds a) := by
  constructor
  · intro fits
    exact ⟨marginalRows s,interfaceRows s,fits,fun _ => marginals_local,interface_exact s⟩
  · rintro ⟨_,_,fits,locality,same⟩
    exact (interface_minimal s live locality same).trans fits

theorem package_exact (s : State) : Satisfiable (package s).1 ↔ Satisfiable s := by
  apply exists_congr
  intro a
  change ((interfaceRows s ++ marginalRows s) : Rows).Holds a ∧ (ambient s).eval a = true ↔ _
  rw [interface_exact]
  simp [ambient,CNF.eval_append,marks_true]

theorem package_width {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) :
    ∀ r ∈ (package s).1.2, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with used | marked
  · exact width r used
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp marked
    exact le_rfl

/-- Removing the interface leaves every original clause component closed. -/
theorem strip_respects {s : State} {g : Names} (hg : g ∈ layout s) :
    Joint.Respects (Joint.scaffold (Pair.strip (package s).1 (package s).2)) g := by
  intro r hr v hv w hw inside
  rcases List.mem_append.mp hr with ordinary | tagged
  · rcases List.mem_append.mp ordinary with fromBody | fromMark
    · have old : r ∈ ambient s := fromBody
      have seen : r ∈ Joint.scaffold ([],ambient s) := by
        simpa [Joint.scaffold] using old
      exact Joint.group_respects (q := ([],ambient s)) hg r seen v hv w hw inside
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp fromMark
      simp at hv hw
      simpa [hv,hw] using inside
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp tagged
    obtain ⟨source,retained⟩ := List.mem_filter.mp he
    have localRow : e ∈ marginalRows s := by
      rcases List.mem_append.mp source with nominated | kept
      · have chosen : e ∈ (package s).2 := nominated
        simp [chosen] at retained
      · exact kept
    obtain ⟨h,hh,scope⟩ := marginals_local localRow
    simp [Joint.tag,List.map_map,Function.comp_def] at hv hw
    have same := Bridge.groups_overlap (q := ([],ambient s)) hg hh inside (scope hv)
    exact same ▸ scope hw

def decidePackage (cap : Nat) (p : State × Rows) : Option Bool :=
  if p.2.isEmpty then Component.solvePieces cap p.1 else Pair.tryRows cap p.1 p.2

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  if XORSAT.solve s.1 then decidePackage cap (package s) else some false

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2, r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases live : XORSAT.solve s.1 = true
  · have out : decidePackage cap (package s) = some b := by
      simpa only [solveResidual,live,ite_true] using hit
    by_cases empty : (package s).2.isEmpty = true
    · exact (Component.solvePieces_exact (package_width width)
        (by simpa only [decidePackage,empty,ite_true] using out)).trans (package_exact s)
    · have used : (package s).2 ⊆ (package s).1.1 := by
        intro e he
        exact List.mem_append_left _ he
      exact (Pair.tryRows_exact used (package_width width)
        (by simpa only [decidePackage,ite_eq_right empty] using out)).trans (package_exact s)
  · have bit : false = b := by simpa only [solveResidual,ite_eq_right live,Option.some.injEq] using hit
    subst b
    exact iff_of_false Bool.false_ne_true fun ⟨a,source,_⟩ =>
      live ((XORSAT.solve_eq_true_iff s.1).mpr ⟨a,source⟩)

def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,yes,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := reduced (Boundary.header s) t s.1) (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (out : merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]
    exact (joined (each false) (each true) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => Pair.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Pair.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms projectTo_scope
#print axioms marginals_local
#print axioms source_entails_marginals
#print axioms local_consequence
#print axioms interface_exact
#print axioms interface_minimal
#print axioms interface_cap_iff
#print axioms package_exact
#print axioms strip_respects
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Marginal
