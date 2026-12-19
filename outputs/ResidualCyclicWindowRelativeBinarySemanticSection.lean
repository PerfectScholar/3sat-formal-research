import ResidualImplicationSyndromeScaffoldPeriodsNative
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleRepeatNative
import ResidualAffineAdaptiveOrbitNative

/-! Keep one grounded representative per repairable semantic binary-frame orbit. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open AffineTriangularPivots (pivots sameAt Homogeneous xor_twice)
open FlipNormalization (Stabilizes)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open SeparatorRank (Model candidates)
open SeparatorRank.Saturation (mem_names)

namespace Periods
export CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
  (directions directions_exact directions_poly quotient quotient_model framed framed_exact framed_poly)
namespace Repair
export CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Repair
  (relax relax_exact relax_poly)
end Repair
end Periods

namespace Grounding
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround
  (reduceRow reduce_row_exact reduce_row_support reduce_row_poly)
end Grounding

set_option maxRecDepth 14000
set_option maxHeartbeats 1750000

def pins (ns : List Nat) : Clause Nat := ns.map fun v => (v,false)

def zeroAt (ns : List Nat) (a : Nat → Bool) : Prop := sameAt ns a (fun _ => false)

def clear (ns : List Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if ns.contains v then false else a v

def ground (s : State) (ns : List Nat) : State :=
  (s.1.map (Grounding.reduceRow (pins ns)),s.2.restrictList (pins ns))

private theorem pins_exact (ns : List Nat) (a : Nat → Bool) :
    (∀ l ∈ pins ns, a l.1 = l.2) ↔ zeroAt ns a := by
  simp [pins,zeroAt,sameAt]

private theorem clear_pins (ns : List Nat) (a : Nat → Bool) : zeroAt ns (clear ns a) := by
  intro v hv
  simp [clear,hv]

private theorem clear_agrees (ns : List Nat) (a : Nat → Bool) (fixed : zeroAt ns a) : clear ns a = a := by
  funext v
  by_cases h : v ∈ ns
  · simpa [clear,h] using (fixed v h).symm
  · simp [clear,h]

theorem clear_is_assign (ns : List Nat) (a : Nat → Bool) : CNF.applyAssignList (pins ns) a = clear ns a := by
  induction ns with
  | nil => rfl
  | cons v rest ih =>
    change Function.update (CNF.applyAssignList (pins rest) a) v false = clear (v :: rest) a
    rw [ih]
    funext x
    by_cases h : x = v <;> simp [clear,h,Function.update]

theorem ground_model (s : State) (ns : List Nat) (a : Nat → Bool) :
    Model (ground s ns) a ↔ Model s (clear ns a) := by
  have rows (e : AffineEquation Nat) :
      (Grounding.reduceRow (pins ns) e).Holds a ↔ (Grounding.reduceRow (pins ns) e).Holds (clear ns a) := by
    have agree (v : Nat) (h : v ∈ (Grounding.reduceRow (pins ns) e).vars) : a v = clear ns a v := by
      have off : v ∉ ns := fun hit =>
        ((Grounding.reduce_row_support _ _ _).mp h).2 ⟨false,List.mem_map_of_mem hit⟩
      simp [clear,off]
    simp only [AffineEquation.Holds,List.map_congr_left agree]
  have affine (e : AffineEquation Nat) :
      (Grounding.reduceRow (pins ns) e).Holds a ↔ e.Holds (clear ns a) :=
    (rows e).trans (Grounding.reduce_row_exact _ _ ((pins_exact ..).mpr (clear_pins ns a)) e)
  have board : (ground s ns).1.Holds a ↔ s.1.Holds (clear ns a) := by
    simp only [ground,AffineSystem.Holds,List.forall_mem_map]
    exact forall₂_congr fun e _ => affine e
  have clauses : ((ground s ns).2.eval a = true) ↔ s.2.eval (clear ns a) = true := by
    simp only [ground,CNF.eval_restrictList,clear_is_assign]
  exact and_congr board clauses

theorem ground_omits (s : State) (ns : List Nat) {v : Nat} (pinned : v ∈ ns) :
    v ∉ candidates (ground s ns) := by
  intro used
  rcases mem_names.mp used with ⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩
  · have ordinary : v ∈ (s.2.restrictList (pins ns)).vars := CNF.mem_vars.mpr ⟨r,hr,b,hb⟩
    have outside := (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset s.2 (pins ns)
      (List.mem_toFinset.mpr ordinary))).2
    apply outside
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem pinned))
  · obtain ⟨source,_,rfl⟩ := List.mem_map.mp he
    exact ((Grounding.reduce_row_support _ _ _).mp hv).2 ⟨false,List.mem_map_of_mem pinned⟩

theorem ground_width {s : State} (small : Small s.2) (ns : List Nat) : Small (ground s ns).2 := by
  have within (f : CNF Nat) (ps : Clause Nat) {r : Clause Nat} (used : r ∈ f.restrictList ps) :
      ∃ old ∈ f,r.Sublist old := by
    induction ps generalizing f with
    | nil => exact ⟨r,used,List.Sublist.refl _⟩
    | cons l rest ih =>
      rw [CNF.restrictList_cons] at used
      obtain ⟨mid,hm,sub⟩ := ih (f.restrict l.1 l.2) used
      obtain ⟨old,ho,_,rfl⟩ := CNF.mem_restrict.mp hm
      exact ⟨old,ho,sub.trans List.filter_sublist⟩
  intro r hr
  obtain ⟨old,used,sub⟩ := within s.2 (pins ns) hr
  exact sub.length_le.trans (small old used)

def anchors (s : State) : List Nat := pivots (Periods.directions s.2) (candidates s)

def sectionModel (s : State) (a : Nat → Bool) : Prop := s.2.eval a = true ∧ zeroAt (anchors s) a

private theorem directions_homogeneous {f : CNF Nat} (small : Small f) :
    Homogeneous (Periods.directions f) := by
  have truth := (Periods.directions_exact small (fun _ => false)).mpr (FlipNormalization.zeroStabilizes _)
  intro e he
  have row := truth e he
  change ((e.vars.map fun _ => (false : Bool)).sum) = e.rhs at row
  have zero (vs : List Nat) : ((vs.map fun _ => (false : Bool)).sum) = false := by
    induction vs with
    | nil => rfl
    | cons v rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  exact row.symm.trans (zero e.vars)

theorem frame_representative {s : State} (small : Small s.2) {a : Nat → Bool} (model : s.2.eval a = true) :
    ∃ d, (Periods.directions s.2).Holds d ∧ sectionModel s (FlipNormalization.xor a d) := by
  obtain ⟨d,move,agrees⟩ := AffineTriangularPivots.models_match_pivots
    (directions_homogeneous small) (candidates s) a
  refine ⟨d,move,((Periods.directions_exact small d).mp move a).mp model,?_⟩
  intro v hv
  simp [FlipNormalization.xor,agrees v hv]

theorem section_unique {s : State} (small : Small s.2) {a d : Nat → Bool}
    (direction : (Periods.directions s.2).Holds d)
    (first : zeroAt (anchors s) a) (second : zeroAt (anchors s) (FlipNormalization.xor a d)) :
    sameAt (candidates s) (FlipNormalization.xor a d) a := by
  have homogeneous := directions_homogeneous small
  have onBasis : sameAt (anchors s) d (fun _ => false) := by
    intro v hv
    simpa [FlipNormalization.xor,first v hv] using second v hv
  have zero := AffineTriangularPivots.models_equal_on_names homogeneous (candidates s)
    direction (AffineTriangularPivots.zero_model homogeneous) onBasis
  intro v hv
  simp [FlipNormalization.xor,zero v hv]

/-- A live section formed from all semantic periods has no visible nonzero period. -/
theorem section_rigid {s : State} (small : Small s.2) (live : s.2.Satisfiable) {m : Nat → Bool}
    (stable : Stabilizes (sectionModel s) m) : sameAt (candidates s) m (fun _ => false) := by
  obtain ⟨a,holds⟩ := live
  obtain ⟨d,_,one⟩ := frame_representative small holds
  have next := (stable (FlipNormalization.xor a d)).mp one
  have pinsZero : zeroAt (anchors s) m := by
    intro v hv
    have base : FlipNormalization.xor a d v = false := one.2 v hv
    have result : (FlipNormalization.xor a d v ^^ m v) = false := next.2 v hv
    simpa only [base,Bool.false_xor] using result
  have commute (b d : Nat → Bool) : FlipNormalization.xor (FlipNormalization.xor (FlipNormalization.xor b d) m) d = FlipNormalization.xor b m := by
    funext v
    change (((b v ^^ d v) ^^ m v) ^^ d v) = (b v ^^ m v)
    cases b v <;> cases d v <;> cases m v <;> rfl
  have preserve (b : Nat → Bool) (holds : s.2.eval b = true) : s.2.eval (FlipNormalization.xor b m) = true := by
    obtain ⟨d,hd,rep⟩ := frame_representative small holds
    have yes := ((stable (FlipNormalization.xor b d)).mp rep).1
    have res := ((Periods.directions_exact small d).mp hd (FlipNormalization.xor (FlipNormalization.xor b d) m)).mp yes
    rwa [commute] at res
  have valid : (Periods.directions s.2).Holds m := (Periods.directions_exact small m).mpr fun b =>
    ⟨preserve b,fun h => by simpa only [xor_twice] using preserve (FlipNormalization.xor b m) h⟩
  have homogeneous := directions_homogeneous small
  exact AffineTriangularPivots.models_equal_on_names homogeneous (candidates s)
    valid (AffineTriangularPivots.zero_model homogeneous) pinsZero

def normalize (s : State) : State :=
  let d := Periods.directions s.2
  let ns := pivots d (candidates s)
  ground (Periods.Repair.relax s.1 d,s.2) ns

/-- A reduced model is a zero-pinned representative of an orbit with an original solution. -/
theorem normalize_model {s : State} (small : Small s.2) (a : Nat → Bool) :
    Model (normalize s) a ↔ sectionModel s (clear (anchors s) a) ∧
      ∃ d, Stabilizes (fun v => s.2.eval v = true) d ∧ s.1.Holds (FlipNormalization.xor (clear (anchors s) a) d) := by
  change Model (ground (Periods.quotient s) (anchors s)) a ↔ _
  rw [ground_model]
  let b := clear (anchors s) a
  change (Periods.quotient s).1.Holds b ∧ s.2.eval b = true ↔
    (s.2.eval b = true ∧ zeroAt (anchors s) b) ∧ _
  rw [Periods.quotient_model small b]
  exact ⟨fun ⟨repair,ordinary⟩ => ⟨⟨ordinary,clear_pins _ _⟩,repair⟩,
    fun ⟨⟨ordinary,_⟩,repair⟩ => ⟨repair,ordinary⟩⟩

theorem normalize_sat {s : State} (small : Small s.2) : Satisfiable (normalize s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨rep,d,move,aff⟩ := (normalize_model small a).mp model
    exact ⟨_,aff,(move _).mp rep.1⟩
  · rintro ⟨a,aff,form⟩
    obtain ⟨d,move,rep⟩ := frame_representative small form
    refine ⟨FlipNormalization.xor a d,(normalize_model small _).mpr ?_⟩
    rw [clear_agrees _ _ rep.2]
    exact ⟨rep,d,(Periods.directions_exact small d).mp move,by rwa [xor_twice]⟩

theorem normalize_omits (s : State) {v : Nat} (pinned : v ∈ anchors s) :
    v ∉ candidates (normalize s) := ground_omits _ _ pinned

theorem normalize_width {s : State} (small : Small s.2) : Small (normalize s).2 :=
  ground_width small (anchors s)


def OrbitVisible (s : State) (a : Nat → Bool) :=
  {p : (↑(candidates s).toFinset → Bool) //
    ∃ d, (Periods.directions s.2).Holds d ∧ ∀ v : ↑(candidates s).toFinset,
      p v = (a v.val ^^ d v.val)}

/-- Every visible frame orbit has exactly the cardinality of its independent reads. -/
theorem orbit_count (s : State) (small : Small s.2) (a : Nat → Bool) :
    Nat.card (OrbitVisible s a) = 2 ^ (anchors s).toFinset.card := by
  classical
  let D := Periods.directions s.2
  let ns := candidates s
  have undo (v : Nat) (b : Bool) : (a v ^^ (a v ^^ b)) = b := by
    cases a v <;> cases b <;> rfl
  let equiv : AffineTriangularPivots.Visible D ns ≃ OrbitVisible s a := {
    toFun := fun x => ⟨fun v => a v.val ^^ x.val v, by
      obtain ⟨d,hd,at_⟩ := x.property
      exact ⟨d,hd,fun v => congrArg (fun b => a v.val ^^ b) (at_ v)⟩⟩
    invFun := fun y => ⟨fun v => a v.val ^^ y.val v, by
      obtain ⟨d,hd,at_⟩ := y.property
      exact ⟨d,hd,fun v => (congrArg (fun b => a v.val ^^ b) (at_ v)).trans (undo v.val (d v.val))⟩⟩
    left_inv := fun x => Subtype.ext (funext fun v => undo v.val (x.val v))
    right_inv := fun y => Subtype.ext (funext fun v => undo v.val (y.val v))
  }
  rw [← Nat.card_congr equiv]
  exact AffineTriangularPivots.visible_count (directions_homogeneous small) ns

private theorem normalize_eval (s : State) (a : Nat → Bool) :
    (normalize s).2.eval a = s.2.eval (clear (anchors s) a) := by
  change (s.2.restrictList (pins (anchors s))).eval a = _
  rw [CNF.eval_restrictList,clear_is_assign]

/-- Grounding the complete section leaves a binary frame with no visible nonzero period. -/
theorem normalize_frame_rigid {s : State} (small : Small s.2) (live : s.2.Satisfiable) {m : Nat → Bool}
    (stable : Stabilizes (fun a => (normalize s).2.eval a = true) m) :
    sameAt (normalize s).2.vars m (fun _ => false) := by
  let ns := anchors s
  let restricted := clear ns m
  have same (a : Nat → Bool) : clear ns (FlipNormalization.xor a m) =
      FlipNormalization.xor (clear ns a) restricted := by
    funext v
    by_cases h : v ∈ ns <;> simp [clear,restricted,FlipNormalization.xor,h]
  have forward (a : Nat → Bool) (rep : sectionModel s a) : sectionModel s (FlipNormalization.xor a restricted) := by
    have fixed : clear ns a = a := clear_agrees ns a rep.2
    have held : (normalize s).2.eval a = true := by rw [normalize_eval,fixed]; exact rep.1
    have next := (stable a).mp held
    change (normalize s).2.eval (FlipNormalization.xor a m) = true at next
    rw [normalize_eval] at next
    change s.2.eval (clear ns (FlipNormalization.xor a m)) = true at next
    rw [same,fixed] at next
    refine ⟨next,?_⟩
    intro v used
    change (a v ^^ clear ns m v) = false
    rw [rep.2 v used,clear_pins ns m v used]
    rfl
  have representative : Stabilizes (sectionModel s) restricted := fun a =>
    ⟨forward a,fun h => by simpa only [xor_twice] using forward (FlipNormalization.xor a restricted) h⟩
  have zero := section_rigid small live representative
  intro v kept
  have seen : v ∈ (s.2.restrictList (pins ns)).vars := kept
  obtain ⟨was,off⟩ := Finset.mem_sdiff.mp
    (CNF.vars_restrictList_subset s.2 (pins ns) (List.mem_toFinset.mpr seen))
  have visible : v ∈ candidates s := by
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp was)
    exact mem_names.mpr (.inl ⟨r,hr,b,hb⟩)
  have away : v ∉ ns := fun h => off (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem h)))
  simpa [restricted,clear,away] using zero v visible

#print axioms frame_representative
#print axioms section_unique
#print axioms section_rigid
#print axioms normalize_model
#print axioms normalize_sat
#print axioms normalize_omits
#print axioms orbit_count
#print axioms normalize_frame_rigid

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection
