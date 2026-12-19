import ResidualHornSharedProductFactoredTransversalTriangleForestComponents
import ResidualPhaseChoiceExistenceBarrier
import ResidualPhaseChoiceMatchingPivot
import ResidualProbeTrace

/-! Neutralize the sign of a prospective pin in the graph used for discovery.
    Both assigned branches then use the same catalogue of original row positions. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components.Pin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad pad_eval pad_width)
open CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot (summarize)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (mergeAnswers)

set_option maxRecDepth 19500
set_option maxHeartbeats 5500000

def routeLit (v : Nat) (l : Literal Nat) : Literal Nat := (l.1,l.2 || (l.1 == v))

def route (f : CNF Nat) (v : Nat) : CNF Nat := f.map (List.map (routeLit v))

def layout (f : CNF Nat) (v : Nat) : List Scope := parts (route f v)

def fixedValue (v : Nat) (b : Bool) (w : Nat) : Option Bool := if w = v then some b else none

def ModelAt (f : CNF Nat) (v : Nat) (b : Bool) : Prop :=
  ∃ a : Nat → Bool,f.eval a = true ∧ a v = b

def decideRestricted (f : CNF Nat) : Option Bool :=
  if Probe.emptyRow f then some false else Schedule.solve (f.map pad)

def decidePiece (f : CNF Nat) (v : Nat) (b : Bool) (ns : Scope) : Option Bool :=
  decideRestricted ((piece f ns).restrict v b)

def runLayout (f : CNF Nat) (v : Nat) (b : Bool) (scopes : List Scope) : Option Bool :=
  mergeAnswers (scopes.map (decidePiece f v b))

def tryPin (f : CNF Nat) (v : Nat) : Option Bool :=
  let scopes := layout f v
  summarize [runLayout f v false scopes,runLayout f v true scopes]

def solvePiece (f : CNF Nat) : Option Bool :=
  (Schedule.solve f).orElse (fun _ => f.distinctVars.findSome? (tryPin f))

def solve (f : CNF Nat) : Option Bool :=
  if widthCheck f then mergeAnswers ((parts f).map fun ns => solvePiece (piece f ns)) else none

theorem route_size (f : CNF Nat) (v : Nat) : (route f v).length = f.length := by simp [route]

theorem route_width {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (v : Nat) :
    ∀ r ∈ route f v,r.length = 3 := by
  intro r used
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp used
  simpa only [List.length_map] using width old seen

private theorem route_piece {f : CNF Nat} {r : Clause Nat} {ns : Scope} (h : r ∈ piece f ns) (v : Nat) :
    r.map (routeLit v) ∈ piece (route f v) ns := by
  obtain ⟨i,seen,belongs⟩ := piece_mem.mp h
  refine piece_mem.mpr ⟨i,?_,belongs⟩
  rw [route,List.zipIdx_map]
  exact List.mem_map.mpr ⟨(r,i),seen,rfl⟩

theorem nonpivot_conflict_stays {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {v w : Nat}
    {ns ms : Scope} (hns : ns ∈ layout f v) (hms : ms ∈ layout f v)
    {r t : Clause Nat} (atNS : r ∈ piece f ns) (atMS : t ∈ piece f ms)
    (other : w ≠ v) (negative : (w,false) ∈ r) (positive : (w,true) ∈ t) : ns = ms := by
  have negative_ : (w,false) ∈ r.map (routeLit v) :=
    List.mem_map.mpr ⟨(w,false),negative,by simp [routeLit,other]⟩
  have positive_ : (w,true) ∈ t.map (routeLit v) :=
    List.mem_map.mpr ⟨(w,true),positive,rfl⟩
  exact opposite_in_same_part (route_width width v) hns hms
    (route_piece atNS v) (route_piece atMS v) negative_ positive_

private theorem respects_value (v : Nat) (b : Bool) (a : Nat → Bool) :
    Respects (fixedValue v b) a ↔ a v = b := by
  refine ⟨fun h => h v b (by simp [fixedValue]),?_⟩
  intro h w c hit
  by_cases eq : w = v
  · subst w
    simpa [fixedValue,h] using hit
  · simp [fixedValue,eq] at hit

theorem layout_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (v : Nat) (b : Bool) :
    ModelAt f v b ↔ ∀ ns ∈ layout f v,ModelAt (piece f ns) v b := by
  have exact_ := layout_models_exact (fixedValue v b) (areas := layout f v)
    (fun _ h => pieces_cover (route_size f v) h)
    (fun hns hms hit seen no neg pos =>
      nonpivot_conflict_stays width hns hms hit seen (by simpa [fixedValue] using no) neg pos)
  simpa only [ModelAt,respects_value] using exact_

theorem restrict_exact (f : CNF Nat) (v : Nat) (b : Bool) :
    (f.restrict v b).Satisfiable ↔ ModelAt f v b := by
  constructor
  · rintro ⟨a,model⟩
    rw [CNF.eval_restrict] at model
    exact ⟨_,model,Function.update_self ..⟩
  · rintro ⟨a,model,pinned⟩
    exact ⟨a,by rwa [CNF.eval_restrict_of_eq pinned]⟩

private theorem pad_exact (f : CNF Nat) : CNF.Satisfiable (f.map pad) ↔ f.Satisfiable := by
  have same (a : Nat → Bool) : CNF.eval a (f.map pad) = f.eval a := by
    apply Bool.eq_iff_iff.mpr
    rw [CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [pad_eval]
  simp only [CNF.Satisfiable,same]

theorem decide_restricted_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {out : Bool} (hit : decideRestricted f = some out) : out = true ↔ f.Satisfiable := by
  by_cases dead : Probe.emptyRow f = true
  · have r : [] ∈ f := (Probe.emptyRow_iff f).mp dead
    have same : false = out := Option.some.inj (by simpa [decideRestricted,dead] using hit)
    subst out
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,model⟩
    have h := (CNF.eval_eq_true_iff ..).mp model [] r
    simp [Clause.eval_nil] at h
  · have padded : ∀ r ∈ f.map pad,r.length = 3 := by
      intro r used
      obtain ⟨old,seen,rfl⟩ := List.mem_map.mp used
      exact pad_width (fun eq => dead ((Probe.emptyRow_iff f).mpr (eq ▸ seen))) (width old seen)
    exact (Schedule.solve_cnf_exact padded (by simpa [decideRestricted,dead] using hit)).trans (pad_exact f)

theorem decide_piece_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {v : Nat} {b : Bool}
    {ns : Scope} {out : Bool} (hit : decidePiece f v b ns = some out) :
    out = true ↔ ModelAt (piece f ns) v b := by
  have fits : ∀ r ∈ (piece f ns).restrict v b,r.length ≤ 3 := by
    intro r used
    obtain ⟨old,seen,_,rfl⟩ := CNF.mem_restrict.mp used
    exact (List.length_filter_le _ _).trans (Nat.le_of_eq (piece_width width ns old seen))
  exact (decide_restricted_exact fits hit).trans (restrict_exact _ _ _)

theorem run_layout_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {v : Nat} {b out : Bool}
    (hit : runLayout f v b (layout f v) = some out) : out = true ↔ ModelAt f v b :=
  (merge_exact (fun _ _ {_} h => decide_piece_exact width h) hit).trans (layout_exact width v b).symm

private theorem summarize_exact {A : Type} {items : List A} {test : A → Option Bool} {claim : A → Prop}
    (correct : ∀ a ∈ items,∀ {out},test a = some out → (out = true ↔ claim a))
    {out : Bool} (hit : summarize (items.map test) = some out) :
    out = true ↔ ∃ a ∈ items,claim a := by
  unfold summarize at hit
  split at hit
  · rename_i good
    obtain ⟨a,used,yes⟩ := List.mem_map.mp (List.contains_iff_mem.mp good)
    exact iff_of_true (Option.some.inj hit).symm ⟨a,used,(correct a used yes).mp rfl⟩
  · split at hit
    · rename_i all
      have eq : false = out := Option.some.inj hit
      subst out
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,used,on⟩
      have no := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem used))
      exact Bool.false_ne_true ((correct a used no).mpr on)
    · contradiction

theorem try_pin_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {v : Nat} {out : Bool}
    (hit : tryPin f v = some out) : out = true ↔ f.Satisfiable := by
  have exact_ := summarize_exact (items := [false,true])
    (test := fun b => runLayout f v b (layout f v)) (claim := ModelAt f v)
    (fun _ _ {_} h => run_layout_exact width h) hit
  apply exact_.trans
  constructor
  · rintro ⟨b,_,a,on,_⟩
    exact ⟨a,on⟩
  · rintro ⟨a,on⟩
    exact ⟨a v,by cases a v <;> simp,a,on,rfl⟩

theorem try_pin_scope (f : CNF Nat) (v : Nat) :
    let scopes := layout f v
    let a := runLayout f v false scopes
    let b := runLayout f v true scopes
    (tryPin f v).isSome = true ↔ a = some true ∨ b = some true ∨ (a = some false ∧ b = some false) := by
  dsimp only [tryPin]
  generalize runLayout f v false (layout f v) = a
  generalize runLayout f v true (layout f v) = b
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem variable_trials_le {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    f.distinctVars.length ≤ 3*f.length := by
  rw [CNF.length_distinctVars]
  exact CNF.numVars_le_mul_length (fun r used => (width r used).le)

theorem solve_piece_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {out : Bool}
    (hit : solvePiece f = some out) : out = true ↔ f.Satisfiable := by
  cases first : Schedule.solve f with
  | none =>
    have next : f.distinctVars.findSome? (tryPin f) = some out := by simpa [solvePiece,first] using hit
    obtain ⟨v,_,good⟩ := List.exists_of_findSome?_eq_some next
    exact try_pin_exact width good
  | some b => exact Schedule.solve_cnf_exact width (by simpa [solvePiece,first] using hit)

theorem solve_exact {f : CNF Nat} {out : Bool} (hit : solve f = some out) : out = true ↔ f.Satisfiable := by
  by_cases checked : widthCheck f = true
  · have width := (width_check_exact f).mp checked
    have decision : mergeAnswers ((parts f).map (fun ns => solvePiece (piece f ns))) = some out := by
      simpa [solve,checked] using hit
    exact (merge_exact (fun ns _ {_} h => solve_piece_exact (piece_width width ns) h) decision).trans
      (parts_exact width).symm
  · simp [solve,checked] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components.Pin
