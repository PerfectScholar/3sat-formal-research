import ResidualColourPortPhaseForceFactorization
import ResidualBinaryTorsoTwoCutEarly

/-! Combine the two colour orbits of a separating pair without mixing their local witnesses. -/
namespace CanonicalResidual.ColourApexFold.PortPhaseJoin

open PortPhaseForce (Cut Realizes materialize phase_compiled_parts realizes_phase)
open TwoPortProjection (interior interior_member phaseColour)
open TwoPortProjection.Discovery (frame)
open TilePartialScan (parts)
open CanonicalResidual.BinaryTorsoPath.TwoCut.Early (both lane lane_exact fold_both)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)

abbrev Verdict := Option Bool
abbrev Table := Verdict × Verdict
abbrev Prepared := Cut × List (List Nat)
abbrev Region := Cut × List Nat

def guard (q : Cut) (same : Bool) : Bool :=
  !adjacent q.1 q.2.1 q.2.1 && !adjacent q.1 q.2.2 q.2.2 &&
    (!same || !adjacent q.1 q.2.1 q.2.2)

theorem guard_exact {g : Graph} {e : Edge} (apart : e.1 ≠ e.2) (same : Bool) :
    guard (g,e) same = true ↔ Realizes (interior g e []) e same := by
  rw [realizes_phase]
  have first : e.1 ∈ (interior g e []).1 := interior_member.mpr (.inl rfl)
  have last : e.2 ∈ (interior g e []).1 := interior_member.mpr (.inr (.inl rfl))
  have firstLoop := induced_adjacent (g := g) first first
  have lastLoop := induced_adjacent (g := g) last last
  have between := induced_adjacent (g := g) first last
  constructor
  · intro hit
    have ⟨⟨noFirst,noLast⟩,across⟩ := Bool.and_eq_true_iff.mp hit |>.imp
      (fun h => Bool.and_eq_true_iff.mp h) id
    let paint (x : Nat) : Fin 3 := if x = e.1 then 0 else phaseColour same
    have low : paint e.1 = 0 := by simp [paint]
    have high : paint e.2 = phaseColour same := by simp [paint,apart.symm]
    have different (edge : adjacent g e.1 e.2 = true) : (0 : Fin 3) ≠ phaseColour same := by
      cases same
      · decide
      · simp [edge] at across
    refine ⟨paint,?_,low,high⟩
    intro x hx y hy link
    have hX : x = e.1 ∨ x = e.2 := by simpa using interior_member.mp hx
    have hY : y = e.1 ∨ y = e.2 := by simpa using interior_member.mp hy
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · have gone : adjacent g e.1 e.1 = false := by simpa using noFirst
      exact (Bool.false_ne_true (gone.symm.trans (firstLoop.symm.trans link))).elim
    · rw [low,high]
      exact different (between.symm.trans link)
    · rw [high,low]
      exact (different ((adjacent_symm g _ _).symm.trans ((induced_adjacent last first).symm.trans link))).symm
    · have gone : adjacent g e.2 e.2 = false := by simpa using noLast
      exact (Bool.false_ne_true (gone.symm.trans (lastLoop.symm.trans link))).elim
  · rintro ⟨paint,fit,low,high⟩
    have noFirst : adjacent g e.1 e.1 = false := Bool.eq_false_iff.mpr
      (fun edge => fit _ first _ first (firstLoop.trans edge) rfl)
    have noLast : adjacent g e.2 e.2 = false := Bool.eq_false_iff.mpr
      (fun edge => fit _ last _ last (lastLoop.trans edge) rfl)
    have across : same = true → adjacent g e.1 e.2 = false := by
      intro yes
      exact Bool.eq_false_iff.mpr (fun edge => fit _ first _ last (between.trans edge)
        (low.trans (by simp [high,phaseColour,yes])))
    cases same
    · simp [guard,noFirst,noLast]
    · simp [guard,noFirst,noLast,across rfl]

def localSolve (g : Graph) : Verdict :=
  (ColourDomain.HallPeel.solveGraph g).orElse fun _ => EdgeCutFactor.solveGraph g

theorem local_solve_exact {g : Graph} {b : Bool} (hit : localSolve g = some b) : b = true ↔ Colourable g 3 := by
  cases direct : ColourDomain.HallPeel.solveGraph g with
  | none => exact EdgeCutFactor.solve_graph_exact (by simpa [localSolve,direct] using hit)
  | some value =>
    have eq : value = b := by simpa [localSolve,direct] using hit
    subst value
    exact ColourDomain.HallPeel.solve_graph_exact direct

def answer (q : Cut) (same : Bool) : Verdict := localSolve (materialize (q,same))

def query (p : Region) (same : Bool) : Verdict := answer (interior p.1.1 p.1.2 p.2,p.1.2) same

def slot (s : Table) (same : Bool) : Verdict := if same then s.1 else s.2

def start (q : Cut) : Table := (some (guard q true),some (guard q false))

def onInterior (q : Cut) (s : Table) : Table :=
  (lane s.1 (fun _ => answer q true),lane s.2 (fun _ => answer q false))

def advance (q : Cut) (s : Table) (r : List Nat) : Table :=
  if s.1 == some false && s.2 == some false then s
  else onInterior (interior q.1 q.2 r,q.2) s

def collect (p : Prepared) : Table := p.2.foldl (advance p.1) (start p.1)

def inspect (q : Cut) : Table := collect (q,parts (frame q))

theorem advance_at (q : Cut) (s : Table) (r : List Nat) (same : Bool) :
    slot (advance q s r) same = both (slot s same) (query (q,r) same) := by
  unfold advance
  split
  · rename_i dead
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp dead
    cases same <;> simp [slot,beq_iff_eq.mp a,beq_iff_eq.mp b,both]
  · cases same <;> simp [slot,onInterior,lane_exact,query]

private theorem fold_at (q : Cut) (s : Table) (rs : List (List Nat)) (same : Bool) :
    slot (rs.foldl (advance q) s) same = (rs.map fun r => query (q,r) same).foldl both (slot s same) := by
  induction rs generalizing s with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih,advance_at]

theorem collect_at (p : Prepared) (same : Bool) :
    slot (collect p) same =
      if guard p.1 same then meet (p.2.map fun r => query (p.1,r) same) else some false := by
  rw [collect,fold_at,fold_both]
  have initial : slot (start p.1) same = some (guard p.1 same) := by cases same <;> rfl
  rw [initial]
  cases guard p.1 same <;> simp [CanonicalResidual.BinaryTorsoPath.TwoCut.Early.both_true_left,
    CanonicalResidual.BinaryTorsoPath.TwoCut.Early.both_false_left]

private theorem query_exact (q : Cut) (r : List Nat) (same : Bool) {b : Bool}
    (hit : query (q,r) same = some b) :
    b = true ↔ Colourable (materialize ((interior q.1 q.2 r,q.2),same)) 3 :=
  local_solve_exact hit

theorem slot_exact {g : Graph} {e : Edge} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) {same b : Bool} (hit : slot (inspect (g,e)) same = some b) :
    b = true ↔ Realizes g e same := by
  rw [phase_compiled_parts first last apart same]
  have guardModel : guard (g,e) same = true ↔ Colourable (materialize ((interior g e [],e),same)) 3 :=
    (guard_exact apart same).trans (PortPhaseForce.materialize_exact (OnePortPeel.induced_scope _ _)
      (interior_member.mpr (.inl rfl)) (interior_member.mpr (.inr (.inl rfl))) apart same).symm
  change slot (collect ((g,e),parts (frame (g,e)))) same = some b at hit
  rw [collect_at] at hit
  by_cases h : guard (g,e) same = true
  · rw [ite_eq_left h] at hit
    change CutFactor.report ((parts (frame (g,e))).map (fun r => query ((g,e),r) same)) = some b at hit
    cases b
    · refine ⟨by simp,fun all => ?_⟩
      obtain ⟨r,listed,rejected⟩ := List.mem_map.mp (CutFactor.report_false hit)
      exact (query_exact (g,e) r same rejected).mpr (all.2 r listed)
    · refine ⟨fun _ => ⟨guardModel.mp h,fun r listed => ?_⟩,fun _ => rfl⟩
      exact (query_exact (g,e) r same (CutFactor.report_true hit _ (List.mem_map_of_mem listed))).mp rfl
  · rw [ite_eq_right h] at hit
    cases hit
    exact ⟨by simp,fun model => (h (guardModel.mpr model.1)).elim⟩

theorem realizes_either (g : Graph) (e : Edge) :
    Colourable g 3 ↔ Realizes g e true ∨ Realizes g e false := by
  constructor
  · rintro ⟨f,works⟩
    cases h : decide (f e.1 = f e.2)
    · exact .inr ⟨f,works,h⟩
    · exact .inl ⟨f,works,h⟩
  · rintro (⟨f,works,_⟩ | ⟨f,works,_⟩) <;> exact ⟨f,works⟩

def finish (s : Table) : Verdict := ColourDomain.combine s.1 s.2

def atPair (q : Cut) : Verdict := finish (inspect q)

theorem at_pair_exact {g : Graph} {e : Edge} (first : e.1 ∈ g.1) (last : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) {b : Bool} (hit : atPair (g,e) = some b) : b = true ↔ Colourable g 3 := by
  have votes (x y : Verdict) :
      (ColourDomain.combine x y = some true → x = some true ∨ y = some true) ∧
      (ColourDomain.combine x y = some false → x = some false ∧ y = some false) := by
    revert x y
    decide +kernel
  rw [realizes_either g e]
  cases b
  · obtain ⟨same,diff⟩ := (votes _ _).2 hit
    refine ⟨by simp,fun model => ?_⟩
    exact model.elim (fun yes => (slot_exact first last apart (same := true) same).mpr yes)
      (fun yes => (slot_exact first last apart (same := false) diff).mpr yes)
  · refine ⟨fun _ => ?_,fun _ => rfl⟩
    exact ((votes _ _).1 hit).imp (fun yes => (slot_exact first last apart (same := true) yes).mp rfl)
      (fun yes => (slot_exact first last apart (same := false) yes).mp rfl)

def scan (g : Graph) : Verdict := (PairQuotient.candidates g).findSome? fun e => atPair (g,e)

theorem scan_exact {g : Graph} {b : Bool} (hit : scan g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨e,used,vote⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨first,last,lt,_⟩ := PairQuotient.mem_candidates.mp used
  exact at_pair_exact first last lt.ne vote

end CanonicalResidual.ColourApexFold.PortPhaseJoin
