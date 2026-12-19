import ResidualHornSharedProductFactoredTransversalTriangleOccurrenceMatching
import ResidualCNFParityEliminationMatchingDemand

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Satisfiable)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear linear_add)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
  (needsZero demands demands_forward demand_eval disjoint_choices_lift)

set_option maxRecDepth 17000
set_option maxHeartbeats 2900000

def ordinaryMenus (f : CNF Nat) : VariableMenus := f.map (List.map Prod.fst)

def referenceBit (f : CNF Nat) (v : Nat) : Bool :=
  ((f.flatten.find? fun l => l.1 == v).getD (v,true)).2

def reflectAssignment (f : CNF Nat) (a : Assignment) : Assignment :=
  fun v => a v + (!referenceBit f v)

def reflectParityRow (f : CNF Nat) (e : Eqn) : Eqn :=
  ⟨e.vars,e.rhs + linear e.vars (fun v => !referenceBit f v)⟩

def reflectedBoard (q : Query) : Equations := q.1.map (reflectParityRow q.2)

def defectMenus (g : Equations) : VariableMenus :=
  (g.filter needsZero).map AffineEquation.vars

def parityDefectReady (q : Query) : Bool :=
  decide (q.1.flatMap AffineEquation.vars).Nodup && decide (ordinaryMenus q.2).flatten.Nodup

def parityDefectMatch (q : Query) : Bool :=
  occurrenceMatch (defectMenus (reflectedBoard q) ++ ordinaryMenus q.2)

def solveParityDefects (q : Query) : Option Bool :=
  if parityDefectReady q then some (parityDefectMatch q) else none

private theorem ordinary_names (f : CNF Nat) :
    (ordinaryMenus f).flatten = f.flatten.map Prod.fst := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [ordinaryMenus,List.map_cons,List.flatten_cons,List.map_append] at ih ⊢
    rw [ih]

private theorem literal_from_name {f : CNF Nat} (nd : (ordinaryMenus f).flatten.Nodup)
    {a b : Literal Nat} (ha : a ∈ f.flatten) (hb : b ∈ f.flatten) (same : a.1 = b.1) : a = b := by
  obtain ⟨i,hi,eq₁⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,eq₂⟩ := List.mem_iff_getElem.mp hb
  have disjoint := ordinary_names f ▸ nd
  have eq : (f.flatten.map Prod.fst)[i]'(by rwa [List.length_map]) =
      (f.flatten.map Prod.fst)[j]'(by rwa [List.length_map]) := by
    simpa only [List.getElem_map,eq₁,eq₂] using same
  have ij := disjoint.getElem_inj_iff.mp eq
  subst j
  exact eq₁.symm.trans eq₂

theorem reference_literal {f : CNF Nat} (nd : (ordinaryMenus f).flatten.Nodup)
    {c : Clause Nat} (hc : c ∈ f) {l : Literal Nat} (hl : l ∈ c) :
    referenceBit f l.1 = l.2 := by
  have member : l ∈ f.flatten := List.mem_flatten.mpr ⟨c,hc,hl⟩
  unfold referenceBit
  cases found : f.flatten.find? (fun t => t.1 == l.1) with
  | none => exact False.elim ((List.find?_eq_none.mp found) l member (by simp))
  | some picked =>
    have bit : (picked.1 == l.1) = true := List.find?_some (p := fun (t : Literal Nat) => t.1 == l.1) found
    have equal : picked.1 = l.1 := beq_iff_eq.mp bit
    rw [literal_from_name nd (List.mem_of_find?_eq_some found) member equal]
    rfl

private theorem reflection_involutive (f : CNF Nat) (a : Assignment) :
    reflectAssignment f (reflectAssignment f a) = a := by
  funext v
  unfold reflectAssignment
  cases referenceBit f v <;> cases a v <;> rfl

private theorem reflected_row (f : CNF Nat) (e : Eqn) (a : Assignment) :
    (reflectParityRow f e).Holds a ↔ e.Holds (reflectAssignment f a) := by
  change linear e.vars a = e.rhs + linear e.vars (fun v => !referenceBit f v) ↔
    linear e.vars (fun v => a v + (!referenceBit f v)) = e.rhs
  rw [linear_add]
  cases linear e.vars a <;> cases linear e.vars (fun v => !referenceBit f v) <;> cases e.rhs <;> decide

theorem reflected_board_exact (q : Query) (a : Assignment) :
    (reflectedBoard q).Holds a ↔ q.1.Holds (reflectAssignment q.2 a) := by
  simp only [reflectedBoard,AffineSystem.Holds,List.forall_mem_map,reflected_row]

private theorem reflected_literal {f : CNF Nat} (nd : (ordinaryMenus f).flatten.Nodup)
    {c : Clause Nat} (hc : c ∈ f) {l : Literal Nat} (hl : l ∈ c) (a : Assignment) :
    reflectAssignment f a l.1 = l.2 ↔ a l.1 = true := by
  unfold reflectAssignment
  rw [reference_literal nd hc hl]
  cases a l.1 <;> cases l.2 <;> decide

theorem positive_menus_exact {f : CNF Nat} (nd : (ordinaryMenus f).flatten.Nodup) (a : Assignment) :
    RealizesMenus a true (ordinaryMenus f) ↔ f.eval (reflectAssignment f a) = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro fit c hc
    obtain ⟨v,hv,bit⟩ := fit _ (List.mem_map_of_mem (f := List.map Prod.fst) hc)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(reflected_literal nd hc hl a).mpr bit⟩
  · intro fit row used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp (fit c hc)
    exact ⟨l.1,List.mem_map_of_mem hl,(reflected_literal nd hc hl a).mp bit⟩

private theorem defect_menus_exact (g : Equations) (a : Assignment) :
    RealizesMenus a false (defectMenus g) ↔ (demands g).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro fit r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact (demand_eval e a).mpr (fit e.vars (List.mem_map_of_mem he))
  · intro fit r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact (demand_eval e a).mp (fit _ (List.mem_map_of_mem he))

private theorem reflected_names (q : Query) :
    (reflectedBoard q).flatMap AffineEquation.vars = q.1.flatMap AffineEquation.vars := by
  simp [reflectedBoard,List.flatMap_map,reflectParityRow]

private theorem defect_flatten (g : Equations) :
    (defectMenus g).flatten = (g.filter needsZero).flatMap AffineEquation.vars := by
  unfold defectMenus
  simp [List.flatMap]

theorem parity_defect_match_exact {q : Query}
    (independent : (q.1.flatMap AffineEquation.vars).Nodup)
    (disjoint : (ordinaryMenus q.2).flatten.Nodup) :
    parityDefectMatch q = true ↔ Satisfiable q := by
  have rowsDistinct : ((reflectedBoard q).flatMap AffineEquation.vars).Nodup := by
    rw [reflected_names]; exact independent
  have demandsDistinct : (defectMenus (reflectedBoard q)).flatten.Nodup := by
    rw [defect_flatten]
    exact ((List.filter_sublist (p := needsZero)).flatMap AffineEquation.vars).nodup rowsDistinct
  rw [parityDefectMatch,occurrence_match_exact,occurrence_matchable_iff demandsDistinct disjoint]
  constructor
  · rintro ⟨a,neg,pos⟩
    obtain ⟨b,fit,lift⟩ := disjoint_choices_lift rowsDistinct ((defect_menus_exact _ a).mp neg)
    have yes : RealizesMenus b true (ordinaryMenus q.2) := by
      intro c hc
      obtain ⟨v,hv,bit⟩ := pos c hc
      exact ⟨v,hv,lift v bit⟩
    exact ⟨_,(reflected_board_exact q b).mp fit,(positive_menus_exact disjoint b).mp yes⟩
  · rintro ⟨a,fit,yes⟩
    let b := reflectAssignment q.2 a
    have undo : reflectAssignment q.2 b = a := reflection_involutive q.2 a
    have affine : (reflectedBoard q).Holds b := (reflected_board_exact q b).mpr (undo.symm ▸ fit)
    exact ⟨b,(defect_menus_exact _ b).mpr (demands_forward affine),
      (positive_menus_exact disjoint b).mpr (undo.symm ▸ yes)⟩

theorem solve_parity_defects_exact {q : Query} {b : Bool}
    (hit : solveParityDefects q = some b) : b = true ↔ Satisfiable q := by
  by_cases ready : parityDefectReady q = true
  · have parts : (q.1.flatMap AffineEquation.vars).Nodup ∧ (ordinaryMenus q.2).flatten.Nodup := by
      simpa [parityDefectReady] using ready
    have eq : parityDefectMatch q = b := by simpa [solveParityDefects,ready] using hit
    rw [← eq]
    exact parity_defect_match_exact parts.1 parts.2
  · simp [solveParityDefects,ready] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
