import ResidualOppositeBinarySeparatedMixed
import ResidualOppositeBinaryBalanceFeedbackNative

/-! Both signed versions of a mixed candidate make the same two exterior
queries. If both are refuted, the exterior formula itself is impossible. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open ConditionalPartitionParity.Transversal.Range (activeEdge phaseInput)
open Feedback (Target known known_exact excluded offer catalogue catalogue_exact
  parityRow parityRow_exact snapshot snapshot_contains_initial)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 8500
set_option maxHeartbeats 2300000

def bothPinsRefuted (q : Query) (v : Nat) : Bool :=
  unaryImpossible q v false && unaryImpossible q v true

theorem bothPinsRefuted_sound {q : Query} {v : Nat} (hit : bothPinsRefuted q v = true)
    {a : Assignment} (model : AffineUnitPropagation.Holds q a) : False := by
  obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp hit
  cases seen : a v
  · exact unaryImpossible_sound no model seen
  · exact unaryImpossible_sound yes model seen

theorem mixed_exclusion_same {q : Query} (scope : located (other low) q) (b : Bool)
    {u v : Nat} (hu : u < 5) (ug : u ≠ 0) (hv : 5 ≤ v) (s : Bool) :
    excluded (joined (localShell b) q,((u,v),s)) = bothPinsRefuted q v := by
  cases s <;> simp [excluded,bothPinsRefuted,mixed_phase_exact scope b hu ug hv,Bool.and_comm]

theorem mixed_known_exact {q : Query} (scope : located (other low) q) (b : Bool)
    {u v : Nat} (hu : u < 5) (ug : u ≠ 0) (hv : 5 ≤ v) (s : Bool) :
    known ((joined (localShell b) q).1,((u,v),s)) = !XORSAT.solve q.1 := by
  cases solved : XORSAT.solve q.1
  · simp only [Bool.not_false]
    apply known_exact.mpr
    intro a fits
    have base := ((holds_append ..).mp fits).2
    have sat := (XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩
    exact (Bool.false_ne_true (solved.symm.trans sat)).elim
  · simp only [Bool.not_true]
    apply Bool.eq_false_iff.mpr
    intro certified
    obtain ⟨out,base⟩ := (XORSAT.solve_eq_true_iff _).mp solved
    let val := if s then out v else !out v
    let a := glue low (constantOffGuard b val) out
    have model : (joined (localShell b) q).1.Holds a := by
      apply (holds_append ..).mpr
      exact ⟨glue_board_left (localShell_located b).1 (constantOffGuard_model b val).1,
        glue_board_right scope.1 base⟩
    have learned := (parityRow_exact a ((u,v),s)).mp (known_exact.mp certified a model)
    have atU : a u = val := by simp [a,glue,low,hu,constantOffGuard,ug]
    have atV : a v = out v := by simp [a,glue,low,show ¬ v < 5 by omega]
    change (a u ^^ a v) = s at learned
    rw [atU,atV] at learned
    cases s <;> cases bv : out v <;> simp [val,bv] at learned

theorem mixed_offer_exact {q : Query} (scope : located (other low) q) (b : Bool)
    {u v : Nat} (hu : u < 5) (ug : u ≠ 0) (hv : 5 ≤ v) (s : Bool) :
    offer (joined (localShell b) q,((u,v),s)) = bothPinsRefuted q v := by
  rw [offer,mixed_known_exact scope b hu ug hv]
  cases h : XORSAT.solve q.1
  · simp [bothPinsRefuted,unaryImpossible_of_dead_board h]
  · simpa only [Bool.not_true,Bool.false_eq_true,ite_false] using mixed_exclusion_same scope b hu ug hv s

def mixedScan (q : Query) : Bool := q.2.distinctVars.any (bothPinsRefuted q)

def crosses (t : Target) : Prop := t.1.1 < 5 ∧ 5 ≤ t.1.2

private theorem split_vars {q : Query} (b : Bool) (v : Nat) :
    v ∈ (joined (localShell b) q).2.distinctVars ↔
      v ∈ (localShell b).2.distinctVars ∨ v ∈ q.2.distinctVars := by
  simp only [CNF.mem_distinctVars,joined,CNF.vars,List.flatten_append,List.map_append,List.mem_append]

private theorem vars_in_zone {p : Zone} {f : CNF Nat} (body : bodyOn p f) {v : Nat}
    (used : v ∈ f.distinctVars) : p v = true := by
  obtain ⟨r,src,s,h⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  exact body r src (v,s) h

private theorem low_support (b : Bool) (u : Nat) :
    u ∈ (localShell b).2.distinctVars ↔ u = (activeEdge b).1 ∨ u = (activeEdge b).2 := by
  cases b <;> simp [CNF.mem_distinctVars,localShell,localRows,activeEdge,CNF.vars] <;> tauto

private theorem active_port (b : Bool) : (activeEdge b).1 < 5 ∧ (activeEdge b).1 ≠ 0 := by
  cases b <;> decide +kernel

private theorem mixed_candidate {q : Query} (scope : located (other low) q) (b : Bool)
    {v : Nat} (used : v ∈ q.2.distinctVars) (s : Bool) :
    (((activeEdge b).1,v),s) ∈ catalogue (joined (localShell b) q).2 := by
  have hv : 5 ≤ v := by simpa [other,low] using vars_in_zone scope.2 used
  have hu := (active_port b).1
  apply catalogue_exact.mpr
  exact ⟨(split_vars b _).mpr (.inl ((low_support ..).mpr (.inl rfl))),
    (split_vars b _).mpr (.inr used),by change (activeEdge b).1 < v; omega⟩

theorem crossing_candidate_coordinates {q : Query} (scope : located (other low) q) (b : Bool)
    {t : Target} (listed : t ∈ catalogue (joined (localShell b) q).2)
    (cross : crosses t) : t.1.1 ≠ 0 ∧ t.1.2 ∈ q.2.distinctVars := by
  obtain ⟨⟨u,v⟩,s⟩ := t
  have ⟨hu,hv⟩ : u < 5 ∧ 5 ≤ v := cross
  obtain ⟨x,y,_⟩ := catalogue_exact.mp listed
  change u ≠ 0 ∧ v ∈ q.2.distinctVars
  constructor
  · rcases (split_vars b u).mp x with inside | free
    · rcases (low_support b u).mp inside with rfl | rfl <;> cases b <;> decide +kernel
    · have outer : 5 ≤ u := by simpa [other,low] using vars_in_zone scope.2 free
      omega
  · rcases (split_vars b v).mp y with inside | free
    · have inner : v < 5 := by simpa [low] using vars_in_zone (localShell_located b).2 inside
      exact (Nat.not_lt_of_ge hv inner).elim
    · exact free

theorem mixedScan_exact {q : Query} (scope : located (other low) q) (b : Bool) :
    mixedScan q = true ↔ ∃ t ∈ catalogue (joined (localShell b) q).2,
      crosses t ∧ offer (joined (localShell b) q,t) = true := by
  constructor
  · intro seen
    obtain ⟨v,inBody,hit⟩ := List.any_eq_true.mp seen
    have ⟨hu,ug⟩ := active_port b
    have hv : 5 ≤ v := by simpa [other,low] using vars_in_zone scope.2 inBody
    refine ⟨(((activeEdge b).1,v),false),mixed_candidate scope b inBody false,⟨hu,hv⟩,?_⟩
    exact (mixed_offer_exact scope b hu ug hv false).trans hit
  · rintro ⟨⟨⟨u,v⟩,s⟩,present,cross,hit⟩
    obtain ⟨ug,vUsed⟩ := crossing_candidate_coordinates scope b present cross
    have ⟨hu,hv⟩ := cross
    exact List.any_eq_true.mpr ⟨v,vUsed,(mixed_offer_exact scope b hu ug hv s).symm.trans hit⟩

theorem mixedScan_refutes {q : Query} (hit : mixedScan q = true) :
    ¬ ∃ a : Assignment, AffineUnitPropagation.Holds q a := by
  rintro ⟨a,model⟩
  obtain ⟨_,_,both⟩ := List.any_eq_true.mp hit
  exact bothPinsRefuted_sound both model

theorem mixedScan_snapshot_conflict {q : Query} (scope : located (other low) q)
    (hit : mixedScan q = true) (b : Bool) :
    XORSAT.solve (snapshot (joined (localShell b) q)).1 = false := by
  obtain ⟨v,vUsed,zeroOne⟩ := List.any_eq_true.mp hit
  let u := (activeEdge b).1
  have ⟨hu,ug⟩ := active_port b
  have hv : 5 ≤ v := by simpa [other,low] using vars_in_zone scope.2 vUsed
  have existing (s : Bool) : parityRow ((u,v),s) ∈ (snapshot (joined (localShell b) q)).1 :=
    snapshot_contains_initial (mixed_candidate scope b vUsed s)
      ((mixed_offer_exact scope b hu ug hv s).trans zeroOne)
  apply Bool.eq_false_iff.mpr
  intro success
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp success
  have no := (parityRow_exact a ((u,v),false)).mp (model _ (existing false))
  have yes := (parityRow_exact a ((u,v),true)).mp (model _ (existing true))
  exact Bool.false_ne_true (no.symm.trans yes)

def exteriorReject (f : CNF Nat) : Option Bool :=
  if mixedScan (exteriorOnly f) then some false else none

theorem exteriorReject_sound {f : CNF Nat} (hit : exteriorReject f = some false) : ¬ f.Satisfiable := by
  have scan : mixedScan (exteriorOnly f) = true := by
    by_contra missing
    simp [exteriorReject,missing] at hit
  rintro ⟨a,model⟩
  let m (n : Nat) := a (n-5)
  have same : m ∘ ConditionalPartitionParity.Transversal.Range.exterior = a := by
    funext v
    simp [m,ConditionalPartitionParity.Transversal.Range.exterior]
  have yes : (exteriorOnly f).2.eval m = true := by
    change (f.relabel ConditionalPartitionParity.Transversal.Range.exterior).eval m = true
    rw [CNF.eval_relabel,same]
    exact model
  exact mixedScan_refutes scan ⟨m,⟨fun _ h => (List.not_mem_nil h).elim,yes⟩⟩

theorem exteriorReject_both_snapshots {f : CNF Nat} (hit : exteriorReject f = some false) (b : Bool) :
    XORSAT.solve (snapshot (phaseInput f b)).1 = false := by
  have scan : mixedScan (exteriorOnly f) = true := by
    by_contra missing
    simp [exteriorReject,missing] at hit
  rw [shell_phase_product]
  exact mixedScan_snapshot_conflict (exterior_located f) scan b

end CanonicalResidual.OppositeBinaryBalance.Separated
