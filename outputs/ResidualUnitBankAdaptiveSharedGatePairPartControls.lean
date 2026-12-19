import ResidualUnitBankAdaptiveSharedGatePairPartSchedule
import ResidualUnitBankAdaptiveSharedGateTripartite
import ResidualProjectionWidthNeighbors

/-! A 25-name component with the exposed implication 0 → 1. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart.Controls

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows specification)
open BinaryTorsoPath.TwoCut (Query Bits Profile valueAt regions hidden hidden_exact)
open Tripartite (table row sign)

set_option maxHeartbeats 1900000

def bridge (b : Bool) : Clause Nat := [(0,false),(1,true),(11,b)]

def source : CNF Nat := table ++ [bridge true,bridge false]

def query : Query := (source,(0,1))

def interior : Names := TwoTerminal.SignedIncidence.Components.atSeed (hidden query) 9

private theorem row_in_source {i j : Nat} (hi : i < 9) (hj : j < 9) : row i j ∈ source :=
  List.mem_append_left _ (Tripartite.mem_table.mpr ⟨i,hi,j,hj,rfl⟩)

private theorem vari {v : Nat} {r : Clause Nat} {b : Bool} (hr : r ∈ source) (hit : (v,b) ∈ r) :
    v ∈ source.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hit⟩)

private theorem seedActive : 9 ∈ PhaseJoin.Cofactor.Blocks.active (hidden query) := by
  have inRow : (9,sign 0 0) ∈ row 0 0 := by simp [row]
  have live := vari (row_in_source (i := 0) (j := 0) (by decide) (by decide)) inRow
  exact PhaseJoin.Cofactor.Blocks.mem_active.mpr ⟨live,
    (hidden_exact query 9).mpr ⟨live,by decide,by decide⟩⟩

theorem interior_discovered : interior ∈ regions query :=
  TwoTerminal.SignedIncidence.Components.discover_mem.mpr
    (TwoTerminal.SignedIncidence.Components.seed_catalogued seedActive)

private theorem seed_interior : 9 ∈ interior := TwoTerminal.SignedIncidence.Components.seed_hit seedActive

private theorem crosses {r : Clause Nat} {v w : Nat} {b c : Bool} (hr : r ∈ source)
    (here : (v,b) ∈ r) (there : (w,c) ∈ r) (atV : v ∈ interior) (off : w ≠ 0 ∧ w ≠ 1) : w ∈ interior :=
  BinaryTorsoPath.TwoCut.region_closed interior_discovered (TwoTerminal.mem_local.mpr ⟨hr,(v,b),here,atV⟩) there off

private theorem allB (j : Nat) (hj : j < 9) : 18+j ∈ interior :=
  crosses (b := sign 0 j) (c := sign 0 j) (row_in_source (i := 0) (by decide) hj)
    (by simp [row]) (by simp [row]) seed_interior (by omega)

private theorem allA (i : Nat) (hi : i < 9) : 9+i ∈ interior :=
  crosses (b := sign i 0) (c := sign i 0) (row_in_source (j := 0) hi (by decide))
    (by simp [row]) (by simp [row]) (allB 0 (by decide)) (by omega)

private theorem allC (k : Nat) (lower : 2 ≤ k) (upper : k < 9) : k ∈ interior := by
  have onC : (k,sign 0 k) ∈ row 0 k := by simp [row,Nat.mod_eq_of_lt upper]
  exact crosses (b := sign 0 k) (row_in_source (i := 0) (by decide) upper)
    (by simp [row]) onC seed_interior (by omega)

theorem interior_size : interior.length = 25 := by
  let wanted := (List.range 25).map (· + 2)
  have wantedMem (x : Nat) : x ∈ wanted ↔ 2 ≤ x ∧ x < 27 := by
    constructor
    · intro hit
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
      have below := List.mem_range.mp hu
      omega
    · rintro ⟨lower,upper⟩
      exact List.mem_map.mpr ⟨x-2,List.mem_range.mpr (by omega),by omega⟩
  have outerUnique : wanted.Nodup := List.nodup_range.map (fun _ _ eq => Nat.add_right_cancel eq)
  have known := TwoTerminal.SignedIncidence.Components.discover_mem.mp interior_discovered
  have innerUnique := PhaseJoin.Cofactor.Blocks.block_unique known
  have inside : interior ⊆ wanted := by
    intro x hx
    have active := PhaseJoin.Cofactor.Blocks.block_scope known hx
    obtain ⟨used,off0,off1⟩ := (hidden_exact query x).mp (PhaseJoin.Cofactor.Blocks.mem_active.mp active).2
    change x ≠ 0 at off0
    change x ≠ 1 at off1
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    have range : x < 27 := by
      rcases List.mem_append.mp hr with main | extra
      · exact Tripartite.literal_range main hl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
        rcases extra with rfl | rfl <;> simp [bridge] at hl <;> omega
    exact (wantedMem _).mpr ⟨by omega,range⟩
  have complete : wanted ⊆ interior := by
    intro x hx
    obtain ⟨lo,hi⟩ := (wantedMem x).mp hx
    by_cases c : x < 9
    · exact allC x lo c
    · by_cases a : x < 18
      · have eq : 9+(x-9) = x := by omega
        exact eq ▸ allA (x-9) (by omega)
      · have eq : 18+(x-18) = x := by omega
        exact eq ▸ allB (x-18) (by omega)
  exact (Nat.le_antisymm (innerUnique.length_le_of_subset inside) (outerUnique.length_le_of_subset complete)).trans
    (by simp [wanted])

private theorem local_is_source : localRows source interior = source := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply (TwoTerminal.touches_iff ..).mpr
  rcases List.mem_append.mp hr with main | extra
  · obtain ⟨i,hi,j,_,rfl⟩ := Tripartite.mem_table.mp main
    exact ⟨(9+i,sign i j),by simp [row],allA i hi⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl
    · exact ⟨(11,true),by simp [bridge],allA 2 (by decide)⟩
    · exact ⟨(11,false),by simp [bridge],allA 2 (by decide)⟩

private def candidateValue := NeutralPart.privateBit (NeutralPart.neighbors source 9) 9

private theorem model_partitions : (List.range 9).all (fun u =>
    candidateValue (9+u) && !candidateValue (18+u)) = true := by
  decide +kernel

private theorem valid_both {b : Bits} (okay : b.1 = false ∨ b.2 = true) :
    (specification source (0,1) interior b.1 b.2).eval candidateValue = true := by
  rw [specification,local_is_source,CNF.eval_restrict,CNF.eval_restrict]
  let a := Function.update (Function.update candidateValue 1 b.2) 0 b.1
  change source.eval a = true
  have a0 : a 0 = b.1 := by simp [a]
  have a1 : a 1 = b.2 := by simp [a,Function.update_of_ne]
  rw [source,CNF.eval_append,Bool.and_eq_true]
  constructor
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,hi,j,hj,rfl⟩ := Tripartite.mem_table.mp hr
    have yesA := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp model_partitions i (List.mem_range.mpr hi))).1
    have noB := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp model_partitions j (List.mem_range.mpr hj))).2
    cases color : sign i j
    · refine (Clause.eval_eq_true_iff ..).mpr ⟨(18+j,sign i j),by simp [row],?_⟩
      have away0 : 18+j ≠ 0 := by omega
      have away1 : 18+j ≠ 1 := by omega
      simpa [a,Function.update_of_ne away0,Function.update_of_ne away1,color] using noB
    · refine (Clause.eval_eq_true_iff ..).mpr ⟨(9+i,sign i j),by simp [row],?_⟩
      have away0 : 9+i ≠ 0 := by omega
      have away1 : 9+i ≠ 1 := by omega
      simpa [a,Function.update_of_ne away0,Function.update_of_ne away1,color] using yesA
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have forBridge (c : Bool) : (bridge c).eval a = true := by
      rcases okay with off | on
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,false),by simp [bridge],a0.trans off⟩
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨(1,true),by simp [bridge],a1.trans on⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    exact hr.elim (fun eq => eq.symm ▸ forBridge true) (fun eq => eq.symm ▸ forBridge false)

private theorem rejects_one : Probe.scan 0 (specification source (0,1) interior true false) = true := by
  rw [specification,local_is_source]
  let g := (source.restrict 0 true).restrict 1 false
  have unit (b : Bool) : [(11,b)] ∈ g := by
    have rowIn : bridge b ∈ source := by cases b <;> simp [source]
    have first : [(1,true),(11,b)] ∈ source.restrict 0 true :=
      CNF.mem_restrict.mpr ⟨bridge b,rowIn,by simp [bridge],rfl⟩
    exact CNF.mem_restrict.mpr ⟨_,first,by simp,rfl⟩
  apply Probe.trace_scan 0
  exact .unit (11,true) (unit true) (.empty (CNF.mem_restrict.mpr ⟨[(11,false)],unit false,by decide,rfl⟩))

theorem exact_implication_table : profile query interior = ((some true,some true),(some false,some true)) := by
  have present : (9,NeutralPart.neighbors source 9) ∈ sampleBank (localRows source interior) interior := by
    rw [local_is_source]
    exact List.mem_map_of_mem seed_interior
  have yes (b : Bits) (okay : b.1 = false ∨ b.2 = true) : valueAt b (profile query interior) = some true := by
    rw [profile_cell]
    exact classify_of_model present (valid_both okay)
  have no : valueAt (true,false) (profile query interior) = some false := by
    rw [profile_cell]
    exact classify_of_refutation _ rejects_one
  apply Prod.ext <;> apply Prod.ext
  · exact yes (false,false) (Or.inl rfl)
  · exact yes (false,true) (Or.inl rfl)
  · exact no
  · exact yes (true,true) (Or.inr rfl)

theorem replaces_large_interior : offer query interior = some (interior,[[(0,false),(1,true)]]) := by
  have done : complete (profile query interior) = true := by rw [exact_implication_table]; decide
  rw [offer_complete (q := query) (by decide) done,render,exact_implication_table]
  have none : outsideRows source interior = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have here : r ∈ localRows source interior := by rwa [local_is_source]
    have hit := (List.mem_filter.mp here).2
    simp [hit]
  change some (interior,(outsideRows source interior ++ emit (0,1) ((some true,some true),(some false,some true))).dedup) = _
  rw [none]
  rfl

theorem ordinary_pick_changes_source : step source ≠ source := by
  have width : ∀ r ∈ source,r.length ≤ 3 := by
    intro r hr
    rcases List.mem_append.mp hr with main | extra
    · exact (Tripartite.table_linear.1 r main).1.le
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl | rfl <;> decide
  have link : bridge true ∈ source := List.mem_append_right _ List.mem_cons_self
  have listed : (0,1) ∈ BinaryTorsoPath.TwoCut.candidates source := List.mem_flatMap.mpr
    ⟨0,vari (b := false) link (by simp [bridge]),List.mem_map.mpr ⟨1,vari (b := true) link (by simp [bridge]),rfl⟩⟩
  intro fixed
  have stopped := (step_fixed_iff width).mp fixed
  have never := (pick_none_iff source).mp stopped (0,1) listed (by decide) interior interior_discovered
  have yes : complete (profile (source,(0,1)) interior) = true := by
    change complete (profile query interior) = true
    rw [exact_implication_table]
    decide
  exact Bool.false_ne_true (never.symm.trans yes)

theorem implication_requires_binary : ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 1) ∧
    ∀ a : Nat → Bool,g.eval a = true ↔ a 0 = false ∨ a 1 = true := by
  rintro ⟨g,width,same⟩
  let bad : Nat → Bool := fun v => v == 0
  have rejected : ¬ Holds bad (encode g) := by
    intro good
    have wrong := (same bad).mp ((holds_encode g bad).mp good)
    simp [bad] at wrong
  let names : Finset Nat := {0,1}
  have neighbors : ∀ v ∈ names,Holds (LocalWitnessRepair.overwrite bad v (!(bad v))) (encode g) := by
    intro v used
    apply (holds_encode ..).mpr
    apply (same _).mpr
    simp only [names,Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with rfl | rfl <;> decide +kernel
  obtain ⟨r,listed,wide⟩ := width_of_accepting_neighbors (encode g) bad names rejected neighbors
  obtain ⟨clause,here,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp listed).1
  have bound := (List.toFinset_card_le clause).trans (width clause (List.mem_toFinset.mp here))
  have count : names.card = 2 := by decide
  omega

private def unrepresented : CNF Nat := [[(1,false),(2,false)],[(1,false),(2,true)],[(1,true),(2,false)]]

theorem an_unknown_cell_can_be_satisfiable :
    classify unrepresented (sampleBank unrepresented [1,2]) = none ∧ unrepresented.Satisfiable := by
  exact ⟨by decide +kernel,⟨fun _ => false,by decide +kernel⟩⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart.Controls
