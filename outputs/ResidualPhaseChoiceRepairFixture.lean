import ResidualPhaseChoiceRepairExact
import ResidualPhaseChoiceRepairNative
import ResidualPhaseChoiceHellyFixture
import ResidualPhaseChoiceLeafTable

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair

open Cslib.Logic.PL
open ChoicePair (Domain offer allowed)
open BinaryAffine (Lit blocked)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

def bit (off on : Nat) : Clause Nat := [(off,true),(on,true),(on,true)]
def pivotRow : Clause Nat := [(0,true),(1,true),(2,true)]
def pivot : Domain := (pivotRow,0)
def leftSwitch : Domain := (bit 7 8,3)
def rightSwitch : Domain := (bit 9 10,4)
def rows : CNF Nat := [pivotRow,bit 3 4,bit 5 6,leftSwitch.1,rightSwitch.1]

def forbid (a b : Nat) : Clause Nat := [(a,false),(b,false)]
def pairBase : CNF Nat := [forbid 0 3,forbid 1 5,forbid 2 7,forbid 2 9,forbid 7 10,forbid 8 9,
  forbid 4 4,forbid 6 6]
def original : CNF Nat := pairBase ++ rows
def raw : ChoicePair.State := ChoicePair.start pairBase rows
def projected : ChoicePair.State := ChoiceHelly.project raw pivot
def target : ChoicePair.Choice := offer pivot (2,true)

theorem coordinated_repair :
    image raw.2 target leftSwitch (7,true) = (8,true) ∧
    image raw.2 target rightSwitch (9,true) = (10,true) ∧
    allowed projected.2 (offer leftSwitch (8,true)) (offer rightSwitch (9,true)) = false ∧
    allowed projected.2 (offer leftSwitch (7,true)) (offer rightSwitch (10,true)) = false ∧
    allowed projected.2 (offer leftSwitch (8,true)) (offer rightSwitch (10,true)) = true := by
  decide +kernel

theorem joint_move_certified : validates raw.2 target projected = true := by decide +kernel

theorem only_joint_target :
    validates raw.2 (offer pivot (0,true)) projected = false ∧
    validates raw.2 (offer pivot (1,true)) projected = false := by decide +kernel

def offSelection (i : Nat) : Lit := [(0,true),(3,true),(5,true),(7,true),(9,true)].getD i (0,false)

theorem off_selection_is_projected_model : ChoiceHelly.Selects projected offSelection := by
  have audit : projected.1.all (fun d => d.1.contains (offSelection d.2) &&
      projected.1.all (fun e => (d.2 == e.2) ||
        allowed projected.2 (offer d (offSelection d.2)) (offer e (offSelection e.2)))) = true := by
    decide +kernel
  constructor
  · intro d hd
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit d hd)).1
  · intro d hd e he diff
    have right := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit d hd)).2 e he
    simpa [diff] using right

theorem off_selection_has_no_original_witness : ¬ ChoiceHelly.Witness raw pivot offSelection := by
  rintro ⟨z,hz,all⟩
  have check (d : Domain) (hd : d ∈ ChoicePair.others raw.1 pivot)
      (bad : allowed raw.2 (offer pivot z) (offer d (offSelection d.2)) = false) : False :=
    Bool.false_ne_true (bad.symm.trans (all d hd))
  simp only [pivot,pivotRow,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact check ([(3,true)],1) (by decide +kernel) (by decide +kernel)
  · exact check ([(5,true)],2) (by decide +kernel) (by decide +kernel)
  · exact check leftSwitch (by decide +kernel) (by decide +kernel)

theorem synchronized_pivot_comparison : ChoiceHelly.eligible raw pivot = false ∧ eligible raw pivot = true := by
  exact ⟨by decide +kernel,List.any_eq_true.mpr ⟨(2,true),by decide,joint_move_certified⟩⟩

private def palette : List Lit := (List.range 11).map (·,true)

private theorem scope : ChoiceLeaf.Within palette rows := by
  have audit : rows.all (fun r => r.all palette.contains) = true := by decide +kernel
  exact fun r hr l hl => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp audit r hr) l hl)

private theorem agree (pins : List Lit) (_ : pins.length ≤ 2) (covered : pins ⊆ palette) :
    blocked (BinaryAffine.setup original).2 pins = blocked pairBase pins := by
  change blocked (BinaryAffine.summary (BinaryAffine.binaryCore original)
    (BinaryAffine.boundary original)) pins = _
  have core : BinaryAffine.binaryCore original = pairBase := by decide +kernel
  rw [core]
  apply ChoiceLeaf.negative_pairs_blocked (by
    intro r used
    simp only [pairBase,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩)
  · intro l hl
    have audit : palette.all (fun l => (BinaryAffine.boundary original).contains (Unate.flip l)) = true := by
      decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp audit l (covered hl))
  · intro l hl
    have audit : palette.all Prod.snd = true := by decide +kernel
    exact List.all_eq_true.mp audit l (covered hl)

theorem synchronized_formula_satisfiable : attempt original = some false := by
  have inputs : ChoicePath.remaining original = rows := by decide +kernel
  change run (BinaryAffine.setup original).2 (ChoicePath.remaining original) = _
  rw [inputs,run,agree [] (Nat.zero_le _) (List.nil_subset _),ChoiceHelly.start_congr scope agree]
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceRepair

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.coordinated_repair
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.synchronized_pivot_comparison
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.synchronized_formula_satisfiable
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.off_selection_is_projected_model
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.off_selection_has_no_original_witness
