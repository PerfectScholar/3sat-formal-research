import ResidualGuardedLayerBankBranchPortVetoPaths
import ResidualCommonPivotNative

/-! Test the phase opposed to the sign of a detected common literal.
If the binary phase refutes it, retain the other cofactor with its unit. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1550000

def atPivot (f : CNF Nat) (l : Literal Nat) : Option (CNF Nat) :=
  if TwoSAT.solve (CommonPivot.branch f l.1 (!l.2)) then none else some (CommonPivot.branch f l.1 l.2)

def collapse (f : CNF Nat) : Option (CNF Nat) :=
  if f.all (fun r => decide (r.length ≤ 3)) then (CommonPivot.find f).bind (atPivot f) else none

theorem phase_exact {f : CNF Nat} {v : Nat} (common : CommonPivot.common f v = true)
    (width : ∀ r ∈ f,r.length ≤ 3) (b : Bool) :
    TwoSAT.solve (CommonPivot.branch f v b) = true ↔ ∃ a,a v = b ∧ f.eval a = true := by
  have narrow : ∀ r ∈ CommonPivot.branch f v b,r.length ≤ 2 := CommonPivot.branch_binary common width b
  rw [TwoSAT.solve_eq_true_iff,and_iff_right narrow]
  exact exists_congr (CommonPivot.branch_eval f v b)

attribute [local irreducible] TwoSAT.solve in
theorem collapse_exact {f g : CNF Nat} (found : collapse f = some g) :
    Binary g ∧ ∀ a,g.eval a = true ↔ f.eval a = true := by
  unfold collapse at found
  split at found
  · rename_i widthTest
    have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [List.all_eq_true] using widthTest
    cases h : CommonPivot.find f with
    | none => simp [h] at found
    | some l =>
      have common := CommonPivot.find_sound h
      have hit : atPivot f l = some g := by simpa [h] using found
      unfold atPivot at hit
      split at hit
      · cases hit
      · rename_i no
        obtain rfl := Option.some.inj hit
        refine ⟨CommonPivot.branch_binary common width l.2,fun a => (CommonPivot.branch_eval ..).trans ?_⟩
        refine ⟨And.right,fun model => ⟨?_,model⟩⟩
        by_contra apart
        have wrong : a l.1 = !l.2 := by cases ha : a l.1 <;> cases hl : l.2 <;> simp_all
        exact no ((phase_exact common width (!l.2)).mpr ⟨a,wrong,model⟩)
  · cases found

theorem select_width (n : Nat) (js : List Index) : ∀ r ∈ select n js,r.length ≤ 3 := by
  intro r used
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_of_eq (row_length n j)

theorem common_gate (n : Nat) (js : List Index) : CommonPivot.common (select n js) 0 = true := by
  apply (CommonPivot.common_iff ..).mpr
  intro r used
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
  exact ⟨(0,true),List.mem_cons_self,rfl⟩

theorem found_gate (n : Nat) {js : List Index} (nonempty : js ≠ []) :
    CommonPivot.find (select n js) = some (0,true) := by
  cases js with
  | nil => exact (nonempty rfl).elim
  | cons j tail =>
    have good := common_gate n (j::tail)
    change ((row n j).find? (fun l => CommonPivot.common (select n (j::tail)) l.1)) = some (0,true)
    simp [row,good]

theorem drop_gate (n : Nat) (js : List Index) : CommonPivot.branch (select n js) 0 true = [[(0,true)]] := by
  have gone : (select n js).filter (fun r => !CommonPivot.hasSign 0 true r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
    have sat := (CommonPivot.hasSign_iff _ _ _).mpr (show (0,true) ∈ row n j from List.mem_cons_self)
    simp [sat]
  simp [CommonPivot.branch,CommonPivot.restrict,gone]

theorem full_collapses {n : Nat} (positive : 0 < n) : collapse (select n (full n)) = some [[(0,true)]] := by
  have nonempty : full n ≠ [] := by
    intro h
    have count := full_length n
    rw [h,List.length_nil] at count
    omega
  have shape : (select n (full n)).all (fun r => decide (r.length ≤ 3)) = true := by
    simpa [List.all_eq_true] using select_width n (full n)
  have no : TwoSAT.solve (CommonPivot.branch (select n (full n)) 0 false) = false := by
    apply Bool.eq_false_iff.mpr
    intro fit
    obtain ⟨a,off,m⟩ := (phase_exact (common_gate n (full n)) (select_width n (full n)) false).mp fit
    exact Bool.false_ne_true (off.symm.trans ((full_exact positive a).mp m))
  simp [collapse,shape,found_gate n nonempty,atPivot,no,drop_gate]

theorem gap_declines {n : Nat} {js : List Index} (valid : Valid n js) (nonempty : js ≠ [])
    {s : Bool} {i : Nat} (inside : i < n) (gap : (s,i) ∉ js) : collapse (select n js) = none := by
  have shape : (select n js).all (fun r => decide (r.length ≤ 3)) = true := by
    simpa [List.all_eq_true] using select_width n js
  have yes : TwoSAT.solve (CommonPivot.branch (select n js) 0 false) = true :=
    (phase_exact (common_gate n js) (select_width n js) false).mpr
      ⟨witness s i false,by simp [witness],model_at_gap valid inside gap false⟩
  simp [collapse,shape,found_gate n nonempty,atPivot,yes]

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev O := encOption C
private abbrev E := encPair C L

private theorem branchAt_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat =>
    CommonPivot.branch p.1 p.2.1 p.2.2) E C := by
  let q := fst C L
  let l := snd C L
  let place := q.prod l.fst'
  let program := l.snd'.ite ((CommonPivot.branch_poly true).comp place) ((CommonPivot.branch_poly false).comp place)
  exact program.of_enc_eq (fun p => by cases p.2.2 <;> rfl)

theorem atPivot_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => atPivot p.1 p.2) E O := by
  let l := snd C L
  let flip := l.fst'.prod (bool_not.comp l.snd')
  let other := branchAt_poly.comp ((fst C L).prod flip)
  exact (TwoSAT.computableInPolyTime_solve.comp other).ite (const none) ((optionSome C).comp branchAt_poly)

theorem collapse_poly : ComputableInPolyTime collapse C O := by
  let answer := optionElimWithInput (body := atPivot) CommonPivot.find_poly (const none) atPivot_poly
  exact ((computableInPolyTime_all_length_le 3).ite answer (const none)).of_enc_eq
    (fun f => by
      unfold collapse
      cases f.all (fun r => decide (r.length ≤ 3)) <;> cases CommonPivot.find f <;> simp)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths
