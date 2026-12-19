import ResidualAffineDemandGrounding
import ResidualAffineScopedImage

/-! The Mycielskian of a five-cycle survives every one-demand grounding. -/
namespace CanonicalResidual.AffineHallDemands.DemandGrounding.Barrier

open Cslib.Logic.PL Cslib.Complexity PhaseJoin ProjectionWidth
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair

set_option maxHeartbeats 14000000
set_option maxRecDepth 6144

def rim : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(0,4)]
def cycleEdge (i j : Nat) : Bool := rim.contains (i,j) || rim.contains (j,i)

def adjacent (i j : Nat) : Bool :=
  if i == 10 then 5 ≤ j && j < 10
  else if j == 10 then 5 ≤ i && i < 10
  else if i < 5 then
    if j < 5 then cycleEdge i j else cycleEdge i (j-5)
  else if j < 5 then cycleEdge (i-5) j else false

def conflict (x y : Nat) : Bool := x < y &&
  ((x/3 == y/3) || (x%3 == y%3 && adjacent (x/3) (y/3)))

def names : List Nat := List.range 33
def edge (x y : Nat) : Clause Nat := [(x,false),(y,false)]
def frame : CNF Nat := names.flatMap fun x => (names.filter (conflict x)).map (edge x)

def row (i : Nat) : Clause Nat := (List.range 3).map fun c => (3*i+c,true)
def rows : CNF Nat := (List.range 11).map row
def gates : List AffineCertificate.Gate := (List.range 11).map fun i => (3*i,3*i+1,3*i+2,true)
def source : Mixed := (gates.map AffineCertificate.equation,frame)
def raw : CNF Nat := AffineScopedImage.reify gates frame

private theorem row_input : demandRows source = rows := by apply beq_iff_eq.mp; decide +kernel

private theorem repeat_colour (bad u v w : Fin 3) :
    u ≠ bad → v ≠ bad → w ≠ bad → u ≠ v → v ≠ w → u = w := by
  fin_cases bad <;> fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

private def core (i : Fin 5) : Fin 11 := ⟨i.val,by omega⟩
private def copy (i : Fin 5) : Fin 11 := ⟨i.val+5,by omega⟩

private theorem core_adj (i j : Fin 5) (e : cycleEdge i.val j.val = true) :
    adjacent (core i).val (core j).val = true := by
  have hi := i.isLt
  have hj := j.isLt
  have ni : i.val ≠ 10 := by omega
  have nj : j.val ≠ 10 := by omega
  simp [adjacent,core,hi,hj,ni,nj,e]

private theorem copy_adj (i j : Fin 5) (e : cycleEdge i.val j.val = true) :
    adjacent (core i).val (copy j).val = true := by
  have hi := i.isLt
  have ni : i.val ≠ 10 := by omega
  have nj : j.val ≠ 5 := Nat.ne_of_lt j.isLt
  have high : ¬ j.val+5 < 5 := by omega
  simp [adjacent,core,copy,hi,ni,nj,high,e]

private theorem apex_adj (i : Fin 5) : adjacent (copy i).val (10 : Fin 11).val = true := by
  have ne : i.val ≠ 5 := Nat.ne_of_lt i.isLt
  have lo : 5 ≤ i.val+5 := by omega
  have hi : i.val+5 < 10 := by omega
  change adjacent (i.val+5) 10 = true
  simp [adjacent,ne,lo,hi]

private theorem no_colouring (a : Nat → Bool) (base : frame.eval a = true) (needed : rows.eval a = true) : False := by
  have available (i : Fin 11) : ∃ c : Fin 3,a (3*i.val+c.val) = true := by
    have listed : row i.val ∈ rows := List.mem_map_of_mem (List.mem_range.mpr i.isLt)
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp needed _ listed)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨⟨v,List.mem_range.mp hv⟩,on⟩
  classical
  let colour (i : Fin 11) := Classical.choose (available i)
  have selected (i : Fin 11) : a (3*i.val+(colour i).val) = true := Classical.choose_spec (available i)
  have separate (i j : Fin 11) (ij : i.val < j.val) (linked : adjacent i.val j.val = true) : colour i ≠ colour j := by
    intro same
    let x := 3*i.val+(colour i).val
    let y := 3*j.val+(colour j).val
    have hx : x ∈ names := List.mem_range.mpr (by dsimp [x]; omega)
    have hy : y ∈ names := List.mem_range.mpr (by dsimp [y]; omega)
    have ordered : x < y := by dsimp [x,y]; omega
    have rowX : x/3 = i.val := by dsimp [x]; omega
    have rowY : y/3 = j.val := by dsimp [y]; omega
    have colourX : x%3 = (colour i).val := by dsimp [x]; omega
    have colourY : y%3 = (colour j).val := by dsimp [y]; omega
    have clash : conflict x y = true := by simp [conflict,ordered,rowX,rowY,colourX,colourY,same,linked]
    have present : edge x y ∈ frame :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,clash⟩)⟩
    have valid := (CNF.eval_eq_true_iff ..).mp base _ present
    have onX : a x = true := selected i
    have onY : a y = true := selected j
    simp [edge,Clause.eval_cons,Literal.eval,onX,onY] at valid
  let bad := colour 10
  let keep (i : Fin 5) := if colour (core i) = bad then colour (copy i) else colour (core i)
  have rem (i : Fin 5) : keep i ≠ bad := by
    by_cases swap : colour (core i) = bad
    · have different := separate (copy i) 10 (by change i.val+5 < 10; omega) (apex_adj i)
      simpa [keep,swap,bad] using different
    · simp [keep,swap]
  have differs (i j : Fin 5) (ordered : i.val < j.val) (linked : cycleEdge i.val j.val = true) : keep i ≠ keep j := by
    have orig := separate (core i) (core j) ordered (core_adj i j linked)
    by_cases left : colour (core i) = bad <;> by_cases right : colour (core j) = bad
    · exact (orig (left.trans right.symm)).elim
    · have reverse : cycleEdge j.val i.val = true := by simpa [cycleEdge,Bool.or_comm] using linked
      have h := separate (core j) (copy i) (by change j.val < i.val+5; omega) (copy_adj j i reverse)
      simpa [keep,left,right] using h.symm
    · have h := separate (core i) (copy j) (by change i.val < j.val+5; omega) (copy_adj i j linked)
      simpa [keep,left,right] using h
    · simpa [keep,left,right] using orig
  have front := repeat_colour bad (keep 0) (keep 1) (keep 2) (rem 0) (rem 1) (rem 2)
    (differs 0 1 (by decide) (by decide)) (differs 1 2 (by decide) (by decide))
  have rear := repeat_colour bad (keep 2) (keep 3) (keep 4) (rem 2) (rem 3) (rem 4)
    (differs 2 3 (by decide) (by decide)) (differs 3 4 (by decide) (by decide))
  exact differs 0 4 (by decide) (by decide) (front.trans rear)

theorem mixed_unsatisfiable : ¬ Satisfiable source := by
  rintro ⟨a,board,ordinary⟩
  exact no_colouring a ordinary (row_input ▸ demand_rows_sound source board ordinary)

theorem raw_decodes : Raw.decode raw = source := by apply beq_iff_eq.mp; decide +kernel

theorem raw_width : ∀ c ∈ raw,c.length ≤ 3 := by
  have width : raw.all (fun c => Decidable.decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c used => of_decide_eq_true (List.all_eq_true.mp width c used)

theorem raw_unsatisfiable : ¬ raw.Satisfiable := by
  intro sat
  exact mixed_unsatisfiable (raw_decodes ▸ (Raw.decode_sat raw).mpr sat)

private def nearModel (seed x : Nat) : Bool :=
  x == seed || (adjacent (seed/3) (x/3) && x%3 == (seed%3+1)%3)

private theorem seed_probe_controls : names.all (fun x =>
    let q := grounded (prepare source) (x,true)
    (!thin q) && (Relaxation.binaryQuery q).eval (nearModel x)) = true := by decide +kernel

theorem every_demand_phase_unresolved (l : Literal Nat) (used : l ∈ (catalogue (demandRows source))) :
    phase (prepare source) l = none := by
  have choices : catalogue (demandRows source) = names.map (fun x => (x,true)) := by
    apply beq_iff_eq.mp
    decide +kernel
  rw [choices] at used
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
  let q := grounded (prepare source) (x,true)
  have picked : (!thin q) && (Relaxation.binaryQuery q).eval (nearModel x) = true :=
    List.all_eq_true.mp seed_probe_controls x hx
  obtain ⟨wide,model⟩ := Bool.and_eq_true_iff.mp picked
  have notThin : thin q = false := by simpa only [Bool.not_eq_true'] using wide
  have possible := (TwoSAT.solve_eq_true_iff _).mpr ⟨Relaxation.binary_query_width q,⟨nearModel x,model⟩⟩
  change inspect q = none
  simp [inspect,notThin,possible]

theorem mixed_unresolved : attempt source = none := by
  have rootModel : (Relaxation.binaryQuery source).eval (fun _ => false) = true := by decide +kernel
  have rootWide : thin source = false := by decide +kernel
  have binary := (TwoSAT.solve_eq_true_iff _).mpr ⟨Relaxation.binary_query_width source,⟨fun _ => false,rootModel⟩⟩
  have root : inspect source = none := by simp [inspect,rootWide,binary]
  have noReports : reports (prepare source) (demandRows source) =
      (catalogue (demandRows source)).map (fun l => (l,none)) := by
    apply List.map_congr_left
    intro l hl
    rw [every_demand_phase_unresolved l hl]
  have done : verdict (demandRows source) ((catalogue (demandRows source)).map (fun l => (l,none))) = none := by
    apply beq_iff_eq.mp
    decide +kernel
  rw [attempt,root,Option.orElse_none]
  change verdict (demandRows source) (reports (prepare source) (demandRows source)) = none
  exact noReports.symm ▸ done

end CanonicalResidual.AffineHallDemands.DemandGrounding.Barrier
