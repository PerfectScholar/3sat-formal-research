import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrim
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceLinkedGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim

open SignedSharing (Form Triple rowHolds)
open Cslib.Logic.PL Cslib.Complexity
open Race (linked combined firstExtra secondExtra extras tethers blockName connector)

set_option maxHeartbeats 1650000

private theorem empty_graph (x y : Nat) : Merge.connected [] x y = (x == y) :=
  Bool.eq_iff_iff.mpr ((Anchors.empty_connected x y).trans beq_iff_eq.symm)

private theorem no_report_plain {t : Triple}
    (hx : 2 ≤ t.1) (hy : 2 ≤ t.2.1) (hz : 2 ≤ t.2.2)
    (xy : t.1 ≠ t.2.1) (xz : t.1 ≠ t.2.2) (yz : t.2.1 ≠ t.2.2) :
    Separator.GroundRows.rowReport (0,1) t = none := by
  obtain ⟨x,y,z⟩ := t
  change x ≠ y at xy
  change x ≠ z at xz
  change y ≠ z at yz
  have px0 : 0 ≠ x := by dsimp at hx; omega
  have py0 : 0 ≠ y := by dsimp at hy; omega
  have pz0 : 0 ≠ z := by dsimp at hz; omega
  have px1 : 1 ≠ x := by dsimp at hx; omega
  have py1 : 1 ≠ y := by dsimp at hy; omega
  have pz1 : 1 ≠ z := by dsimp at hz; omega
  have c0 : ([(x,false),(y,true),(z,true)] : Cslib.Logic.PL.Clause Nat).Nodup := by simp [yz]
  have c1 : ([(x,true),(y,false),(z,false)] : Cslib.Logic.PL.Clause Nat).Nodup := by simp [yz]
  simp [Separator.GroundRows.rowReport,Separator.GroundRows.rowFormula,
    Separator.GroundRows.anchorState,Anchors.rowResidual,Anchors.implied,Anchors.rowCNF,
    Anchors.clauseResidual,Anchors.colour,Anchors.narrow,empty_graph,
    px0,py0,pz0,px1,py1,pz1,xy,xz,List.dedup_eq_self.mpr c0,List.dedup_eq_self.mpr c1]

private theorem twin_reports (n : Nat) :
    Separator.GroundRows.rowReport (0,1) (0,firstExtra n,secondExtra n) =
      some [[(firstExtra n,true),(secondExtra n,true)]] ∧
    Separator.GroundRows.rowReport (0,1) (1,firstExtra n,secondExtra n) =
      some [[(firstExtra n,false),(secondExtra n,false)]] := by
  have lt : firstExtra n < secondExtra n := by simp [secondExtra]
  have hi : 1 < firstExtra n := by unfold firstExtra; omega
  have lo : 1 < secondExtra n := hi.trans lt
  have hi0 : 0 < firstExtra n := by omega
  have lo0 : 0 < secondExtra n := by omega
  have c0 : ([(firstExtra n,true),(secondExtra n,true)] : Cslib.Logic.PL.Clause Nat).Nodup := by simp [lt.ne]
  have c1 : ([(firstExtra n,false),(secondExtra n,false)] : Cslib.Logic.PL.Clause Nat).Nodup := by simp [lt.ne]
  simp [Separator.GroundRows.rowReport,Separator.GroundRows.rowFormula,
    Separator.GroundRows.anchorState,Anchors.rowResidual,Anchors.implied,Anchors.rowCNF,
    Anchors.clauseResidual,Anchors.colour,Anchors.narrow,empty_graph,
    hi0.ne,lo0.ne,hi.ne,lo.ne,List.dedup_eq_self.mpr c0,List.dedup_eq_self.mpr c1]

private theorem base_free {n : Nat} {t : Triple} (used : t ∈ (Dominance.Checkpoint.input n).1) :
    2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  obtain ⟨i,_,description⟩ := Race.base_row_block used
  simp only [Race.blockRows,List.mem_cons,List.not_mem_nil,or_false] at description
  rcases description with rfl | rfl | rfl <;> (dsimp [blockName]; omega)

private theorem base_no_report {n : Nat} {t : Triple} (used : t ∈ (Dominance.Checkpoint.input n).1) :
    Separator.GroundRows.rowReport (0,1) t = none := by
  obtain ⟨x,y,z,xy,xz,yz⟩ := base_free used
  exact no_report_plain x y z xy xz yz

private theorem tether_no_report {n i : Nat} (used : i < n) :
    Separator.GroundRows.rowReport (0,1) (connector n i) = none := by
  apply no_report_plain <;> (dsimp [connector,blockName,firstExtra,secondExtra]; omega)

theorem seed_linked_exact (n : Nat) (a : Nat → Bool) :
    (seed (linked n)).eval a = true ↔ a 0 = true ∧ a 1 = false ∧ a (firstExtra n) ≠ a (secondExtra n) := by
  constructor
  · intro yes
    obtain ⟨hi,lo,rows⟩ := seed_reads yes
    have upper := rows _ (Race.twin_rows_linked n).1 _ (twin_reports n).1
    have lower := rows _ (Race.twin_rows_linked n).2 _ (twin_reports n).2
    change a 0 = true at hi
    change a 1 = false at lo
    refine ⟨hi,lo,fun same => ?_⟩
    change a 0 = a (firstExtra n) ∨ a 0 = a (secondExtra n) at upper
    change a 1 = a (firstExtra n) ∨ a 1 = a (secondExtra n) at lower
    rw [← same,or_self,hi] at upper
    rw [← same,or_self,lo] at lower
    exact Bool.noConfusion (upper.trans lower.symm)
  · rintro ⟨hi,lo,two⟩
    apply seed_admits hi lo
    intro r listed f report
    change Separator.GroundRows.rowReport (0,1) r = some f at report
    rcases List.mem_append.mp listed with old | added
    · rcases List.mem_append.mp old with original | pair
      · rw [base_no_report original] at report
        cases report
      · simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at pair
        rcases pair with rfl | rfl <;> exact Race.row_true_of_opposite two
    · obtain ⟨i,seen,rfl⟩ := List.mem_map.mp added
      rw [tether_no_report (List.mem_range.mp seen)] at report
      cases report

private theorem keeps_original {n : Nat} {t : Triple} (used : t ∈ (combined n).1) :
    keep (linked n).2 (seed (linked n)) t = true := by
  rcases List.mem_append.mp used with original | pair
  · change keep (0,1) (seed (linked n)) t = true
    rw [keep,base_no_report original]
    apply (canFail_exact (seed_width (linked n)) t).mpr
    let a (v : Nat) := ((v == 0) || (v == firstExtra n)) || (v == t.1)
    have size (v : Nat) (h : v ∈ Pivot.rowNames t) : v ≠ firstExtra n :=
      Nat.ne_of_lt (Dominance.Checkpoint.input_name_bound original h)
    have yUp := size t.2.1 (by simp [Pivot.rowNames])
    have zUp := size t.2.2 (by simp [Pivot.rowNames])
    obtain ⟨x,y,z,xy,xz,_⟩ := base_free original
    have x1 : 1 ≠ t.1 := by omega
    have h1 : 1 ≠ firstExtra n := by unfold firstExtra; omega
    have v0 : secondExtra n ≠ 0 := by dsimp [secondExtra,firstExtra]; omega
    have vu : secondExtra n ≠ firstExtra n := by unfold secondExtra; omega
    have vx : secondExtra n ≠ t.1 := by
      have small := Dominance.Checkpoint.input_name_bound original
        (show t.1 ∈ Pivot.rowNames t by simp [Pivot.rowNames])
      dsimp [secondExtra,firstExtra]
      omega
    have high : a (firstExtra n) = true := by simp [a]
    have low : a (secondExtra n) = false := by simp [a,v0,vu,vx]
    have scope : a 0 = true ∧ a 1 = false ∧ a (firstExtra n) ≠ a (secondExtra n) := by
      simp [a,x1,h1,high,low]
    refine ⟨a,(seed_linked_exact n a).mpr scope,?_⟩
    have y0 : t.2.1 ≠ 0 := by omega
    have z0 : t.2.2 ≠ 0 := by omega
    have bit₁ : a t.1 = true := by simp [a]
    have bit₂ : a t.2.1 = false := by simp [a,y0,yUp,xy.symm]
    have bit₃ : a t.2.2 = false := by simp [a,z0,zUp,xz.symm]
    simp [rowHolds,bit₁,bit₂,bit₃]
  · simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at pair
    rcases pair with rfl | rfl
    · exact show keep (0,1) (seed (linked n)) _ = true by rw [keep,(twin_reports n).1]
    · exact show keep (0,1) (seed (linked n)) _ = true by rw [keep,(twin_reports n).2]

private theorem drops_tether {n i : Nat} (inside : i < n) :
    keep (linked n).2 (seed (linked n)) (connector n i) = false := by
  change keep (0,1) (seed (linked n)) (connector n i) = false
  rw [keep,tether_no_report inside]
  apply Bool.eq_false_iff.mpr
  intro reject
  obtain ⟨a,seedOk,failed⟩ := (canFail_exact (seed_width (linked n)) _).mp reject
  exact failed (Race.row_true_of_opposite ((seed_linked_exact n a).mp seedOk).2.2)

theorem trim_linked_exact (n : Nat) : trim (linked n) = combined n := by
  apply Prod.ext
  · change (((combined n).1 ++ tethers n).filter (keep (linked n).2 (seed (linked n)))) =
      (combined n).1
    have kept : ((combined n).1.filter (keep (linked n).2 (seed (linked n)))) = (combined n).1 :=
      List.filter_eq_self.mpr (fun _ used => keeps_original used)
    have dropped : ((tethers n).filter (keep (linked n).2 (seed (linked n)))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r used accepted
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      rw [drops_tether (List.mem_range.mp hi)] at accepted
      contradiction
    rw [List.filter_append,kept,dropped,List.append_nil]
  · rfl

theorem solves_linked_with_constant_cap (n : Nat) : solve 8 (linked n) = some true := by
  simp [solve,trim_linked_exact,Race.factored_combined]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim
