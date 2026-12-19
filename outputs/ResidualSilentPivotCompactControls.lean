import ResidualSilentPivotCompactNative
import ResidualSignedPacketClosureControls

namespace CanonicalResidual.SilentPivot.Compact.Controls

open Cslib.Logic.PL

private def leftPair : ClauseRow := [(1,true),(2,true)]
private def rightPair : ClauseRow := [(3,true),(4,true)]

def disjointBank : CNF Nat := [leftPair,rightPair]

private def queries : CNF Nat := leftPair.flatMap fun x => rightPair.map fun y => [x,y]

private theorem left_not_right : ∀ l ∈ leftPair,l ∉ rightPair := by decide +kernel

private theorem right_not_left : ∀ l ∈ rightPair,l ∉ leftPair := by decide +kernel

theorem four_cover_rows_necessary (summary : CNF Nat)
    (width : ∀ r ∈ summary,r.length ≤ 2)
    (exactForShort : ∀ r : ClauseRow,r.length ≤ 2 → accepts summary r = covers disjointBank r) :
    4 ≤ summary.length := by
  let images := (summary.map List.toFinset).toFinset
  let required := (queries.map List.toFinset).toFinset
  have count : required.card = 4 := by decide +kernel
  have retained : required ⊆ images := by
    intro wanted used
    obtain ⟨query,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
    obtain ⟨x,hx,branch⟩ := List.mem_flatMap.mp hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp branch
    have passes : covers disjointBank [x,y] = true := by
      apply List.all_eq_true.mpr
      intro r hr
      simp only [disjointBank,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact List.any_eq_true.mpr ⟨x,hx,by simp⟩
      · exact List.any_eq_true.mpr ⟨y,hy,by simp⟩
    obtain ⟨c,hc,within⟩ := List.any_eq_true.mp ((exactForShort [x,y] le_rfl).trans passes)
    have subset : c ⊆ [x,y] := fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp within z hz)
    have self : accepts summary c = true :=
      List.any_eq_true.mpr ⟨c,hc,List.all_eq_true.mpr (fun _ hz => List.contains_iff_mem.mpr hz)⟩
    have valid : covers disjointBank c = true := (exactForShort c (width c hc)).symm.trans self
    have includesX : x ∈ c := by
      obtain ⟨z,hz,select⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid leftPair (by simp [disjointBank]))
      have chosen := List.contains_iff_mem.mp select
      rcases List.mem_cons.mp (subset chosen) with equal | other
      · exact equal ▸ chosen
      · exact (right_not_left y hy ((List.mem_singleton.mp other) ▸ hz)).elim
    have includesY : y ∈ c := by
      obtain ⟨z,hz,select⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid rightPair (by simp [disjointBank]))
      have chosen := List.contains_iff_mem.mp select
      rcases List.mem_cons.mp (subset chosen) with equal | other
      · exact (left_not_right x hx (equal ▸ hz)).elim
      · exact (List.mem_singleton.mp other) ▸ chosen
    have same : c.toFinset = ([x,y] : ClauseRow).toFinset := by
      ext z
      simp only [List.mem_toFinset]
      refine ⟨fun h => subset h,?_⟩
      intro hz
      rcases List.mem_cons.mp hz with rfl | other
      · exact includesX
      · obtain rfl := List.mem_singleton.mp other
        exact includesY
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,hc,same⟩)
  rw [← count]
  exact (Finset.card_le_card retained).trans ((List.toFinset_card_le _).trans_eq (List.length_map ..))

theorem four_cover_rows_attained : (compile disjointBank).length = 4 := by decide +kernel

def triangle : CNF Nat := NAE.encodeRows [[0,1,2],[0,1,3],[0,2,3]]

theorem triangle_compact_without_common_neighbor :
    safe triangle 0 = true ∧
      ∀ y ∈ triangle.vars,y ≠ 0 → ∃ r ∈ triangle,(0,true) ∈ r ∧ (y,true) ∉ r := by decide +kernel

theorem triangle_decided :
    SignedPacket.Closure.solve triangle = none ∧ solve triangle = some true := by decide +kernel

def triangleAnchor : CNF Nat := [(8,true),(9,true),(7,true)] :: triangle

theorem pinned_triangle_decided :
    SignedPacket.Closure.solvePinned (triangleAnchor,[(8,false),(9,false)]) = none ∧
      solvePinned (triangleAnchor,[(8,false),(9,false)]) = some true := by decide +kernel

theorem fano_stays :
    prepare NAE.fano = NAE.fano ∧ solve NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  obtain ⟨noPackets,old,unsat⟩ := SignedPacket.Closure.Controls.fano_fixed_and_undecided
  have steady : step NAE.fano = NAE.fano := by decide +kernel
  have same : prepare NAE.fano = NAE.fano := by rw [prepare,noPackets,closure,Function.iterate_fixed steady]
  refine ⟨same,?_,unsat⟩
  rw [solve,same]
  simpa only [SignedPacket.Closure.solve,noPackets] using old

end CanonicalResidual.SilentPivot.Compact.Controls
