import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient

open Cslib.Logic.PL
open CanonicalResidual.LiteralSelector.NAEMotif (neg sameRow)

set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

private theorem view_of_perm {r : Row} {a b z : Lit} (same : r.Perm [a,b,z]) :
    (a,b,z) ∈ views r ∨ (b,a,z) ∈ views r := by
  have count := same.length_eq
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w : Lit, r = [u,v,w] := by
    rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨d,t⟩⟩⟩⟩
    · change 0 = 3 at count
      omega
    · change 1 = 3 at count
      omega
    · change 2 = 3 at count
      omega
    · exact ⟨u,v,w,rfl⟩
    · change t.length + 1 + 1 + 1 + 1 = 3 at count
      omega
  have rotation : [a,b,z].Perm [z,a,b] :=
    (view_perm (t := (z,a,b)) (r := [a,b,z]) (by simp [views])).symm
  have ends {x y : Lit} (ordered : [z,x,y].Perm [a,b,z]) :
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    have pair := (ordered.trans rotation).cons_inv
    simpa using (List.perm_pair.mp pair)
  have present : z ∈ [u,v,w] := same.mem_iff.mpr (by simp)
  rcases (by simpa using present : z = u ∨ z = v ∨ z = w) with rfl | rfl | rfl
  · rcases ends same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [views]
  · have lead := view_perm (t := (z,w,u)) (r := [u,z,w]) (by simp [views])
    rcases ends (lead.trans same) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [views]
  · have lead := view_perm (t := (z,u,v)) (r := [u,v,z]) (by simp [views])
    rcases ends (lead.trans same) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [views]

theorem detects_permuted_pair {f : Formula} {r s : Row} {a b z : Lit}
    (ar : r ∈ f) (bs : s ∈ f) (first : r.Perm [a,b,z]) (second : s.Perm [a,b,neg z])
    (distinct : a.1 ≠ b.1) :
    (a.1,b.1,a.2 == b.2) ∈ edges f ∨ (b.1,a.1,a.2 == b.2) ∈ edges f := by
  have add {t : Triple} (appears : t ∈ views r) (apart : t.1.1 ≠ t.2.1.1)
      (partner : s.Perm (mateRow t)) : toEdge t ∈ edges f := by
    have same : sameRow s (mateRow t) = true := by
      simp [sameRow,List.all_eq_true,partner.mem_iff]
    have pass : offer f t = true := Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr apart,List.any_eq_true.mpr ⟨s,bs,by simp [same]⟩⟩
    exact List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨r,ar,appears⟩,pass⟩))
  rcases view_of_perm first with direct | reversed
  · exact .inl (add direct distinct second)
  · have partner : s.Perm (mateRow (b,a,z)) := second.trans (.swap b a [neg z])
    have comm : (b.2 == a.2) = (a.2 == b.2) := by cases a.2 <;> cases b.2 <;> rfl
    exact .inr (by simpa only [toEdge,comm] using add reversed distinct.symm partner)

private def reorderedWire : Formula := [[(2,true),(0,true),(1,false)],[(1,true),(2,true),(0,false)]]

theorem reordered_complement_wire :
    (0,1,false) ∈ edges reorderedWire ∧ prepare reorderedWire = [] ∧ solve reorderedWire = some true := by
  decide +kernel

private def evenCycle : Formula := wire 0 1 3 ++ wire 1 2 4 ++ wire 2 0 5

private def oddCycle : Formula := wire 0 1 3 ++ wire 1 2 4 ++
  [[(2,true),(0,true),(5,true)],[(2,true),(0,true),(5,false)]]

theorem matched_cycle_outcomes : evenCycle.map (List.map Prod.fst) = oddCycle.map (List.map Prod.fst) ∧
    consistent evenCycle = true ∧ consistent oddCycle = false ∧ prepare evenCycle = [] ∧
    prepare oddCycle = [[]] ∧ solve evenCycle = some true ∧ solve oddCycle = some false := by
  decide +kernel

private def body : Formula := [[(0,true),(1,true),(2,true)]]

theorem wired_body_replay : (wired body).length = 15 ∧ prepare (wired body) = body.relabel port := by
  decide +kernel

#print axioms reordered_complement_wire
#print axioms matched_cycle_outcomes
#print axioms wired_body_replay
#print axioms detects_permuted_pair

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient
