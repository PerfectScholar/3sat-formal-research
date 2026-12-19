import ResidualHornSharedProductFactoredTransversalTriangleOverlapPeel

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.OverlapPeel

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query weight)

set_option maxRecDepth 33000
set_option maxHeartbeats 12000000

private theorem charge_available {F : Equations} {c p : Row} {rest : CNF Nat}
    (inside : p ∈ rest) (h : Guards F c p rest) : ∃ w,charge F c rest = some w := by
  have yes := (guards_exact F c p rest).mpr h
  have neq : rest ≠ [] := List.ne_nil_of_mem inside
  cases found : rest.find? (fun r => guards F c r rest) with
  | none =>
    have no := List.find?_eq_none.mp found p inside
    simp [yes] at no
  | some parent => exact ⟨weight 6 F c - weight 6 F (c ++ parent),by
      simp [charge,neq,find_parent_eq,found]⟩

private theorem choose_head {F : Equations} {c : Row} {rest : CNF Nat} {w : Nat}
    (h : charge F c rest = some w) : choose F (c::rest) = some (rest,w) := by
  simp only [choose,chooseWith,List.zipIdx_cons',List.findSome?_cons,offerWith,List.eraseIdx_cons_zero,
    h,Option.map_some]

private theorem fold_to_parent (F : Equations) (rows : CNF Nat) (parent : Row) (old : Nat)
    (covered : ∀ c ∈ rows,∀ a : Assignment,F.Holds a → c.eval a = false → parent.eval a = false) :
    ∃ paid,rows.foldl (fun s _ => tick F s) (some (rows ++ [parent],old)) = some ([parent],paid) := by
  induction rows generalizing old with
  | nil => exact ⟨old,rfl⟩
  | cons c rest ih =>
    have allowed : Guards F c parent (rest ++ [parent]) := by
      intro _ _ a board first _
      exact covered c List.mem_cons_self a board first
    have inside : parent ∈ rest ++ [parent] := List.mem_append_right _ List.mem_cons_self
    obtain ⟨w,charged⟩ := charge_available inside allowed
    have chosen := choose_head charged
    obtain ⟨paid,done⟩ := ih (old+w) (fun c h => covered c (List.mem_cons_of_mem _ h))
    exact ⟨paid,by simpa [List.foldl_cons,List.cons_append,tick,tickWith,chosen] using done⟩

theorem total_of_dominant_denial (F : Equations) (rows : CNF Nat) (parent : Row)
    (covered : ∀ c ∈ rows,∀ a : Assignment,F.Holds a → c.eval a = false → parent.eval a = false) :
    ∃ w,total (F,rows ++ [parent]) = some w := by
  obtain ⟨mass,fold⟩ := fold_to_parent F rows parent 0 covered
  have next : choose F [parent] = some ([],weight 6 F parent) :=
    choose_head (rest := []) (w := weight 6 F parent) rfl
  refine ⟨mass + weight 6 F parent,?_⟩
  rw [total,totalWith,List.foldl_append,fold]
  simp [tickWith,next]

private def center : Row := [(0,true),(1,true)]

private def fan (n : Nat) : CNF Nat :=
  ((List.range n).map fun i => [(0,true),(1,true),(i+2,true)]) ++ [center]

theorem decides_with_unbounded_simultaneous_denials (n : Nat) :
    solve ([],fan n) = some true ∧
      ((fan n).filter fun c => !c.eval (fun _ => false)).length = n+1 := by
  let leaves : CNF Nat := (List.range n).map fun i => [(0,true),(1,true),(i+2,true)]
  have dominated : ∀ c ∈ leaves,∀ a : Assignment,AffineSystem.Holds ([] : Equations) a →
      c.eval a = false → center.eval a = false := by
    intro r hr a _ no
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff,center] at no ⊢
    exact ⟨no.1,no.2.1⟩
  obtain ⟨mass,paid⟩ := total_of_dominant_denial [] leaves center dominated
  have allRows (r : Row) (used : r ∈ fan n) :
      r.length ≤ 3 ∧ r.eval (fun _ => true) = true ∧ r.eval (fun _ => false) = false := by
    rcases List.mem_append.mp used with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨Nat.le_refl 3,rfl,rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide,rfl,rfl⟩
  have width : AffineClauseVolume.fits ([],fan n) = true :=
    List.all_eq_true.mpr fun r h => decide_eq_true (allRows r h).1
  have ready : XORSAT.solve [] = true := rfl
  have hit : solve ([],fan n) = some (decide (mass < 64)) := by
    change total ([],fan n) = some mass at paid
    simp [solve,ready,width,paid]
  have sat : AffineClauseVolume.Satisfiable ([],fan n) :=
    ⟨fun _ => true,by simp [AffineSystem.Holds],(CNF.eval_eq_true_iff ..).mpr fun r h => (allRows r h).2.1⟩
  have accepted := (solve_exact hit).mpr sat
  refine ⟨by rwa [accepted] at hit,?_⟩
  have kept : (fan n).filter (fun c => !c.eval (fun _ => false)) = fan n :=
    List.filter_eq_self.mpr (fun c used => by rw [(allRows c used).2.2]; rfl)
  rw [kept]
  simp [fan]

private def overlapCore : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(0,true),(2,true),(3,true)],
   [(0,false),(1,false),(3,true)],[(1,true),(2,false),(3,true)],
   [(0,true),(1,false),(2,false)],[(1,true),(2,true),(3,false)],
   [(1,false),(2,true),(3,false)],[(1,true),(2,false),(3,false)],
   [(1,false),(2,false),(3,false)]]

private def tripleCore : CNF Nat := overlapCore ++ [[(0,true),(1,true),(3,true)]]

theorem corrects_overlap_beyond_the_at_most_two_gate :
    AffineClauseVolume.BoundedOverlap.solve ([],overlapCore) = some false ∧
    AffineClauseVolume.BoundedOverlap.solve ([],tripleCore) = none ∧
    solve ([],overlapCore) = some false ∧ solve ([],tripleCore) = some false :=
  ⟨rfl,rfl,rfl,rfl⟩

private def noParent : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(1,true),(4,true)]]

theorem three_intersecting_rows_can_lack_any_parent :
    choose [] noParent = none ∧ noParent.Satisfiable :=
  ⟨rfl,fun _ => true,rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.OverlapPeel
