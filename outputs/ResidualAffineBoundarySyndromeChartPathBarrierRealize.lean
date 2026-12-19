import ResidualAffineBoundarySyndromeChartPathBarrierBounds

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open BinaryTorsoPath.TwoCut.ScopedFlips (tabulate bit bit_tabulate)

set_option maxHeartbeats 1550000

theorem mem_edges {m i : Nat} {S : Finset Nat} :
    i ∈ edges m S ↔ i ∈ S ∨ (1 ∈ S ∧ i = 0) ∨ (m-2 ∈ S ∧ i = m-1) := by
  by_cases left : 1 ∈ S <;> by_cases right : m-2 ∈ S <;> simp [edges,left,right] <;> tauto

theorem blocks_singletons {m : Nat} {S : Finset Nat} (a : Assignment) :
    Blocks m S a ↔ ∃ j ∈ S, Blocks m {j} a := by
  constructor
  · rintro ⟨guard,i,hi,fall⟩
    rcases mem_edges.mp hi with here | ⟨atStart,when⟩ | ⟨atEnd,when⟩
    · exact ⟨i,here,guard,i,mem_edges.mpr (Or.inl (Finset.mem_singleton_self _)),fall⟩
    · exact ⟨1,atStart,guard,i,mem_edges.mpr (Or.inr (Or.inl ⟨Finset.mem_singleton_self _,when⟩)),fall⟩
    · exact ⟨m-2,atEnd,guard,i,mem_edges.mpr (Or.inr (Or.inr ⟨Finset.mem_singleton_self _,when⟩)),fall⟩
  · rintro ⟨j,hj,guard,i,hi,fall⟩
    refine ⟨guard,i,mem_edges.mpr ?_,fall⟩
    rcases mem_edges.mp hi with now | ⟨first,when⟩ | ⟨last,when⟩
    · exact Or.inl ((Finset.mem_singleton.mp now).symm ▸ hj)
    · exact Or.inr (Or.inl ⟨(Finset.mem_singleton.mp first).symm ▸ hj,when⟩)
    · exact Or.inr (Or.inr ⟨(Finset.mem_singleton.mp last).symm ▸ hj,when⟩)

private theorem interior_fall {m j : Nat} (used : j ∈ sources m) (a : Assignment) :
    Falls m a j ↔ a j = true ∧ a (j+1) = false := by
  have bounds := mem_sources.mp used
  simp [Falls,value,show j ≠ 0 by omega,show j ≠ m by omega,show j+1 ≠ m by omega]

private theorem first_fall {m : Nat} (hm : 3 ≤ m) (a : Assignment) :
    Falls m a 0 ↔ a 1 = false := by
  simp [Falls,value,show (1 : Nat) ≠ m by omega]

private theorem last_fall {m : Nat} (hm : 3 ≤ m) (a : Assignment) :
    Falls m a (m-1) ↔ a (m-1) = true := by
  have succ : m-1+1 = m := by omega
  simp [Falls,value,succ,show m-1 ≠ 0 by omega,show m-1 ≠ m by omega,show m ≠ 0 by omega]

def table (m j : Nat) : Entry :=
  ((0,j,j+1),tabulate fun w =>
    !w.1 && ((w.2.1 && !w.2.2) || ((j == 1) && !w.2.1) || ((j+2 == m) && w.2.2)))

theorem table_exact {m j : Nat} (hm : 3 ≤ m) (used : j ∈ sources m) (a : Assignment) :
    BlocksAt (table m j) a ↔ Blocks m {j} a := by
  have endEq : (m-2 = j) ↔ j+2 = m := by omega
  have next : j+2 = m → j+1 = m-1 := by omega
  simp only [table,BlocksAt,bit_tabulate,BinaryTorsoPath.TwoCut.ScopedFlips.restrict,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Blocks]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ((middle | first) | last)
    · exact ⟨j,mem_edges.mpr (Or.inl (Finset.mem_singleton_self _)),(interior_fall used a).mpr middle⟩
    · exact ⟨0,mem_edges.mpr (Or.inr (Or.inl ⟨Finset.mem_singleton.mpr first.1.symm,rfl⟩)),
        (first_fall hm a).mpr (first.1 ▸ first.2)⟩
    · refine ⟨m-1,mem_edges.mpr (Or.inr (Or.inr ⟨Finset.mem_singleton.mpr (endEq.mpr last.1),rfl⟩)),?_⟩
      exact (last_fall hm a).mpr (next last.1 ▸ last.2)
  · rintro ⟨i,hi,falls⟩
    rcases mem_edges.mp hi with middle | ⟨first,atStart⟩ | ⟨last,atEnd⟩
    · obtain rfl := Finset.mem_singleton.mp middle
      exact Or.inl (Or.inl ((interior_fall used a).mp falls))
    · subst i
      have eq : j = 1 := (Finset.mem_singleton.mp first).symm
      exact Or.inl (Or.inr ⟨eq,eq.symm ▸ (first_fall hm a).mp falls⟩)
    · subst i
      have here := endEq.mp (Finset.mem_singleton.mp last)
      exact Or.inr ⟨here,(next here).symm ▸ (last_fall hm a).mp falls⟩

def origins (m : Nat) : List Nat :=
  (List.range m).filter fun j => Decidable.decide (0 < j ∧ j+1 < m)

theorem origins_mem {m j : Nat} : j ∈ origins m ↔ j ∈ sources m := by
  simp only [origins,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_sources]
  omega

theorem origins_count {m : Nat} (hm : 3 ≤ m) : (origins m).length = m-2 := by
  have nodup : (origins m).Nodup := List.Nodup.filter _ List.nodup_range
  have eq : (origins m).toFinset = sources m := by ext j; simp only [List.mem_toFinset,origins_mem]
  rw [← List.toFinset_card_of_nodup nodup,eq,sources_card hm]

def tables (m : Nat) : List Entry := (origins m).map (table m)

theorem tables_count {m : Nat} (hm : 3 ≤ m) : (tables m).length = m-2 := by
  simpa only [tables,List.length_map] using origins_count hm

theorem tables_exact {m : Nat} (hm : 3 ≤ m) (a : Assignment) :
    BlocksAny (tables m) a ↔ a 0 = false := by
  rw [← full_blocks hm,blocks_singletons]
  constructor
  · rintro ⟨e,he,bad⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact ⟨j,origins_mem.mp hj,(table_exact hm (origins_mem.mp hj) a).mp bad⟩
  · rintro ⟨j,hj,bad⟩
    exact ⟨table m j,List.mem_map_of_mem (origins_mem.mpr hj),(table_exact hm hj a).mpr bad⟩

def sourceRow (m i : Nat) : Clause Nat :=
  if i = 0 then [(0,true),(1,true)]
  else if i+1 = m then [(0,true),(i,false)]
  else [(0,true),(i,false),(i+1,true)]

theorem sourceRow_width (m i : Nat) : (sourceRow m i).length ≤ 3 := by
  by_cases first : i = 0 <;> by_cases last : i+1 = m <;> simp [sourceRow,first,last]

theorem sourceRow_exact {m i : Nat} (hm : 3 ≤ m) (within : i < m) (a : Assignment) :
    (sourceRow m i).eval a = false ↔ a 0 = false ∧ Falls m a i := by
  by_cases first : i = 0
  · subst i
    rw [first_fall hm]
    cases h0 : a 0 <;> cases h1 : a 1 <;> simp [sourceRow,Clause.eval_cons,Literal.eval,h0,h1]
  · by_cases last : i+1 = m
    · have atLast : i = m-1 := by omega
      rw [atLast,last_fall hm,← atLast]
      cases h0 : a 0 <;> cases h1 : a i <;> simp [sourceRow,first,last,Clause.eval_cons,Literal.eval,h0,h1]
    · have middle : i ∈ sources m := mem_sources.mpr (by omega)
      rw [interior_fall middle]
      cases h0 : a 0 <;> cases h1 : a i <;> cases h2 : a (i+1) <;>
        simp [sourceRow,first,last,Clause.eval_cons,Literal.eval,h0,h1,h2]

def sourceCNF (m : Nat) : CNF Nat := (List.range m).map (sourceRow m)

theorem sourceCNF_width (m : Nat) : ∀ c ∈ sourceCNF m, c.length ≤ 3 := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact sourceRow_width m i

theorem sourceCNF_exact {m : Nat} (hm : 3 ≤ m) (a : Assignment) :
    (sourceCNF m).eval a = true ↔ a 0 = true := by
  constructor
  · intro sat
    apply Bool.eq_true_of_not_eq_false
    intro guard
    have ⟨_,i,hi,fall⟩ := (full_blocks hm a).mpr guard
    rw [full_edges hm] at hi
    have rowIn : sourceRow m i ∈ sourceCNF m :=
      List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi))
    have accept := (CNF.eval_eq_true_iff ..).mp sat _ rowIn
    have deny := (sourceRow_exact hm (Finset.mem_range.mp hi) a).mpr ⟨guard,fall⟩
    exact Bool.noConfusion (accept.symm.trans deny)
  · intro guard
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    apply Bool.eq_true_of_not_eq_false
    intro no
    exact Bool.noConfusion (guard.symm.trans ((sourceRow_exact hm (List.mem_range.mp hi) a).mp no).1)

theorem tables_source_exact {m : Nat} (hm : 3 ≤ m) (a : Assignment) :
    (sourceCNF m).eval a = true ↔ ¬ BlocksAny (tables m) a := by
  rw [sourceCNF_exact hm,tables_exact hm]
  cases a 0 <;> simp

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier
