import ResidualPhaseRelativeBorderPortChainLocalWires

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open OverlapSubsumption (Aligned AlignedTables)

private theorem point_eq {p q j l : Nat} (h : point p j=point q l) : p=q ∧ j=l := by
  have same : Nat.pair p j=Nat.pair q l := by unfold point at h; omega
  have unpaired := congrArg Nat.unpair same
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using unpaired

private theorem node_ne_helper (f : CNF Nat) (p q j l : Nat) (right : Bool) :
    node f p j≠helper q l right := by
  unfold node
  split <;> cases right <;> simp only [hub,point,helper,Bool.false_eq_true,ite_true,ite_false] <;> omega

private theorem helpers_distinct (p j : Nat) : helper p j false≠helper p j true := by
  simp [helper]

theorem clause_aligned (k : Nat) (f : CNF Nat) (i : Nat) : Aligned (tableAt k f (.clause i)) := by
  have pair (j l : Nat) (ne : j≠l) : point j (k+1)≠point l (k+1) :=
    fun h => ne (point_eq h).1
  have clean : (tableAt k f (.clause i)).scope.Nodup := by
    rw [clause_scope]
    simp [pair _ _ (show 3*i≠3*i+1 by omega),pair _ _ (show 3*i≠3*i+2 by omega),
      pair _ _ (show 3*i+1≠3*i+2 by omega)]
  refine ⟨Table.wellFormed_eq_true.mpr ?_,rfl,clean⟩
  intro w hw
  exact (mem_bitWords ..).mp (List.mem_filter.mp hw).1

theorem encode_shape (k : Nat) (f : CNF Nat) :
    ∀ c∈encode k f, Aligned c ∧ c.scope.length=3 := by
  intro c hc
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  cases s with
  | clause i => exact ⟨clause_aligned k f i,rfl⟩
  | gate p e right =>
    let j := e+(if right then 1 else 0)
    have rows : (⟨3,orRows⟩ : Table).wellFormed=true := by decide
    have names : [node f p j,helper p e false,helper p e true].Nodup := by
      simp [node_ne_helper f p p j e false,node_ne_helper f p p j e true,helpers_distinct]
    exact ⟨⟨rows,rfl,names⟩,rfl⟩

theorem encode_nonempty {f : CNF Nat} (nonempty : f≠[]) (k : Nat) : encode k f≠[] := by
  have length : 0<f.length := List.length_pos_iff.mpr nonempty
  have used : tableAt k f (.clause 0)∈encode k f := List.mem_map_of_mem (clause_site length)
  intro nil
  simp [nil] at used

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires
