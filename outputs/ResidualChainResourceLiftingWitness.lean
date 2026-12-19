import ResidualChainResourceLiftingNative
import ResidualHornBlockNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.Cofactor

private theorem local_horn {r : Clause Nat} (horn : r.IsHorn) (flags : List Nat) :
    (HornBlock.localClause flags r).IsHorn := by
  have included : (HornBlock.localClause flags r).Sublist r := List.filter_sublist
  exact (included.filter Prod.snd).length_le.trans horn

private theorem not_carrier {f : CNF Nat} (apart : separated f = true) {v : Nat} (seat : v ∈ tickets f) :
    v ∉ carriers f := by
  intro seen
  have bad := List.all_eq_true.mp apart v seen
  rw [List.contains_iff_mem.mpr seat] at bad
  contradiction

theorem horn_ready {f : CNF Nat} (cover : f.all coversClause = true) (apart : separated f = true) :
    HornBlock.ready (f,carriers f) = true := by
  apply HornBlock.ready_iff.mpr
  intro r used
  have status := List.all_eq_true.mp cover r used
  rcases Bool.or_eq_true_iff.mp status with decoded | collision
  · rcases Bool.or_eq_true_iff.mp decoded with units | step
    · rcases Bool.or_eq_true_iff.mp units with root | sink
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp root
        rw [(readUnit_exact ..).mp hv]
        exact local_horn (by simp [Clause.IsHorn]) _
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp sink
        rw [(readUnit_exact ..).mp hv]
        exact local_horn (by simp [Clause.IsHorn]) _
    · obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp step
      have seen : e ∈ (network f).1 := List.mem_filterMap.mpr ⟨r,used,he⟩
      have here : e.1 ∈ carriers f :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem seen)))
      have there : e.2.2 ∈ carriers f :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem seen)))
      have seat : e.2.1 ∈ tickets f := List.mem_append_left _ (List.mem_map_of_mem seen)
      rw [(readEdge_exact ..).mp he]
      simp [HornBlock.localClause,Clause.IsHorn,sourceClause,here,there,not_carrier apart seat]
  · obtain ⟨x,y,_,rfl⟩ := table_row (List.mem_filter.mpr ⟨used,collision⟩)
    exact local_horn (by simp [Clause.IsHorn]) _

def replay (p : CNF Nat × TernaryTable.Sample) : TernaryTable.Sample :=
  HornBlock.witnessSample ((p.1,carriers p.1),p.2)

theorem replay_keeps_tickets {f : CNF Nat} (apart : separated f = true) (xs : TernaryTable.Sample)
    {v : Nat} (seat : v ∈ tickets f) :
    TernaryTable.assignment (replay (f,xs)) v = TernaryTable.assignment xs v := by
  rw [replay,HornBlock.witnessSample_exact]
  exact HornBlock.agreement (carriers f) _ _ v (not_carrier apart seat)

theorem replay_exact {f : CNF Nat} (cert : checked f = true) (xs : TernaryTable.Sample)
    (model : (Resources.project f (demands f)).eval (TernaryTable.assignment xs) = true) :
    f.eval (TernaryTable.assignment (replay (f,xs))) = true := by
  obtain ⟨⟨cover,_⟩,apart⟩ := (Bool.and_eq_true_iff.mp cert).imp_left Bool.and_eq_true_iff.mp
  let a := TernaryTable.assignment xs
  have outside : AgreesOutside (carriers f) (restore f a) a := by
    intro v hv
    classical
    simp [restore,hv]
  have possible := (CanonicalResidual.PhaseJoin.Cofactor.project_exact f.eval (carriers f) a).mpr
    ⟨restore f a,outside,restore_exact cert model⟩
  rw [replay,HornBlock.witnessSample_exact]
  exact (HornBlock.witness_exact (HornBlock.residual_horn (horn_ready cover apart) a)).mpr possible

theorem replay_poly : ComputableInPolyTime replay (encPair encCNF HornBlock.encNames) HornBlock.encNames :=
  HornBlock.witnessSample_poly.comp
    (((fst encCNF HornBlock.encNames).prod (carriers_poly.comp (fst encCNF HornBlock.encNames))).prod
      (snd encCNF HornBlock.encNames))

end CanonicalResidual.ChainMatching.Resources.Lifting
