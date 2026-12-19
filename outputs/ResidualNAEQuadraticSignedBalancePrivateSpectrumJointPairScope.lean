import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open Gram (Weight)
set_option maxHeartbeats 1200000

theorem public_key_unique (outside : List Nat) (r : TallyRow) (nd : (TallyProject.names r.1).Nodup) :
    (TallyProject.names (report outside r).1.1).Nodup := by
  apply Bundle.axis_nodup
  exact ((List.filter_sublist (p:=fun p : Weight=>outside.contains p.1)).map Prod.fst).nodup nd

theorem public_key_scope (outside : List Nat) (r : TallyRow) :
    TallyProject.names (report outside r).1.1⊆TallyProject.names r.1 := by
  intro x xm
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp xm
  have live := Bundle.axis_scope (TallyProject.publicPart outside r.1) p pm
  exact ((List.filter_sublist (p:=fun p : Weight=>outside.contains p.1)).map Prod.fst).subset live

theorem compile_key (outside : List Nat) (r q : TallyRow) (d : Data)
    (hit : compile outside r q=some d) : d.1=[] ∨ d.1=(report outside r).1.1 ∨ d.1=(report outside q).1.1 := by
  let a := report outside r
  let b := report outside q
  let k := combineKey a b
  change (if Bundle.compatible k a.1 && Bundle.compatible k b.1 then some (k,a,b) else none)=some d at hit
  by_cases yes : (Bundle.compatible k a.1 && Bundle.compatible k b.1)=true
  · rw [ite_eq_left yes] at hit
    rw [←Option.some.inj hit]
    change k=[] ∨ k=a.1.1 ∨ k=b.1.1
    by_cases empty : k=[]
    · exact Or.inl empty
    · have live : k∈[a.1.1,b.1.1] := Bundle.choose_mem _ empty
      exact Or.inr (by simpa using live)
  · rw [ite_eq_right yes] at hit
    contradiction

theorem reduce_safe (cap : Nat) (outside : List Nat) (r q out : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (hit : reduce cap outside r q=some out) :
    TallyProject.Valid cap out ∧ TallyProject.names out.1⊆(TallyProject.names r.1++TallyProject.names q.1) ∧
      out.2.length≤2*cap+1 ∧ ∀ z∈out.2,|z|≤(cap:Int) := by
  cases c : compile outside r q with
  | none => simp [reduce,c] at hit
  | some d =>
    have eq : project cap d=out := by simpa [reduce,c] using hit
    have valid := compile_valid cap outside r q d rv qv c
    have key := compile_key outside r q d c
    rw [←eq]
    refine ⟨⟨?_,valid.1⟩,?_,?_,?_⟩
    · change (TallyProject.names d.1).Nodup
      rcases key with empty|same|same
      · simp [empty,TallyProject.names]
      · rw [same]; exact public_key_unique outside r rv.1
      · rw [same]; exact public_key_unique outside q qv.1
    · change TallyProject.names d.1⊆_
      rcases key with empty|same|same
      · rw [empty]; simp [TallyProject.names]
      · rw [same]; exact fun _ hm=>List.mem_append_left _ (public_key_scope outside r hm)
      · rw [same]; exact fun _ hm=>List.mem_append_right _ (public_key_scope outside q hm)
    · unfold project TallyProject.box
      exact (List.length_filter_le _ _).trans_eq (by simp)
    · intro z zm
      exact (TallyProject.box_exact cap z).mp (List.mem_filter.mp zm).1

#print axioms compile_key
#print axioms reduce_safe

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair
