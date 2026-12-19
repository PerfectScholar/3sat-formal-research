import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank.Closure (labels)
set_option maxHeartbeats 1600000

theorem compile_public_scope (outside : List Nat) (rs : TallyRows) (d : Data) (hit : Bundle.compile outside rs=some d) :
    TallyProject.names d.1⊆rs.flatMap namesOf := by
  let rows := rs.map (report outside)
  let p := chooseKey (rows.map fun r=>r.1.1)
  let h := chooseKey (rows.map fun r=>r.2.1.1)
  change (if rows.all (reportFits p h) then some (p,h,rows.map entry) else none)=some d at hit
  by_cases yes : rows.all (reportFits p h)=true
  · rw [ite_eq_left yes] at hit
    have eq := Option.some.inj hit
    rw [←eq]
    by_cases empty : p=[]
    · intro x xm
      change x∈TallyProject.names p at xm
      simp [empty,TallyProject.names] at xm
    · intro x xm
      have pm : p∈rows.map (fun r=>r.1.1) := choose_mem _ empty
      obtain ⟨r,rm,heq⟩ := List.mem_map.mp pm
      obtain ⟨raw,rawm,rfl⟩ := List.mem_map.mp rm
      change x∈TallyProject.names p at xm
      rw [←heq] at xm
      obtain ⟨w,wm,rfl⟩ := List.mem_map.mp xm
      have before := axis_scope (TallyProject.publicPart outside raw.1) w wm
      have live : w.1∈namesOf raw := ((List.filter_sublist (p:=fun p : Gram.Weight=>outside.contains p.1)).map Prod.fst).subset before
      exact List.mem_flatMap.mpr ⟨raw,rawm,live⟩
  · rw [ite_eq_right yes] at hit
    contradiction

theorem reduce_public_scope (cap : Nat) (outside : List Nat) (rs : TallyRows) (q : TallyRow) (hit : Bundle.reduce cap outside rs=some q) :
    namesOf q⊆rs.flatMap namesOf := by
  cases h : Bundle.compile outside rs with
  | none => simp [Bundle.reduce,h] at hit
  | some d =>
    have eq : Bundle.project cap d=q := by simpa [Bundle.reduce,h] using hit
    rw [←eq]
    exact compile_public_scope outside rs d h

theorem reduce_domain (cap : Nat) (outside : List Nat) (rs : TallyRows) (q : TallyRow) (hit : Bundle.reduce cap outside rs=some q) :
    q.2.length≤2*cap+1 ∧ ∀ z∈q.2,|z|≤(cap:Int) := by
  cases h : Bundle.compile outside rs with
  | none => simp [Bundle.reduce,h] at hit
  | some d =>
    have eq : Bundle.project cap d=q := by simpa [Bundle.reduce,h] using hit
    rw [←eq]
    exact ⟨domain_bound cap d,fun z zm=>(TallyProject.box_exact cap z).mp (List.mem_filter.mp zm).1⟩

theorem choose_scope (cap : Nat) (s out : TallyState) (hit : choose cap s=some out) :
    labels out⊆labels s ∧ out.1=s.1 ∧
    (∀ r∈out.2,r∈s.2 ∨ (r.2.length≤2*cap+1 ∧ ∀ z∈r.2,|z|≤(cap:Int))) := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨q,legalHit,localHit,eq,_⟩ := trial_data cap s t out found
  have good := (legal_exact s t).mp legalHit
  rw [←eq]
  refine ⟨?_,rfl,?_⟩
  · intro x xm
    obtain ⟨r,rm,xv⟩ := List.mem_flatMap.mp xm
    rcases List.mem_cons.mp rm with same|tail
    · subst r
      have live := reduce_public_scope cap (interface s t) [t.1,t.2.1] q localHit xv
      obtain ⟨raw,rawm,xraw⟩ := List.mem_flatMap.mp live
      rcases List.mem_cons.mp rawm with one|two
      · rw [one] at xraw
        exact List.mem_flatMap.mpr ⟨t.1,good.1,xraw⟩
      · rw [List.mem_singleton.mp two] at xraw
        exact List.mem_flatMap.mpr ⟨t.2.1,good.2.1,xraw⟩
    · exact List.mem_flatMap.mpr ⟨r,(rest_mem s t.1 t.2.1 r).mp tail |>.1,xv⟩
  · intro r rm
    rcases List.mem_cons.mp rm with same|tail
    · subst r
      exact Or.inr (reduce_domain cap (interface s t) [t.1,t.2.1] q localHit)
    · exact Or.inl ((rest_mem s t.1 t.2.1 r).mp tail).1

#print axioms compile_public_scope
#print axioms reduce_domain
#print axioms choose_scope

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair
