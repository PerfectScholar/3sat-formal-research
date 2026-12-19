import ResidualPhaseRelativeBorderPortChainBranchComponentSolve

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components

open Cslib.Logic.PL Cslib.Logic.PL.CSP

private theorem links_model (f : CNF Nat) (a : Nat → Bool)
    (uniform : ∀ r∈f, ∀ l∈r, ∀ m∈r, a l.1=a m.1) : (Component.links f).eval a=true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨row,known,fromRow⟩ := List.mem_flatMap.mp hc
  cases row with
  | nil => simp [Component.rowLinks] at fromRow
  | cons head tail =>
    obtain ⟨l,used,localRow⟩ := List.mem_flatMap.mp fromRow
    have agree := uniform (head::tail) known head List.mem_cons_self l (List.mem_cons_of_mem _ used)
    exact (CNF.eval_eq_true_iff ..).mp ((Component.equalityRows_eval _ _ a).mpr agree) _ localRow

theorem singleton_parts {f : Tables} (scopes : ∀ c∈f, c.scope≠[]) (distinct : f.Nodup)
    (apart : ∀ c∈f, ∀ d∈f, c≠d → ∀ v∈c.scope, v∉d.scope) :
    ∀ g∈parts f, ∃ c∈f, g=[c] := by
  intro g used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  obtain ⟨v,live,same⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  have appears := CNF.mem_distinctVars.mp live
  rw [CSP.vars_varCNF] at appears
  obtain ⟨c,hc,inC⟩ := List.mem_flatMap.mp appears
  have inS : v∈s := same ▸ Component.zone_seed live
  have rowIn : c∈part f s := (part_mem _ _ _).mpr ⟨hc,zone_closed hs hc inC (seed_mem c (scopes c hc)) inS⟩
  let a := fun w => decide (w∈c.scope)
  have obey : (Component.links f.varCNF).eval a=true := by
    apply links_model
    intro row hr l hl m hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    by_cases eq : d=c
    · subst d
      simp [a,hu,hw]
    · simp [a,apart d hd c hc eq u hu,apart d hd c hc eq w hw]
  have allC (d : Constraint Table Nat) (hd : d∈part f s) : d=c := by
    obtain ⟨original,owner⟩ := (part_mem _ _ _).mp hd
    rw [← same] at owner
    have identical := (Component.zone_mem.mp owner).2 a obey
    have lives : seed d∈c.scope := by
      have yes : a (seed d)=true := identical.symm.trans (by simp [a,inC])
      exact of_decide_eq_true yes
    by_contra neq
    exact apart d original c hc neq _ (seed_mem d (scopes d original)) lives
  have noDup : (part f s).Nodup := distinct.filter _
  have single : (part f s).toFinset={c} := by
    ext w
    simp only [List.mem_toFinset,Finset.mem_singleton]
    exact ⟨allC w,fun eq => eq.symm ▸ rowIn⟩
  have size : (part f s).length=1 := by
    rw [← List.toFinset_card_of_nodup noDup,single,Finset.card_singleton]
  obtain ⟨w,listed⟩ := List.length_eq_one_iff.mp size
  have chosen : w=c := allC w (listed.symm ▸ List.mem_singleton_self w)
  exact ⟨c,hc,listed.trans (congrArg List.singleton chosen)⟩

private def equality (names : Names) : Constraint Table Nat :=
  ⟨⟨4,[[false,false,false,false],[true,true,true,true]]⟩,names⟩

def threeIndependent : Tables :=
  [equality [0,1,2,3],equality [4,5,6,7],equality [8,9,10,11]]

attribute [local irreducible] parts

private theorem example_scopes : ∀ c∈threeIndependent, c.scope≠[] := by
  intro c hc
  simp only [threeIndependent,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private theorem example_apart :
    ∀ c∈threeIndependent, ∀ d∈threeIndependent, c≠d → ∀ v∈c.scope, v∉d.scope := by
  intro c hc d hd unequal v hv
  simp only [threeIndependent,List.mem_cons,List.not_mem_nil,or_false] at hc hd
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    simp_all [equality] <;> omega

theorem example_global_budget_fails : within (threeIndependent,selected threeIndependent)=false := by
  decide

theorem example_each_fits (g : Tables) (used : g∈parts threeIndependent) :
    within (g,selected g)=true ∧ planned g=2 := by
  obtain ⟨c,hc,rfl⟩ := singleton_parts example_scopes (by decide) example_apart g used
  simp only [threeIndependent,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private theorem sum_constant (xs : List Tables) (k : Nat) :
    (xs.map (fun _ => k)).sum=k*xs.length := by
  induction xs with
  | nil => simp
  | cons r tail ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]
    omega

theorem example_total_candidates : ((parts threeIndependent).map planned).sum=6 := by
  have partSizes : (parts threeIndependent).map List.length =
      (parts threeIndependent).map (fun _ => 1) := by
    apply List.map_congr_left
    intro g used
    obtain ⟨_,_,rfl⟩ := singleton_parts example_scopes (by decide) example_apart g used
    rfl
  have total : (parts threeIndependent).length=3 := by
    have size := parts_size example_scopes
    rw [partSizes,sum_constant,Nat.one_mul] at size
    exact size
  have counts : (parts threeIndependent).map planned = (parts threeIndependent).map (fun _ => 2) :=
    List.map_congr_left (fun g used => (example_each_fits g used).2)
  rw [counts,sum_constant,total]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components
