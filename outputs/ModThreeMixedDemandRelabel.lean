import ModThreeMixedDemandFixedImage

/-! Transport the demand tests across a translation of candidate names
and an equivalent binary context. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRelabel

open Cslib.Logic.PL
open ExclusiveChoice (Scope Demands Exclusive)
open PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 3650000
set_option maxRecDepth 15500

def scopes (m : Nat) (ds : Demands) : Demands := ds.map (List.map (m+·))

private theorem restore (m : Nat) (a : Nat → Bool) : (fun i => a ((m+i)-m)) = a := by
  funext i
  rw [Nat.add_sub_cancel_left]

theorem compatible_transport {m : Nat} {g h : CNF Nat}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i))) (i j : Nat) :
    DemandSupport.compatible (build h) (m+i) (m+j) = DemandSupport.compatible (build g) i j := by
  apply Bool.eq_iff_iff.mpr
  rw [DemandSupport.compatible_exact hSmall,DemandSupport.compatible_exact gSmall]
  constructor
  · rintro ⟨a,model,xi,xj⟩
    exact ⟨fun k => a (m+k),by rwa [← view],xi,xj⟩
  · rintro ⟨a,model,xi,xj⟩
    refine ⟨fun k => a (k-m),?_,?_,?_⟩
    · rw [view,restore,model]
    · simpa using xi
    · simpa using xj

theorem exclusive_transport (m : Nat) (xs : Scope) (a : Nat → Bool) :
    Exclusive (xs.map (m+·)) a ↔ Exclusive xs (fun i => a (m+i)) := by
  constructor
  · intro known i hi j hj xi xj
    exact Nat.add_left_cancel (known (m+i) (List.mem_map_of_mem hi) (m+j) (List.mem_map_of_mem hj) xi xj)
  · intro known i hi j hj xi xj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact congrArg (m+·) (known x hx y hy xi xj)

theorem check_transport {m : Nat} {g h : CNF Nat}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i))) (xs : Scope) :
    ExclusiveChoice.check (build h) (xs.map (m+·)) = ExclusiveChoice.check (build g) xs := by
  apply Bool.eq_iff_iff.mpr
  rw [ExclusiveChoice.check_exact hSmall,ExclusiveChoice.check_exact gSmall]
  constructor
  · intro known a model
    have test := (exclusive_transport m xs (fun k => a (k-m))).mp
      (known (fun k => a (k-m)) (by rw [view,restore,model]))
    rwa [restore] at test
  · intro known a model
    exact (exclusive_transport m xs a).mpr (known (fun i => a (m+i)) (by rwa [← view]))

theorem support_step_transport {m : Nat} {g h : CNF Nat}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i))) (ds : Demands) :
    DemandSupport.step (build h) (scopes m ds) = scopes m (DemandSupport.step (build g) ds) := by
  unfold DemandSupport.step scopes
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro xs _
  simp only [Function.comp_def,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [DemandSupport.supported,List.all_map,List.any_map,Function.comp_def,
    compatible_transport gSmall hSmall view]

private theorem neighbors_transport {m : Nat} {g h : CNF Nat}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i))) (ys : Scope) (i : Nat) :
    DemandFunction.neighbors (build h) (ys.map (m+·)) (m+i) =
      (DemandFunction.neighbors (build g) ys i).map (m+·) := by
  simp only [DemandFunction.neighbors,List.filter_map,Function.comp_def,
    compatible_transport gSmall hSmall view]
  exact List.dedup_map_of_injective (fun _ _ => Nat.add_left_cancel) _

theorem plan_transport_some {m : Nat} {g h : CNF Nat}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i))) (xs ys : Scope) :
    (DemandFunction.plan (build h) (xs.map (m+·)) (ys.map (m+·))).isSome =
      (DemandFunction.plan (build g) xs ys).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [DemandFunction.plan_width_iff,DemandFunction.plan_width_iff,List.forall_mem_map]
  simp only [neighbors_transport gSmall hSmall view,List.length_map]

theorem select_none_transport {m : Nat} {g h : CNF Nat} {ds : Demands}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i)))
    (old : DemandFunction.select (DemandFunction.setup g ds) ([],ds) = none) :
    DemandFunction.select (DemandFunction.setup h (scopes m ds)) ([],scopes m ds) = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨ys,cs⟩ hit
  obtain ⟨hy,xs,hx,ne,plan⟩ := DemandFunction.select_spec hit
  obtain ⟨x,usedX,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,usedY,rfl⟩ := List.mem_map.mp hy
  change DemandFunction.plan (build (h ++ [])) (x.map (m+·)) (y.map (m+·)) = some cs at plan
  rw [List.append_nil] at plan
  have accepted : (DemandFunction.plan (build g) x y).isSome = true := by
    rw [← plan_transport_some gSmall hSmall view x y,plan]
    rfl
  obtain ⟨clauses,found⟩ := Option.isSome_iff_exists.mp accepted
  have found' : DemandFunction.plan (build (DemandFunction.context (DemandFunction.setup g ds) ([],ds))) x y =
      some clauses := by simpa only [DemandFunction.context,DemandFunction.setup,List.append_nil] using found
  have yes := DemandFunction.select_finds usedX usedY (fun same => ne (congrArg (List.map (m+·)) same)) found'
  simp [old] at yes

theorem terminal_none_iff (g : CNF Nat) (ds : Demands) :
    DemandSupport.terminal g ds = none ↔ ds.all DemandSupport.shortScope = false ∧
      ds.isEmpty = false ∧ ExclusiveChoice.check (build g) (ExclusiveChoice.labels ds) = false := by
  cases hs : ds.all DemandSupport.shortScope <;> cases he : ds.isEmpty <;>
    cases hc : ExclusiveChoice.check (build g) (ExclusiveChoice.labels ds) <;>
    simp [DemandSupport.terminal,ExclusiveRows.settle,ExclusiveChoice.compress,hs,he,hc]

private theorem labels_transport (m : Nat) (ds : Demands) :
    ExclusiveChoice.labels (scopes m ds) = (ExclusiveChoice.labels ds).map (m+·) := by
  unfold ExclusiveChoice.labels scopes
  rw [← List.map_flatten]
  exact List.dedup_map_of_injective (fun _ _ => Nat.add_left_cancel) _

theorem terminal_none_transport {m : Nat} {g h : CNF Nat} {ds : Demands}
    (gSmall : ∀ c ∈ g,c.length ≤ 2) (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i)))
    (old : DemandSupport.terminal g ds = none) :
    DemandSupport.terminal h (scopes m ds) = none := by
  rw [terminal_none_iff] at old ⊢
  rw [labels_transport,check_transport gSmall hSmall view]
  simpa [scopes,List.all_map,Function.comp_def,DemandSupport.shortScope] using old

theorem settle_of_fixed {g : CNF Nat} {ds : Demands}
    (support : DemandSupport.step (build g) ds = ds)
    (function : DemandFunction.step (DemandFunction.setup g ds) ([],ds) = ([],ds)) :
    DemandFunction.settle g ds = DemandSupport.terminal g ds := by
  rw [DemandFunction.settle,DemandSupport.close,Function.iterate_fixed support,
    DemandFunction.settleClosed,DemandFunction.close,Function.iterate_fixed function]
  change DemandSupport.settle (g ++ []) ds = _
  rw [List.append_nil,DemandSupport.settle,DemandSupport.close,Function.iterate_fixed support]

theorem fixed_transport {m : Nat} {g h : CNF Nat} {ds : Demands}
    (hSmall : ∀ c ∈ h,c.length ≤ 2)
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i)))
    (old : DemandFixedImage.Fixed (g,ds)) : DemandFixedImage.Fixed (h,scopes m ds) := by
  obtain ⟨gSmall,well,support,function,stalled⟩ := old
  have noSelect : DemandFunction.select (DemandFunction.setup g ds) ([],ds) = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    rintro ⟨y,cs⟩ hit
    obtain ⟨hy,x,hx,ne,plan⟩ := DemandFunction.select_spec hit
    rw [DemandFunction.fixed_refuses function hx hy ne] at plan
    contradiction
  have supportNew : DemandSupport.step (build h) (scopes m ds) = scopes m ds :=
    (support_step_transport gSmall hSmall view ds).trans (congrArg (scopes m) support)
  have functionNew : DemandFunction.step (DemandFunction.setup h (scopes m ds)) ([],scopes m ds) =
      ([],scopes m ds) := by
    simp only [DemandFunction.step,select_none_transport gSmall hSmall view noSelect,Option.elim_none]
  have terminalOld := (settle_of_fixed support function).symm.trans stalled
  refine ⟨hSmall,?_,supportNew,functionNew,?_⟩
  · intro ys used
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp used
    obtain ⟨width,exclusive⟩ := well xs hx
    refine ⟨by simpa only [List.length_map] using width,fun a model => ?_⟩
    exact (exclusive_transport m xs a).mpr (exclusive _ (by rwa [← view]))
  · exact (settle_of_fixed supportNew functionNew).trans
      (terminal_none_transport gSmall hSmall view terminalOld)

theorem satisfiable_transport {m : Nat} {g h : CNF Nat} {ds : Demands}
    (view : ∀ a : Nat → Bool,h.eval a = g.eval (fun i => a (m+i))) :
    DemandFixedImage.Satisfiable (h,scopes m ds) ↔ DemandFixedImage.Satisfiable (g,ds) := by
  constructor
  · rintro ⟨a,model,all⟩
    refine ⟨fun i => a (m+i),by rwa [← view],?_⟩
    intro xs hx
    obtain ⟨i,hi,on⟩ := all _ (List.mem_map_of_mem hx)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,hj,on⟩
  · rintro ⟨a,model,all⟩
    let extend (i : Nat) := a (i-m)
    refine ⟨extend,?_,?_⟩
    · change h.eval extend = true
      rw [view,show (fun i => extend (m+i)) = a from restore m a]
      exact model
    · intro ys hy
      obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨j,hj,on⟩ := all xs hx
      exact ⟨m+j,List.mem_map_of_mem hj,by simpa [extend] using on⟩

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandRelabel
