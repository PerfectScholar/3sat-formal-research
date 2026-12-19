import ResidualPhaseRelativeBorderPortChainProjectedBranch

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

open Cslib.Logic.PL Cslib.Logic.PL.CSP

private def allEqual (ns : List Nat) : Constraint Table Nat :=
  ⟨⟨3,[[false,false,false],[true,true,true]]⟩,ns⟩

def chainRaw : Tables := [allEqual [0,1,2],allEqual [2,3,4],allEqual [4,5,6]]

def chain : Tables := ParityLift.lift (Support.normalize chainRaw)

theorem essential_scopes_preserved : Support.normalize chainRaw=chainRaw := by decide

private def evenEqual (ns : List Nat) : Constraint Table Nat :=
  ⟨⟨4,[[false,false,false,false],[true,true,true,true]]⟩,ns⟩

private theorem chain_rows : chain=[evenEqual [0,2,4,1],evenEqual [4,6,8,3],evenEqual [8,10,12,5]] := by
  rw [chain,essential_scopes_preserved]
  rfl

theorem chain_selected : selected chain=[0,4,8] := by
  rw [chain_rows]
  decide

theorem chain_old_budget_fails : within (chain,selected chain)=false := by
  rw [chain_selected,chain_rows]
  decide

private theorem equal_lits {a : Nat → Bool} (u v : Nat)
    (one : [(u,false),(v,true)]∈shadow chain) (other : [(u,true),(v,false)]∈shadow chain)
    (model : (shadow chain).eval a=true) : a u=a v := by
  have h := (CNF.eval_eq_true_iff _ _).mp model _ one
  have j := (CNF.eval_eq_true_iff _ _).mp model _ other
  change ((a u == false) || ((a v == true) || false))=true at h
  change ((a u == true) || ((a v == false) || false))=true at j
  cases hu : a u <;> cases hv : a v <;> simp [hu,hv] at h j ⊢

private theorem agreed (a : Nat → Bool) (model : (shadow chain).eval a=true) :
    ∀ v∈selected chain, a v=a 0 := by
  have first : a 0=a 4 := equal_lits 0 4 (by rw [chain_rows]; decide)
    (by rw [chain_rows]; decide) model
  have second : a 4=a 8 := equal_lits 4 8 (by rw [chain_rows]; decide)
    (by rw [chain_rows]; decide) model
  rw [chain_selected]
  intro v used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · rfl
  · exact first.symm
  · exact (first.trans second).symm

private theorem constant_pass (b : Bool) : chain.eval Table.sem (fun _ => b)=true := by
  rw [chain_rows]
  cases b <;> decide

theorem chain_has_two_projected_branches : (projection (shadow chain) (selected chain)).length=2 := by
  have upper := projection_length_le_two_of_uniform (shadow_binary chain) (selected chain) 0 agreed
  let word (b : Bool) := (selected chain).map (fun v => (v,b))
  have both (b : Bool) : word b∈projection (shadow chain) (selected chain) :=
    (projection_exact (shadow_binary chain) _ _).mpr ⟨_,shadow_sound (constant_pass b),rfl⟩
  have unique : ([word false,word true] : Candidates).Nodup := by
    dsimp only [word]
    rw [chain_selected]
    decide
  have lower : 2≤(projection (shadow chain) (selected chain)).length := unique.length_le_of_subset (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact both false
    · exact both true)
  omega

theorem chain_single_part : Components.parts chain=[chain] := by
  let s := Component.zone chain.varCNF (Component.links chain.varCNF) 0
  let c₁ := evenEqual [0,2,4,1]
  let c₂ := evenEqual [4,6,8,3]
  let c₃ := evenEqual [8,10,12,5]
  have listed₁ : c₁∈chain := by rw [chain_rows]; simp [c₁]
  have listed₂ : c₂∈chain := by rw [chain_rows]; simp [c₂]
  have listed₃ : c₃∈chain := by rw [chain_rows]; simp [c₃]
  have vars : chain.varCNF.vars=chain.vars := CSP.vars_varCNF chain
  have live : 0∈chain.varCNF.distinctVars := by
    rw [CNF.mem_distinctVars,vars]
    exact List.mem_flatMap.mpr ⟨c₁,listed₁,by decide⟩
  have root : s∈Components.zones chain := Component.zone_in_zones live
  have c₁_in (w : Nat) (hw : w∈c₁.scope) : w∈s :=
    Components.zone_closed root listed₁ (show 0∈c₁.scope by decide) hw (Component.zone_seed live)
  have c₂_in (w : Nat) (hw : w∈c₂.scope) : w∈s :=
    Components.zone_closed root listed₂ (show 4∈c₂.scope by decide) hw (c₁_in 4 (by decide))
  have c₃_in (w : Nat) (hw : w∈c₃.scope) : w∈s :=
    Components.zone_closed root listed₃ (show 8∈c₃.scope by decide) hw (c₂_in 8 (by decide))
  have all {c : Constraint Table Nat} (hc : c∈chain) {w : Nat} (hw : w∈c.scope) : w∈s := by
    rw [chain_rows] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c₁_in w hw
    · exact c₂_in w hw
    · exact c₃_in w hw
  have populated (c : Constraint Table Nat) (hc : c∈chain) : c.scope≠[] := by
    rw [chain_rows] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have only (z : List Nat) (hz : z∈Components.zones chain) : z=s := by
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (Components.part_nonempty populated hz)
    obtain ⟨used,seen⟩ := (Components.part_mem _ _ _).mp hc
    exact Components.zone_no_overlap hz root seen (all used (Components.seed_mem _ (populated _ used)))
  have zones : Components.zones chain=[s] := by
    have sub : Components.zones chain ⊆ [s] := fun z hz => List.mem_singleton.mpr (only z hz)
    have distinct : (Components.zones chain).Nodup := List.nodup_dedup _
    have short : (Components.zones chain).length≤1 := distinct.length_le_of_subset sub
    cases eq : Components.zones chain with
    | nil => simp [eq] at root
    | cons z rest =>
      simp only [eq,List.length_cons] at short
      have empty : rest=[] := List.length_eq_zero_iff.mp (by omega)
      have same : z=s := only z (by simp [eq])
      simp [empty,same]
  have covering : Components.part chain s=chain :=
    List.filter_eq_self.mpr (fun c hc => List.contains_iff_mem.mpr
      (all hc (Components.seed_mem _ (populated _ hc))))
  simp [Components.parts,zones,covering]

theorem old_route_declines : Components.runParts chain=none := by
  simp [Components.runParts,Components.settle,chain_single_part,Components.runPart,chain_old_budget_fails]

theorem projected_route_answers : ∃ b, runParts chain=some b := by
  apply runParts_complete
  intro g used
  rw [chain_single_part] at used
  obtain rfl := List.mem_singleton.mp used
  rw [chain_has_two_projected_branches,chain_rows]
  decide

theorem projected_route_accepts : runParts chain=some true := by
  have slot (c : Constraint Table Nat) (hc : c∈chainRaw) :
      c.rel.wellFormed=true ∧ c.rel.arity=c.scope.length ∧ c.scope.length≤3 ∧ c.scope.Nodup := by
    simp only [chainRaw,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have cap : capCheck chain=true := by rw [chain_rows]; decide
  have shape : Shape chain := by
    have expanded : chain=ParityLift.lift chainRaw := by rw [chain,essential_scopes_preserved]
    rw [expanded] at cap ⊢
    exact lift_shape_of_tables _ (fun c hc => (slot c hc).1) (fun c hc => (slot c hc).2.1)
      (fun c hc => (slot c hc).2.2.1) (fun c hc => (slot c hc).2.2.2) cap
  obtain ⟨b,hb⟩ := projected_route_answers
  have yes := (runParts_sound shape hb).mpr ⟨_,constant_pass false⟩
  rwa [yes] at hb

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
