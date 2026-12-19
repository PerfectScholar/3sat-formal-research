import ResidualIncidenceSaturatedRelative
import ResidualUnitBankAdaptiveSymbolicBlockNative

namespace CanonicalResidual.IncidenceSaturated.Relative.Rounds

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)

set_option maxHeartbeats 800000
set_option maxRecDepth 10500

private theorem cube_scope (tag : Nat) {f : CNF Nat} {l : Literal Nat}
    (seen : l ∈ cube tag f) : l.1 = tag ∨ l.1 ∈ f.vars := by
  by_cases empty : f.contains [] = true
  · simp only [cube,ite_eq_left empty,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> exact Or.inl rfl
  · rw [cube,ite_eq_right empty] at seen
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp seen
    rcases l with ⟨v,b⟩
    exact Or.inr (CNF.mem_vars.mpr ⟨r,hr,b,used⟩)

private theorem restrict_names {f : CNF Nat} {v : Nat} {b : Bool} :
    (f.restrict v b).vars ⊆ f.vars := by
  intro x hx
  exact List.mem_toFinset.mp (Finset.mem_erase.mp
    (CNF.vars_restrict_subset (List.mem_toFinset.mpr hx))).2

private theorem frame_scope (p : Input) (x y : Bool) {v : Nat}
    (used : v ∈ (frame p x y).vars) : v ∈ p.1.vars := by
  have live : v ∈ (touched p).vars :=
    restrict_names (restrict_names used)
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp live
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,lit⟩

private theorem visible_scope (p : Input) {v : Nat}
    (used : v ∈ FourCube.Relative.visible (context p)) : v = p.2.1 ∨ v ∈ p.1.vars := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with base | terms
  · have rIn := (List.mem_filter.mp (List.mem_filter.mp base).1).1
    exact Or.inr (CNF.mem_vars.mpr ⟨r,rIn,b,lit⟩)
  · change r ∈ FourCube.terms (bundle p) at terms
    have transfer (x y : Bool) (hl : (v,b) ∈ cube p.2.1 (frame p x y)) :
        v = p.2.1 ∨ v ∈ p.1.vars :=
      (cube_scope p.2.1 hl).imp_right (frame_scope p x y)
    simp only [FourCube.terms,bundle,List.mem_cons,List.not_mem_nil,or_false] at terms
    rcases terms with rfl | rfl | rfl | rfl
    · exact transfer false false lit
    · exact transfer false true lit
    · exact transfer true false lit
    · exact transfer true true lit

theorem compile_scope {p : Input} {g : CNF Nat} (accepted : compile p = some g) :
    g.vars ⊆ p.1.vars := by
  have hidden := compile_removes accepted
  obtain ⟨summary,_,recognized,rfl⟩ := unpack accepted
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with base | found
  · exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp base).1,b,lit⟩
  · have used : v ∈ summary.vars := restrict_names (restrict_names
        (CNF.mem_vars.mpr ⟨r,found,b,lit⟩))
    have origin := visible_scope p ((FourCube.Relative.synth_exact recognized).2.1 used)
    rcases origin with fake | old
    · exact (hidden v (by simp [pairNames,fake]) hv).elim
    · exact old

theorem compile_projects {p : Input} {g : CNF Nat} (accepted : compile p = some g)
    (a : Nat → Bool) : g.eval a = true ↔ Projects p.1 g.vars a := by
  constructor
  · intro yes
    obtain ⟨b,fixed,model⟩ := (compile_exact accepted a).mp yes
    exact ⟨b,model,fun v hv => fixed v (fun no => compile_removes accepted v no hv)⟩
  · rintro ⟨b,model,agree⟩
    have yes := (compile_exact accepted b).mpr ⟨b,fun _ _ => rfl,model⟩
    exact (CNF.eval_congr agree).symm.trans yes

private theorem zone_subset {f : CNF Nat} {ns : List Nat}
    (hz : ns ∈ IncidenceAutarky.zones f) : ns ⊆ f.vars := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hz)
  intro n hn
  exact CNF.mem_distinctVars.mp (List.mem_filter.mp hn).1

private theorem reduce_witness {f g : CNF Nat} (accepted : reduce f = some g) :
    ∃ x y : Nat, x ∈ f.vars ∧ y ∈ f.vars ∧ compile (f,x,y) = some g := by
  obtain ⟨before,ns,after,listed,accepted,_⟩ := List.findSome?_eq_some_iff.mp accepted
  have zoneIn : ns ∈ IncidenceAutarky.zones f := by
    rw [listed]
    exact List.mem_append_right _ List.mem_cons_self
  have vars := zone_subset zoneIn
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · simp [entry] at accepted
  · simp [entry] at accepted
  · have result : compile (f,x,y) = some g := by simpa [entry] using accepted
    exact ⟨x,y,vars (by simp),vars (by simp),result⟩
  · simp [entry] at accepted

theorem reduce_scope {f g : CNF Nat} (accepted : reduce f = some g) : g.vars ⊆ f.vars := by
  obtain ⟨x,y,_,_,found⟩ := reduce_witness accepted
  exact compile_scope found

theorem reduce_projects {f g : CNF Nat} (accepted : reduce f = some g)
    (a : Nat → Bool) : g.eval a = true ↔ Projects f g.vars a := by
  obtain ⟨x,y,_,_,found⟩ := reduce_witness accepted
  exact compile_projects found a

theorem reduce_progress {f g : CNF Nat} (accepted : reduce f = some g) :
    g.distinctVars.length + 2 ≤ f.distinctVars.length := by
  obtain ⟨x,y,hx,hy,found⟩ := reduce_witness accepted
  let p : Input := (f,x,y)
  have scope := compile_scope found
  have removed := compile_removes found
  obtain ⟨h,ok,_,_⟩ := unpack found
  have diff : x ≠ y := (ready_exact p).mp ok |>.1
  have xAbsent : x ∉ g.distinctVars := fun hit => removed x (by simp [pairNames]) (CNF.mem_distinctVars.mp hit)
  have yAbsent : y ∉ g.distinctVars := fun hit => removed y (by simp [pairNames]) (CNF.mem_distinctVars.mp hit)
  have nd : (x::y::g.distinctVars).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or,diff,xAbsent,yAbsent,not_false_eq_true,true_and]
    exact CNF.nodup_distinctVars g
  have sub : x::y::g.distinctVars ⊆ f.distinctVars := by
    intro v used
    apply CNF.mem_distinctVars.mpr
    simp only [List.mem_cons] at used
    rcases used with rfl | rfl | tail
    · exact hx
    · exact hy
    · exact scope (CNF.mem_distinctVars.mp tail)
  exact nd.length_le_of_subset sub

theorem reduce_none_of_no_two {f : CNF Nat}
    (outside : ∀ ns ∈ IncidenceAutarky.zones f, ns.length ≠ 2) : reduce f = none := by
  rw [reduce,List.findSome?_eq_none_iff]
  intro ns hz
  simp [entry,outside ns hz]

end CanonicalResidual.IncidenceSaturated.Relative.Rounds
