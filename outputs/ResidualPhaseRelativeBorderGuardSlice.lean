import ResidualPhaseRelativeBorderGuardFamily

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows)
open Obstruction (two_unused variable_untouched kept_row_list whole_piece_of_rows solve_pending_of_piece)
open HullSplit (row)

set_option maxHeartbeats 750000

def Compatible (n : Nat) (pins : Clause Nat) : Prop := ∀ l ∈ pins, l.1∈guards n → l.2=true

structure Layout (n : Nat) (f : CNF Nat) : Prop where
  scope : ∀ {v}, v∈f.distinctVars → v<labelCount n
  active : ∀ {v}, v<labelCount n → v∈f.distinctVars
  sat : f.Satisfiable
  protects : ∀ {i}, i<n → Protected (guards n) i f
  joins : ∀ {h u v}, h∈guards n → u<labelCount n → v<labelCount n →
    u ≠ h → v ≠ h → v ≠ u → link h u v ∈ f
  forces : ∀ {i : List Nat} {h : Nat}, h∈guards n → h∈i →
    ∀ {a : Nat → Bool}, (localRows f i).eval a=true → a h=true

theorem padded_layout (n : Nat) : Layout n (padded n) := by
  refine ⟨padded_scope,padded_active,padded_sat n,padded_protected,padded_link,?_⟩
  intro i v on used a model
  have placed (b : Bool) : gateRow n v b ∈ localRows (padded n) i := TwoTerminal.mem_local.mpr
    ⟨padded_gate on b,(v,true),List.mem_cons_self,used⟩
  exact gates_force (placed true) (placed false) model

private theorem apply_away {pins : Clause Nat} {a : Nat → Bool} {v : Nat}
    (outside : v ∉ pins.map Prod.fst) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons p rest ih =>
    rw [CNF.applyAssignList_cons,Function.update_of_ne (fun eq => outside (List.mem_cons.mpr (.inl eq)))]
    exact ih (fun h => outside (List.mem_cons_of_mem _ h))

theorem layout_slice_pending {n : Nat} {f : CNF Nat} (layout : Layout n f)
    (pins : Clause Nat) (few : pins.length ≤ 3) (enough : 5 ≤ n)
    (compatible : Compatible n pins) (inside : List Nat)
    (covers : ∀ v < labelCount n, v ∉ pins.map Prod.fst → v ∈ inside)
    (sat : ((localRows f inside).restrictList pins).Satisfiable) :
    HullSplit.solve ((localRows f inside).restrictList pins) = none := by
  obtain ⟨i,hi,j,hj,diff,awayI,awayJ⟩ := two_unused (n := n) pins (by omega)
  let g := localRows f inside
  let restricted := g.restrictList pins
  have still (k : Nat) (bound : k < n) (away : ∀ l ∈ pins, l.1/3 ≠ k) : Protected (guards n) k restricted := by
    have old := layout.protects bound
    have seed : 3*k ∈ inside := covers _ (by unfold labelCount; omega) (variable_untouched away (by omega))
    have member {bit : Bool} (seen : row k bit ∈ f) : row k bit ∈ g :=
      TwoTerminal.mem_local.mpr ⟨seen,(3*k,bit),List.mem_cons_self,seed⟩
    have safe : Protected (guards n) k g := ⟨member old.pos,member old.neg,old.disjoint,
      fun r hr => old.positive r (TwoTerminal.mem_local.mp hr).1,
      fun r hr => old.touch r (TwoTerminal.mem_local.mp hr).1⟩
    exact safe.restrictList pins away compatible
  have remains {v : Nat} (used : v ∈ restricted.distinctVars) : v < labelCount n ∧ v ∉ pins.map Prod.fst := by
    have vars := CNF.vars_restrictList_subset g pins (List.mem_toFinset.mpr (CNF.mem_distinctVars.mp used))
    obtain ⟨visible,off⟩ := Finset.mem_sdiff.mp vars
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp visible)
    exact ⟨layout.scope (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,b,hl⟩)),
      fun h => off (List.mem_toFinset.mpr h)⟩
  have first := still i hi awayI
  have second := still j hj awayJ
  let u := 3*i
  have seed : u ∈ restricted.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨_,first.pos,true,List.mem_cons_self⟩)
  have conn (v : Nat) (seen : v ∈ restricted.distinctVars) (apart : v ≠ u) :
      ∃ r ∈ restricted, (u,true) ∈ r ∧ (v,true) ∈ r := by
    obtain ⟨hu,uoff⟩ := remains seed
    obtain ⟨hv,voff⟩ := remains seen
    obtain ⟨h,hg,fresh⟩ := fresh_guard n (u::v::pins.map Prod.fst) (by
      simp only [List.length_cons,List.length_map]
      omega)
    have uh : u ≠ h := fun eq => fresh (by simp [eq])
    have vh : v ≠ h := fun eq => fresh (by simp [eq])
    have hoff : h ∉ pins.map Prod.fst := fun h => fresh (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have member : link h u v ∈ g := TwoTerminal.mem_local.mpr
      ⟨layout.joins hg hu hv uh vh apart,(u,true),by simp [link],covers u hu uoff⟩
    refine ⟨link h u v,kept_row_list member ?_,by simp [link],by simp [link]⟩
    intro l hl
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have forced (v : Nat) (used : v∈restricted.distinctVars) (a : Nat → Bool) (model : restricted.eval a=true)
      (on : v ∈ guards n) : a v = true := by
    have h : v ∈ inside := covers _ (remains used).1 (remains used).2
    have model' : g.eval (CNF.applyAssignList pins a) = true := (CNF.eval_restrictList g pins a).symm ▸ model
    have yes := layout.forces on h model'
    rwa [apply_away (remains used).2] at yes
  exact solve_pending_of_piece sat (whole_piece_of_rows sat seed conn) (classify_pending sat first second diff forced)

theorem slice_pending {n : Nat} (pins : Clause Nat) (few : pins.length ≤ 3) (enough : 5 ≤ n)
    (compatible : Compatible n pins) (inside : List Nat)
    (covers : ∀ v < labelCount n, v ∉ pins.map Prod.fst → v ∈ inside)
    (sat : ((localRows (padded n) inside).restrictList pins).Satisfiable) :
    HullSplit.solve ((localRows (padded n) inside).restrictList pins) = none :=
  layout_slice_pending (padded_layout n) pins few enough compatible inside covers sat

private theorem all_rows_local {n : Nat} {f : CNF Nat} (layout : Layout n f) : localRows f (List.range (labelCount n)) = f := by
  apply List.filter_eq_self.mpr
  intro r hr
  have nonempty : r ≠ [] := by
    intro h
    obtain ⟨a,model⟩ := layout.sat
    have impossible := (CNF.eval_eq_true_iff ..).mp model _ hr
    rw [h] at impossible
    contradiction
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
  apply (TwoTerminal.touches_iff ..).mpr
  exact ⟨l,hl,List.mem_range.mpr (layout.scope (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)))⟩

theorem layout_pending {n : Nat} {f : CNF Nat} (layout : Layout n f) (enough : 5 ≤ n) : HullSplit.solve f = none := by
  have exactAt := layout_slice_pending layout [] (by decide) enough (by simp [Compatible])
    (List.range (labelCount n)) (fun _ le _ => List.mem_range.mpr le)
  rw [all_rows_local layout,CNF.restrictList_nil] at exactAt
  exact exactAt layout.sat

theorem padded_pending {n : Nat} (enough : 5 ≤ n) : HullSplit.solve (padded n) = none := layout_pending (padded_layout n) enough

theorem layout_covers_by_links {n : Nat} {f : CNF Nat} (layout : Layout n f) {border inside : List Nat}
    (small : border.length ≤ 3) (nonempty : inside ≠ []) (used : inside ⊆ f.distinctVars)
    (closed : ∀ r ∈ localRows f inside, ∀ l ∈ r, l.1 ∈ inside ∨ l.1 ∈ border) :
    ∀ v < labelCount n, v ∉ border → v ∈ inside := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil inside nonempty
  intro v hv outside
  by_cases eq : v=u
  · simpa [eq] using hu
  obtain ⟨h,hg,off⟩ := fresh_guard n (u::v::border) (by
    simp only [List.length_cons]
    omega)
  have x : u ≠ h := fun eq => off (by simp [eq])
  have y : v ≠ h := fun eq => off (by simp [eq])
  have r : link h u v ∈ localRows f inside := TwoTerminal.mem_local.mpr
    ⟨layout.joins hg (layout.scope (used hu)) hv x y eq,(u,true),by simp [link],hu⟩
  exact (closed _ r (v,true) (by simp [link])).resolve_right outside

theorem covers_by_links {n : Nat} {border inside : List Nat} (small : border.length ≤ 3) (nonempty : inside ≠ [])
    (used : inside ⊆ (padded n).distinctVars)
    (closed : ∀ r ∈ localRows (padded n) inside, ∀ l ∈ r, l.1 ∈ inside ∨ l.1 ∈ border) :
    ∀ v < labelCount n, v ∉ border → v ∈ inside :=
  layout_covers_by_links (padded_layout n) small nonempty used closed

end CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction
