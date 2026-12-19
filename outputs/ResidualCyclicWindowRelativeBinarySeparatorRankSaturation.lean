import ResidualCyclicWindowRelativeBinarySeparatorRankNative

/-! Restart mixed separator discovery after each productive exact contraction. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.Saturation

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names mem_outside)
open BinaryTorsoPath.Articulation (active_iff region_excludes)
open BinaryTorsoPath.Articulation.Contraction (Entry removed boundaryRows)
open TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold rowSupport)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

abbrev Choice := Nat × List Entry
abbrev Snapshot := Bool × State

theorem mem_names {s : State} {v : Nat} :
    v ∈ candidates s ↔
      (∃ r ∈ s.2, ∃ b,(v,b) ∈ r) ∨ (∃ e ∈ s.1,v ∈ e.vars) := by
  rw [candidates,CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,hb⟩
    rcases List.mem_append.mp hr with ordinary | support
    · exact Or.inl ⟨r,ordinary,b,hb⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp support
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp hb
      have name : w = v := congrArg Prod.fst eq
      exact Or.inr ⟨e,he,name ▸ hw⟩
  · rintro (⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩)
    · exact ⟨r,List.mem_append_left _ hr,b,hb⟩
    · exact ⟨rowSupport e,List.mem_append_right _ (List.mem_map_of_mem he),true,
        List.mem_map_of_mem (f := fun w => (w,true)) hv⟩

private theorem message_name {v w : Nat} {ps : List Entry} {r : Clause Nat} {b : Bool}
    (hr : r ∈ message v ps) (within : (w,b) ∈ r) : w = v := by
  cases lo : ps.all (·.2.1) <;> cases hi : ps.all (·.2.2) <;>
    simp [message,boundaryRows,lo,hi] at hr <;> subst r <;> simp_all

theorem replace_names {q : Query} {ps : List Entry} (root : q.2 ∈ candidates q.1) :
    candidates (replace (q,ps)) ⊆ candidates q.1 := by
  intro v used
  rcases mem_names.mp used with ⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩
  · rcases List.mem_append.mp hr with head | rest
    · exact (message_name head hb).symm ▸ root
    · exact mem_names.mpr (.inl ⟨r,(mem_outside.mp rest).1,b,hb⟩)
  · exact mem_names.mpr (.inr ⟨e,(List.mem_filter.mp he).1,hv⟩)

theorem replace_absent {q : Query} {ps : List Entry} (ok : Valid q ps) {v : Nat}
    (erased : v ∈ removed ps) : v ∉ candidates (replace (q,ps)) := by
  obtain ⟨ns,hs,hv⟩ := List.mem_flatten.mp erased
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have off : v ≠ q.2 := fun eq => region_excludes (ok p hp).1 (eq ▸ hv)
  intro used
  rcases mem_names.mp used with ⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩
  · rcases List.mem_append.mp hr with head | rest
    · exact off (message_name head hb)
    · exact (mem_outside.mp rest).2 (v,b) hb erased
  · have hit : e.vars.any (removed ps).contains = true :=
      List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr erased⟩
    have keep := (List.mem_filter.mp he).2
    simp [hit] at keep

private theorem removed_live (q : Query) (ps : List Entry) (ok : Valid q ps)
    (nonempty : ps ≠ []) : ∃ v ∈ candidates q.1,v ∈ removed ps := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨v,active,eq⟩ := Blocks.block_cases (discover_mem.mp (ok e he).1)
  exact ⟨v,((active_iff (regionQuery q) v).mp active).1,
    List.mem_flatten.mpr ⟨e.1,List.mem_map_of_mem he,eq ▸ seed_hit active⟩⟩

theorem replace_decreases {q : Query} {ps : List Entry} (root : q.2 ∈ candidates q.1)
    (ok : Valid q ps) (nonempty : ps ≠ []) :
    (candidates (replace (q,ps))).length < (candidates q.1).length := by
  obtain ⟨v,live,gone⟩ := removed_live q ps ok nonempty
  have unique : (v :: candidates (replace (q,ps))).Nodup :=
    List.nodup_cons.mpr ⟨replace_absent ok gone,CNF.nodup_distinctVars _⟩
  apply unique.length_le_of_subset
  intro x hx
  rcases List.mem_cons.mp hx with rfl | retained
  · exact live
  · exact replace_names root retained

theorem model_agrees {s : State} {a b : Nat → Bool}
    (same : ∀ v ∈ candidates s,a v = b v) : Model s a ↔ Model s b := by
  have affine : ∀ e ∈ s.1,e.Holds a ↔ e.Holds b := by
    intro e he
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => same v (mem_names.mpr (.inr ⟨e,he,hv⟩)))]
  have ordinary : s.2.eval a = s.2.eval b :=
    CNF.eval_congr fun v hv => same v (mem_names.mpr (.inl (CNF.mem_vars.mp hv)))
  exact and_congr (forall₂_congr affine) (by rw [ordinary])

theorem replace_projection {q : Query} {ps : List Entry} (ok : Valid q ps) (a : Nat → Bool) :
    Model (replace (q,ps)) a ↔
      ∃ b,Model q.1 b ∧ ∀ v ∈ candidates (replace (q,ps)),b v = a v := by
  constructor
  · intro model
    obtain ⟨b,holds,extendsOn⟩ := (replace_exact ok a).mp model
    exact ⟨b,holds,fun v hv => extendsOn v (fun erased => replace_absent ok erased hv)⟩
  · rintro ⟨b,holds,agrees⟩
    have localModel := (replace_exact ok b).mpr ⟨b,holds,fun _ _ => rfl⟩
    exact (model_agrees agrees).mp localModel

def eligible (start cur : State) : Names :=
  (candidates start).filter (candidates cur).contains

theorem mem_eligible {start cur : State} {v : Nat} :
    v ∈ eligible start cur ↔ v ∈ candidates start ∧ v ∈ candidates cur := by
  simp [eligible]

def offer (cap : Nat) (q : Query) : Option Choice :=
  let ps := selected cap q
  if ps.isEmpty then none else some (q.2,ps)

def pick (cap : Nat) (start cur : State) : Option Choice :=
  (eligible start cur).findSome? fun v => offer cap (cur,v)

theorem pick_none_iff {cap : Nat} {start cur : State} :
    pick cap start cur = none ↔ ∀ v ∈ eligible start cur,selected cap (cur,v) = [] := by
  rw [pick,List.findSome?_eq_none_iff]
  simp [offer]

theorem pick_spec {cap : Nat} {start cur : State} {p : Choice} (out : pick cap start cur = some p) :
    p.1 ∈ eligible start cur ∧ p.2 = selected cap (cur,p.1) ∧ p.2 ≠ [] := by
  obtain ⟨v,used,found⟩ := List.exists_of_findSome?_eq_some out
  by_cases empty : (selected cap (cur,v)).isEmpty = true
  · simp [offer,empty] at found
  · have eq : (v,selected cap (cur,v)) = p := by simpa [offer,empty] using found
    subst p
    exact ⟨used,rfl,fun h => empty (List.isEmpty_iff.mpr h)⟩

def step (cap : Nat) (start cur : State) : State :=
  (pick cap start cur).elim cur fun p => replace ((cur,p.1),p.2)

def tick (cap : Nat) (start : State) (status : Snapshot) : Snapshot :=
  if status.1 then status
  else (pick cap start status.2).elim (true,status.2)
    (fun p => (false,replace ((status.2,p.1),p.2)))

def run (cap : Nat) (s : State) : State :=
  ((candidates s).foldl (fun status _ => tick cap s status) (false,s)).2

theorem step_names (cap : Nat) (start cur : State) :
    candidates (step cap start cur) ⊆ candidates cur := by
  cases h : pick cap start cur with
  | none => simp [step,h]
  | some p =>
    simp only [step,h,Option.elim_some]
    exact replace_names (mem_eligible.mp (pick_spec h).1).2

theorem step_decreases {cap : Nat} {start cur : State} {p : Choice} (out : pick cap start cur = some p) :
    (candidates (step cap start cur)).length < (candidates cur).length := by
  obtain ⟨used,eq,work⟩ := pick_spec out
  simp only [step,out,Option.elim_some]
  rw [eq]
  exact replace_decreases (mem_eligible.mp used).2 (selected_valid cap _) (eq ▸ work)

theorem step_exact (cap : Nat) (start cur : State) (a : Nat → Bool) :
    Model (step cap start cur) a ↔
      ∃ b,Model cur b ∧ ∀ v ∈ candidates (step cap start cur),b v = a v := by
  cases h : pick cap start cur with
  | none =>
    simp only [step,h,Option.elim_none]
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨b,yes,eq⟩ => (model_agrees eq).mp yes⟩
  | some p =>
    simp only [step,h,Option.elim_some]
    rw [(pick_spec h).2.1]
    exact replace_projection (selected_valid cap _) a

theorem step_width {cap : Nat} {start cur : State} (width : Small cur.2) :
    Small (step cap start cur).2 := by
  cases h : pick cap start cur with
  | none => simpa [step,h] using width
  | some p =>
    simp only [step,h,Option.elim_some]
    exact replace_width width p.2

private theorem tick_flag {cap : Nat} {start : State} (status : Snapshot)
    (valid : status.1 = true → pick cap start status.2 = none) :
    (tick cap start status).1 = true → pick cap start (tick cap start status).2 = none := by
  rcases status with ⟨done,cur⟩
  cases done
  · cases h : pick cap start cur <;> simp [tick,h]
  · simpa [tick] using valid

private theorem tick_step {cap : Nat} {start : State} (status : Snapshot)
    (valid : status.1 = true → pick cap start status.2 = none) :
    (tick cap start status).2 = step cap start status.2 := by
  rcases status with ⟨done,cur⟩
  cases done
  · cases h : pick cap start cur <;> simp [tick,step,h]
  · have h := valid rfl
    simp [tick,step,h]

private theorem fold_state {cap : Nat} {start : State} (xs : Names) (s : Snapshot)
    (valid : s.1 = true → pick cap start s.2 = none) :
    (xs.foldl (fun status _ => tick cap start status) s).2 =
      (step cap start)^[xs.length] s.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    rw [List.foldl_cons,List.length_cons,Function.iterate_succ_apply,ih _ (tick_flag s valid),tick_step s valid]

theorem run_projection (cap : Nat) (s : State) :
    run cap s = (step cap s)^[(candidates s).length] s := by
  exact fold_state (candidates s) (false,s) (by simp)

theorem run_fixed (cap : Nat) (s : State) : pick cap s (run cap s) = none := by
  have bounded (n : Nat) (cur : State) (fuel : (candidates cur).length ≤ n) :
      pick cap s ((step cap s)^[n] cur) = none := by
    induction n generalizing cur with
    | zero =>
      cases h : pick cap s cur with
      | none => exact h
      | some p => have strict := step_decreases h; omega
    | succ n ih =>
      cases h : pick cap s cur with
      | none =>
        have same : step cap s cur = cur := by simp [step,h]
        simpa only [Function.iterate_fixed same] using h
      | some p =>
        have smaller := step_decreases h
        rw [Function.iterate_succ_apply]
        exact ih (step cap s cur) (by omega)
  rw [run_projection]
  exact bounded _ s le_rfl

private theorem iterate_names (cap : Nat) (s : State) (n : Nat) :
    candidates ((step cap s)^[n] s) ⊆ candidates s := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => ih (step_names cap s _ h)

theorem run_irreducible (cap : Nat) (s : State) :
    ∀ v ∈ candidates (run cap s),selected cap (run cap s,v) = [] := by
  intro v use
  have original : v ∈ candidates s := by
    rw [run_projection] at use
    exact iterate_names cap s _ use
  exact pick_none_iff.mp (run_fixed cap s) v (mem_eligible.mpr ⟨original,use⟩)

theorem run_exact (cap : Nat) (s : State) (a : Nat → Bool) :
    Model (run cap s) a ↔ ∃ b,Model s b ∧ ∀ v ∈ candidates (run cap s),b v = a v := by
  rw [run_projection]
  generalize (candidates s).length = n
  induction n generalizing a with
  | zero => exact ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,fun ⟨b,h,eq⟩ => (model_agrees eq).mp h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro holds
      obtain ⟨b,model,same⟩ := (step_exact cap s _ a).mp holds
      obtain ⟨c,source,agrees⟩ := (ih b).mp model
      exact ⟨c,source,fun v hv => (agrees v (step_names cap s _ hv)).trans (same v hv)⟩
    · rintro ⟨b,source,agrees⟩
      have model := (ih b).mpr ⟨b,source,fun _ _ => rfl⟩
      exact (step_exact cap s _ a).mpr ⟨b,model,agrees⟩

theorem run_sat (cap : Nat) (s : State) : Satisfiable (run cap s) ↔ Satisfiable s := by
  exact ⟨fun ⟨a,holds⟩ => let ⟨b,model,_⟩ := (run_exact cap s a).mp holds; ⟨b,model⟩,
    fun ⟨a,model⟩ => ⟨a,(run_exact cap s a).mpr ⟨a,model,fun _ _ => rfl⟩⟩⟩

theorem run_width {cap : Nat} {s : State} (width : Small s.2) : Small (run cap s).2 := by
  rw [run_projection]
  generalize (candidates s).length = n
  induction n with
  | zero => exact width
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih

#print axioms replace_decreases
#print axioms run_exact
#print axioms run_irreducible

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.Saturation
