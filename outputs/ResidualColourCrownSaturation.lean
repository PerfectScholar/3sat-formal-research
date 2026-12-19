import ResidualColourCrownAdmissionRename
import ResidualColourCrownAdmissionEntry

namespace CanonicalResidual.ColourApexFold.CrownAdmission

set_option maxHeartbeats 550000

abbrev SweepState := Graph × Bool

def tick (s : SweepState) : SweepState :=
  if s.2 then s else
  match tryShrink s.1 with
  | some next => (next,false)
  | none => (s.1,true)

def rounds (g : Graph) : Nat := Nat.log 4 g.1.length + 2

def traceEnd (g : Graph) : SweepState := tick^[rounds g] (CutFactor.prepare g,false)

def saturate (g : Graph) : Graph := (traceEnd g).1

private theorem iterates_stationary {α : Type} {step : α → α} {a : α}
    (fixed : step a = a) (n : Nat) : step^[n] a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem tick_colourable (s : SweepState) : Colourable (tick s).1 3 ↔ Colourable s.1 3 := by
  cases stopped : s.2
  · cases found : tryShrink s.1 with
    | none => simp [tick,stopped,found]
    | some next => simpa [tick,stopped,found] using try_shrink_exact found
  · simp [tick,stopped]

theorem tick_tracks_failure {s : SweepState} (invariant : s.2 = true → tryShrink s.1 = none) :
    (tick s).2 = true → tryShrink (tick s).1 = none := by
  cases flag : s.2
  · cases found : tryShrink s.1 <;> simp [tick,flag,found]
  · simpa [tick,flag] using invariant

theorem quartet_mass {p : Plan} (ready : Ready p) (unique : p.core.Nodup) :
    4 * p.output.1.length ≤ p.core.length := by
  let names := p.output.1
  let witnesses := names.flatMap p.quartet
  have uniqueQuad (r : Nat) : (p.quartet r).Nodup := (unique.filter _).sublist (List.take_sublist ..)
  have uniqueNames : names.Nodup := List.nodup_dedup _
  have allUnique : witnesses.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun r _ => uniqueQuad r,uniqueNames.imp ?_⟩
    intro r s different
    apply List.disjoint_left.mpr
    intro x hr hs
    exact different ((Plan.quartet_correct hr).2.symm.trans (Plan.quartet_correct hs).2)
  have allUsed : witnesses ⊆ p.core := by
    intro x hx
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hx
    exact (Plan.quartet_correct hr).1
  have count (rs : List Nat) (sub : rs ⊆ names) : (rs.flatMap p.quartet).length = 4*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have rest : rs ⊆ names := fun _ h => sub (List.mem_cons_of_mem _ h)
      rw [List.flatMap_cons,List.length_append,ready.four r (sub List.mem_cons_self),ih rest,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  exact (count names (fun _ h => h)).ge.trans (allUnique.length_le_of_subset allUsed)

theorem try_shrink_fourfold {g out : Graph} (found : tryShrink g = some out) :
    4 * out.1.length ≤ g.1.length := by
  dsimp only [tryShrink] at found
  split at found
  · rename_i checks
    obtain rfl := (Option.some.inj found).symm
    let q := CutFactor.prepare g
    have ready := (check_exact (Plan.make q)).mp (Bool.and_eq_true_iff.mp checks).1
    have names := (Plan.make_nodup q).length_le_of_subset (Plan.make_core_live q)
    have input : q.1.length ≤ g.1.length := (List.dedup_sublist _).length_le
    exact (quartet_mass ready (Plan.make_nodup q)).trans (names.trans input)
  · contradiction

theorem active_prefix_fourfold (s : SweepState) (n : Nat) (still : (tick^[n] s).2 = false) :
    4^n * (tick^[n] s).1.1.length ≤ s.1.1.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    let prev := tick^[n] s
    rw [Function.iterate_succ_apply'] at still ⊢
    change (tick prev).2 = false at still
    change 4^(n+1) * (tick prev).1.1.length ≤ s.1.1.length
    cases flag : prev.2
    · cases found : tryShrink prev.1 with
      | none => simp [tick,flag,found] at still
      | some q =>
        have measure := try_shrink_fourfold found
        have prior := ih flag
        calc
          4^(n+1) * (tick prev).1.1.length = 4^n * (4*q.1.length) := by
            simp [tick,flag,found,Nat.pow_succ,Nat.mul_assoc]
          _ ≤ 4^n * prev.1.1.length := Nat.mul_le_mul_left _ measure
          _ ≤ s.1.1.length := prior
    · simp [tick,flag] at still

theorem tick_finished_of_room (s : SweepState) (n : Nat) (room : s.1.1.length < 4^n) :
    (tick^[n+1] s).2 = true := by
  induction n generalizing s with
  | zero =>
    have empty : s.1.1.length = 0 := by simp only [pow_zero] at room; omega
    have failed : tryShrink s.1 = none := by
      cases found : tryShrink s.1 with
      | none => rfl
      | some q =>
        have strict := try_shrink_progress found
        omega
    cases flag : s.2 <;> simp [tick,failed,flag]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases flag : s.2
    · cases found : tryShrink s.1 with
      | none =>
        have first : tick s = (s.1,true) := by simp [tick,flag,found]
        have stable : tick (s.1,true) = (s.1,true) := by simp [tick]
        rw [first,iterates_stationary stable]
      | some next =>
        have first : tick s = (next,false) := by simp [tick,flag,found]
        have less := try_shrink_fourfold found
        have bound : next.1.length < 4^n := by
          by_contra outside
          have compare := Nat.mul_le_mul_left 4 (Nat.le_of_not_gt outside)
          rw [Nat.pow_succ'] at room
          omega
        rw [first]
        exact ih (next,false) bound
    · have stable : tick s = s := by simp [tick,flag]
      rw [stable,iterates_stationary stable,flag]

theorem trace_finished (g : Graph) : (traceEnd g).2 = true := by
  have count : (CutFactor.prepare g).1.length ≤ g.1.length := (List.dedup_sublist _).length_le
  exact tick_finished_of_room (CutFactor.prepare g,false) (Nat.log 4 g.1.length+1)
    (count.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))

theorem saturate_no_step (g : Graph) : tryShrink (saturate g) = none := by
  have maintains (n : Nat) : (tick^[n] (CutFactor.prepare g,false)).2 = true →
      tryShrink (tick^[n] (CutFactor.prepare g,false)).1 = none := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact tick_tracks_failure ih
  exact maintains (rounds g) (trace_finished g)

theorem saturate_exact (g : Graph) : Colourable (saturate g) 3 ↔ Colourable g 3 := by
  have history (n : Nat) : Colourable (tick^[n] (CutFactor.prepare g,false)).1 3 ↔ Colourable g 3 := by
    induction n with
    | zero => exact CutFactor.prepare_exact g
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_colourable _).trans ih
  exact history (rounds g)

structure Inventory (source current : Graph) : Prop where
  names : current.1 ⊆ source.1
  unique : current.1.Nodup
  scope : PairQuotient.ScopedEdges current
  edge_count : current.2.length ≤ source.2.length

private theorem induce_scoped (g : Graph) (ns : List Nat) : PairQuotient.ScopedEdges (induce g ns) := by
  intro e live
  have fit := Bool.and_eq_true_iff.mp (List.mem_filter.mp live).2
  exact ⟨List.contains_iff_mem.mp fit.1,List.contains_iff_mem.mp fit.2⟩

theorem prepare_inventory (g : Graph) : Inventory g (CutFactor.prepare g) := by
  exact ⟨(List.dedup_sublist _).subset,List.nodup_dedup _,induce_scoped _ _,List.length_filter_le _ _⟩

theorem successful_inventory {g out : Graph} (found : tryShrink g = some out) : Inventory g out := by
  have edgesScoped := try_shrink_scoped found
  dsimp only [tryShrink] at found
  split at found
  · obtain rfl := (Option.some.inj found).symm
    let q := CutFactor.prepare g
    let p := Plan.make q
    change Inventory g p.output
    refine ⟨fun x hx => ?_,List.nodup_dedup _,edgesScoped,?_⟩
    · exact (prepare_inventory g).names (Plan.make_core_live q (Plan.output_vertex.mp hx).1)
    · let induced := induce p.graph p.core
      have le := (List.dedup_sublist (induced.2.map (fun e => (p.tag e.1,p.tag e.2)))).length_le
      rw [List.length_map] at le
      exact le.trans ((List.length_filter_le _ _).trans (prepare_inventory g).edge_count)
  · contradiction

theorem inventory_trans {a b c : Graph} (first : Inventory a b) (next : Inventory b c) : Inventory a c :=
  ⟨fun _ hx => first.names (next.names hx),next.unique,next.scope,next.edge_count.trans first.edge_count⟩

theorem tick_inventory {source : Graph} {s : SweepState} (safe : Inventory source s.1) :
    Inventory source (tick s).1 := by
  cases flag : s.2
  · cases found : tryShrink s.1 with
    | none => simpa [tick,flag,found] using safe
    | some out => simpa [tick,flag,found] using inventory_trans safe (successful_inventory found)
  · simpa [tick,flag] using safe

theorem saturate_inventory (g : Graph) : Inventory g (saturate g) := by
  have history (n : Nat) : Inventory g (tick^[n] (CutFactor.prepare g,false)).1 := by
    induction n with
    | zero => exact prepare_inventory g
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact tick_inventory ih
  exact history (rounds g)

theorem saturate_idempotent (g : Graph) : saturate (saturate g) = saturate g := by
  have safe := saturate_inventory g
  have prep := prepare_identity safe.unique safe.scope
  have failed := saturate_no_step g
  have first : tick (saturate g,false) = (saturate g,true) := by simp [tick,failed]
  have stationary : tick (saturate g,true) = (saturate g,true) := by simp [tick]
  unfold saturate at *
  change (tick^[(Nat.log 4 (traceEnd g).1.1.length+1)+1] (CutFactor.prepare (traceEnd g).1,false)).1 = (traceEnd g).1
  rw [prep,Function.iterate_succ_apply,first,iterates_stationary stationary]

end CanonicalResidual.ColourApexFold.CrownAdmission
