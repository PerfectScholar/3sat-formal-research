import ResidualFanoOverlapPhaseCofactorNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2100000

abbrev State := CNF Nat
abbrev Workspace := Plan × CNF Nat

def candidates (q : Literal Nat × Clause Nat) : CNF Nat :=
  [q.1.negate] :: q.2.map (fun m => [q.1.negate,m])

def inventory (keys : Clause Nat) : CNF Nat := keys.flatMap fun l => candidates (l,keys)

def setup (p : Plan) : Workspace := (p,inventory p.1.2)

def extend (q : Plan × State) : Plan := ((q.1.1.1 ++ q.2,q.1.1.2),q.1.2)

def emission (q : Literal Nat × Result) : CNF Nat :=
  let links := q.2.1.map (fun m => [q.1.negate,m])
  if q.2.2 then links else [q.1.negate] :: links

def discover (p : Plan) : CNF Nat := p.1.2.flatMap fun l => emission (l,explore (p,l))

def merge (q : CNF Nat × (CNF Nat × CNF Nat)) : State :=
  q.1.filter fun r => q.2.1.contains r || q.2.2.contains r

def tick (w : Workspace) (s : State) : State :=
  merge (w.2,s,discover (extend (w.1,s)))

def run (w : Workspace) : State := (tick w)^[w.2.length] []

def saturate (p : Plan) : State := run (setup p)

theorem inventory_length (keys : Clause Nat) :
    (inventory keys).length = keys.length * (keys.length + 1) := by
  have total (ls : Clause Nat) : (ls.flatMap fun l => candidates (l,keys)).length =
      ls.length * (keys.length + 1) := by
    induction ls with
    | nil => simp
    | cons l tail ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [candidates,List.length_cons,List.length_map,Nat.add_mul,Nat.one_mul]
      omega
  exact total _

theorem candidate_width {keys : Clause Nat} {r : Clause Nat} (seen : r ∈ inventory keys) :
    r.length ≤ 2 := by
  obtain ⟨l,_,part⟩ := List.mem_flatMap.mp seen
  rcases List.mem_cons.mp part with unit | link
  · subst r
    exact Nat.le_succ 1
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp link
    exact Nat.le_refl 2

theorem emission_mem {l : Literal Nat} {res : Result} {r : Clause Nat} :
    r ∈ emission (l,res) ↔
      (res.2 = false ∧ r = [l.negate]) ∨ ∃ m ∈ res.1,r = [l.negate,m] := by
  cases h : res.2 <;> simp [emission,h,List.mem_map,eq_comm]

theorem emitted_in_inventory {p : Plan} {r : Clause Nat} (seen : r ∈ discover p) :
    r ∈ inventory p.1.2 := by
  obtain ⟨l,used,made⟩ := List.mem_flatMap.mp seen
  apply List.mem_flatMap.mpr
  refine ⟨l,used,?_⟩
  rcases emission_mem.mp made with ⟨_,rfl⟩ | ⟨m,known,rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((close_bounded (plant (p,l))).subset known))

theorem tick_mem {w : Workspace} {s : State} {r : Clause Nat} :
    r ∈ tick w s ↔ r ∈ w.2 ∧ (r ∈ s ∨ r ∈ discover (extend (w.1,s))) := by
  simp only [tick,merge,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]

theorem tick_bounded (w : Workspace) (s : State) : (tick w s).Sublist w.2 :=
  List.filter_sublist

theorem tick_grows {w : Workspace} {s : State} (sub : s.Sublist w.2) : s.Sublist (tick w s) := by
  let check (r : Clause Nat) := s.contains r || (discover (extend (w.1,s))).contains r
  have stays : s.filter check = s := List.filter_eq_self.mpr (fun r hr => by simp [check,hr])
  have grows := sub.filter check
  rw [stays] at grows
  exact grows

theorem iterate_bounded (w : Workspace) (n : Nat) : ((tick w)^[n] []).Sublist w.2 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n => rw [Function.iterate_succ_apply']; exact tick_bounded ..

theorem iterate_fixed (w : Workspace) (n : Nat) (s : State) (sub : s.Sublist w.2)
    (enough : w.2.length ≤ s.length + n) : tick w ((tick w)^[n] s) = (tick w)^[n] s := by
  induction n generalizing s with
  | zero =>
    apply ((tick_grows sub).eq_of_length_le ?_).symm
    exact (tick_bounded w s).length_le.trans (by simpa using enough)
  | succ n ih =>
    by_cases fixed : tick w s = s
    · simpa only [Function.iterate_fixed fixed] using fixed
    · have strict : s.length < (tick w s).length :=
        Nat.lt_of_not_ge (fun le => fixed ((tick_grows sub).eq_of_length_le le).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ (tick_bounded ..) (by omega)

theorem run_fixed (w : Workspace) : tick w (run w) = run w :=
  iterate_fixed w _ [] (List.nil_sublist _) (by simp)

attribute [local irreducible] close discover tick in
theorem discover_stable (p : Plan) :
    discover (extend (p,saturate p)) ⊆ saturate p := by
  intro r seen
  have offered : r ∈ (setup p).2 := emitted_in_inventory (p := extend (p,saturate p)) seen
  have learns : r ∈ tick (setup p) (saturate p) :=
    (tick_mem (w := setup p) (s := saturate p)).mpr ⟨offered,Or.inr seen⟩
  have fixed : tick (setup p) (saturate p) = saturate p := run_fixed (setup p)
  rwa [fixed] at learns

theorem extend_binary {p : Plan} {s : State} (binary : Binary p)
    (short : ∀ r ∈ s,r.length ≤ 2) : Binary (extend (p,s)) :=
  ⟨fun r h => (List.mem_append.mp h).elim (binary.1 r) (short r),binary.2⟩

theorem basis_cross {p q : Plan} (frameIncluded : p.1.1 ⊆ q.1.1) (sameGates : p.2 = q.2)
    {before after : Clause Nat} (marks : before ⊆ after) : basis p before ⊆ basis q after := by
  intro r seen
  rcases List.mem_append.mp seen with core | ready
  · apply List.mem_append_left
    rcases List.mem_append.mp core with row | unit
    · exact List.mem_append_left _ (frameIncluded row)
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp unit
      exact List.mem_append_right _ (List.mem_map_of_mem (marks hl))
  · obtain ⟨l,hl,gate⟩ := active_mem.mp ready
    exact List.mem_append_right _ (active_mem.mpr ⟨l,marks hl,sameGates ▸ gate⟩)

theorem model_of_subset {f g : CNF Nat} {a : Nat → Bool} (sub : f ⊆ g)
    (model : g.eval a = true) : f.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r h => (CNF.eval_eq_true_iff ..).mp model r (sub h))

attribute [local irreducible] basis step in
private theorem marked_cross {p q : Plan} (bp : Binary p) (bq : Binary q)
    (frameIncluded : p.1.1 ⊆ q.1.1) (sameKeys : p.1.2 = q.1.2) (sameGates : p.2 = q.2) :
    close p ⊆ close q := by
  have sweep {ss ts : Clause Nat} (sub : ss ⊆ ts) : step p ss ⊆ step q ts := by
    intro l used
    obtain ⟨key,reason⟩ := List.mem_filter.mp (show _ ∈ p.1.2.filter _ from by simpa only [step] using used)
    rw [step]
    refine List.mem_filter.mpr ⟨sameKeys ▸ key,Bool.or_eq_true_iff.mpr ?_⟩
    rcases Bool.or_eq_true_iff.mp reason with earlier | inferred
    · exact Or.inl (List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp earlier)))
    · apply Or.inr
      apply (unitForced_exact (basis_binary bq ts) l).mpr
      intro a model
      exact (unitForced_exact (basis_binary bp ss) l).mp inferred a
        (model_of_subset (basis_cross (p := p) (q := q) frameIncluded sameGates sub) model)
  have rounds (n : Nat) : (step p)^[n] [] ⊆ (step q)^[n] [] := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact sweep ih
  unfold close
  rw [sameKeys]
  exact rounds _

theorem discovered_cross {p q : Plan} (bp : Binary p) (bq : Binary q)
    (frameIncluded : p.1.1 ⊆ q.1.1) (sameKeys : p.1.2 = q.1.2) (sameGates : p.2 = q.2) :
    discover p ⊆ discover q := by
  intro r used
  obtain ⟨l,hl,built⟩ := List.mem_flatMap.mp used
  refine List.mem_flatMap.mpr ⟨l,sameKeys ▸ hl,emission_mem.mpr ?_⟩
  have more : (plant (p,l)).1.1 ⊆ (plant (q,l)).1.1 := by
    intro row seen
    rcases List.mem_append.mp seen with old | pin
    · exact List.mem_append_left _ (frameIncluded old)
    · exact List.mem_append_right _ pin
  have additional := marked_cross (plant_binary bp l) (plant_binary bq l) more sameKeys sameGates
  rcases emission_mem.mp built with ⟨rejected,rfl⟩ | ⟨m,known,rfl⟩
  · refine Or.inl ⟨Bool.eq_false_iff.mpr ?_,rfl⟩
    intro accepts
    obtain ⟨a,model⟩ := (explore_feasible bq l).mp accepts
    have old : (tested (p,l)).eval a = true :=
      model_of_subset (basis_cross more sameGates additional) model
    have yes := (explore_feasible bp l).mpr ⟨a,old⟩
    rw [rejected] at yes
    contradiction
  · exact Or.inr ⟨m,additional known,rfl⟩

theorem tick_mono {p : Plan} (binary : Binary p) {s t : State}
    (inside : t ⊆ inventory p.1.2) (included : s ⊆ t) :
    tick (setup p) s ⊆ tick (setup p) t := by
  have narrowT : ∀ r ∈ t,r.length ≤ 2 := fun _ h => candidate_width (inside h)
  have narrowS : ∀ r ∈ s,r.length ≤ 2 := fun _ h => narrowT _ (included h)
  have inc : (extend (p,s)).1.1 ⊆ (extend (p,t)).1.1 := by
    intro r seen
    exact (List.mem_append.mp seen).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (included h))
  intro r used
  obtain ⟨offered,why⟩ := tick_mem.mp used
  refine tick_mem.mpr ⟨offered,why.imp (fun prior => included prior) ?_⟩
  exact fun new => discovered_cross (extend_binary binary narrowS) (extend_binary binary narrowT) inc rfl rfl new

theorem saturate_least {p : Plan} (binary : Binary p) {s : State}
    (fixed : tick (setup p) s = s) : saturate p ⊆ s := by
  have inside : s ⊆ inventory p.1.2 := by
    rw [← fixed]
    exact (tick_bounded (setup p) s).subset
  have h (n : Nat) : (tick (setup p))^[n] [] ⊆ s := by
    induction n with
    | zero => exact List.nil_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply',← fixed]
      exact tick_mono binary inside ih
  exact h _

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation
