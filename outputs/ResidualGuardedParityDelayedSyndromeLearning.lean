import ResidualGuardedParityDelayedSyndromeClusters

/-! Retain small affine consequences proved by whole local groups, and reuse them as shared rows. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open Cslib.Logic.PL Cslib.Complexity

def learns (k : Nat) (G : Equations) (fs : Body) (e : Eqn) : Bool :=
  !Clusters.supported k G fs [AffineWidthTwo.negate e]

theorem learns_exact (k : Nat) (G : Equations) (fs : Body) (e : Eqn) :
    learns k G fs e = true ↔
      ∃ cs : Body, cs.length = k ∧ cs ⊆ fs ∧
        ∀ a, G.Holds a → Holds cs a → e.Holds a := by
  classical
  unfold learns
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ Clusters.supported k G fs [AffineWidthTwo.negate e] = true) ↔ _
  rw [Clusters.supported_exact]
  simp only [not_forall,not_exists,not_and,AffineSystem.Holds,List.forall_mem_singleton,
    AffineWidthTwo.negate_exact]
  constructor
  · rintro ⟨cs,len,subset,safe⟩
    exact ⟨cs,len,subset,fun a g model => Classical.byContradiction (fun bad => safe a g bad model)⟩
  · rintro ⟨cs,len,subset,safe⟩
    exact ⟨cs,len,subset,fun a g bad model => bad (safe a g model)⟩

theorem learns_sound {k : Nat} {G : Equations} {fs : Body} {e : Eqn} {a : Assignment}
    (yes : learns k G fs e = true) (guard : G.Holds a) (body : Holds fs a) : e.Holds a := by
  obtain ⟨cs,_,sub,entails⟩ := (learns_exact ..).mp yes
  exact entails a guard (fun f hf => body f (sub hf))

theorem learns_mono {k : Nat} {G H : Equations} {fs : Body} {e : Eqn}
    (stronger : ∀ a, H.Holds a → G.Holds a) (yes : learns k G fs e = true) : learns k H fs e = true := by
  obtain ⟨cs,len,sub,safe⟩ := (learns_exact ..).mp yes
  exact (learns_exact ..).mpr ⟨cs,len,sub,fun a ha hf => safe a (stronger a ha) hf⟩

def vocabulary (G : Equations) (fs : Body) : Equations :=
  G ++ fs.flatMap (fun f => f.2.flatten)

def pool (G : Equations) (fs : Body) : Equations :=
  AffineWidthTwo.candidates (vocabulary G fs)

theorem pair_in_pool {G : Equations} {fs : Body} {u v : Nat} (b : Bool)
    (hu : u ∈ XORSAT.labels G) (hv : v ∈ XORSAT.labels G) :
    (Cslib.Logic.PL.AffineEquation.mk [u,v] b : Eqn) ∈ pool G fs := by
  have inVocabulary (w : Nat) (hw : w ∈ XORSAT.labels G) : w ∈ XORSAT.labels (vocabulary G fs) := by
    obtain ⟨r,hr,inside⟩ := XORSAT.mem_labels.mp hw
    exact XORSAT.mem_labels.mpr ⟨r,List.mem_append_left _ hr,inside⟩
  apply List.mem_flatMap.mpr
  refine ⟨[u,v],List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u,inVocabulary u hu,List.mem_map_of_mem (inVocabulary v hv)⟩)),?_⟩
  cases b <;> simp [AffineWidthTwo.alternatives]

def advance (k : Nat) (G : Equations) (fs : Body) (candidates known : Equations) : Equations :=
  candidates.filter (fun e => known.contains e || learns k (G++known) fs e)

private def Filtered (candidates known : Equations) : Prop :=
  ∃ p : Eqn → Bool, known = candidates.filter p

theorem advance_sublist_pool (k : Nat) (G : Equations) (fs : Body) (candidates known : Equations) :
    (advance k G fs candidates known).Sublist candidates := List.filter_sublist

private theorem advance_filtered (k : Nat) (G : Equations) (fs : Body) (candidates known : Equations) :
    Filtered candidates (advance k G fs candidates known) := ⟨_,rfl⟩

private theorem filter_sublist_mono {α : Type} (rows : List α) (p q : α → Bool)
    (kept : ∀ e ∈ rows, p e = true → q e = true) : (rows.filter p).Sublist (rows.filter q) := by
  induction rows with
  | nil => exact List.Sublist.slnil
  | cons e rows ih =>
    have tails := ih (fun a ha => kept a (List.mem_cons_of_mem _ ha))
    cases hp : p e <;> cases hq : q e <;> simp only [List.filter_cons,hp,hq,ite_true,ite_false,reduceCtorEq]
    · exact tails
    · exact tails.cons e
    · exact False.elim (Bool.false_ne_true (hq.symm.trans (kept e List.mem_cons_self hp)))
    · exact tails.cons_cons e

private theorem advance_extends (k : Nat) (G : Equations) (fs : Body) (candidates known : Equations)
    (proper : Filtered candidates known) : known.Sublist (advance k G fs candidates known) := by
  obtain ⟨p,hp⟩ := proper
  unfold advance
  conv => lhs; rw [hp]
  apply filter_sublist_mono
  intro e he keep
  have old : e ∈ known := hp ▸ List.mem_filter.mpr ⟨he,keep⟩
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr old))

private theorem advance_sound (k : Nat) (G : Equations) (fs : Body) (candidates known : Equations)
    (a : Assignment) (hG : G.Holds a) (body : Holds fs a) (old : known.Holds a) :
    (advance k G fs candidates known).Holds a := by
  intro e he
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp he).2 with prior | new
  · exact old e (List.contains_iff_mem.mp prior)
  · exact learns_sound new (by simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro hG old) body

private theorem stays {f : Equations → Equations} {rows : Equations} (fixed : f rows = rows) (j : Nat) :
    f^[j] rows = rows := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,fixed]

private theorem iterate_fixed_of_capacity (k : Nat) (G : Equations) (fs : Body)
    (candidates : Equations) (i : Nat) (known : Equations)
    (proper : Filtered candidates known) (cap : candidates.length - known.length ≤ i) :
    let step := advance k G fs candidates
    step (step^[i] known) = step^[i] known := by
  let step := advance k G fs candidates
  change step (step^[i] known) = step^[i] known
  induction i generalizing known with
  | zero =>
    change advance k G fs candidates known = known
    have sub := advance_extends k G fs candidates known proper
    have le := sub.length_le
    have cap' := (advance_sublist_pool k G fs candidates known).length_le
    exact (sub.eq_of_length (by omega)).symm
  | succ i ih =>
    by_cases fixed : step known = known
    · rw [stays fixed,fixed]
    · have sub := advance_extends k G fs candidates known proper
      have strictly : known.length < (step known).length :=
        lt_of_le_of_ne sub.length_le (fun eq => fixed (sub.eq_of_length eq).symm)
      rw [Function.iterate_succ_apply]
      exact ih (step known) (advance_filtered ..) (by omega)

private def run (k : Nat) (G : Equations) (fs : Body) (rows : Equations) : Nat → Equations → Equations
  | 0, known => known
  | i+1, known =>
    let next := advance k G fs rows known
    if known.length < next.length then run k G fs rows i next else known

private theorem run_eq_iterate (k : Nat) (G : Equations) (fs : Body) (rows : Equations) (i : Nat)
    (known : Equations) (proper : Filtered rows known) :
    run k G fs rows i known = (advance k G fs rows)^[i] known := by
  induction i generalizing known with
  | zero => rfl
  | succ i ih =>
    rw [run]
    split
    · rw [Function.iterate_succ_apply]
      exact ih _ (advance_filtered ..)
    · rename_i unchanged
      have sub := advance_extends k G fs rows known proper
      have eq : advance k G fs rows known = known :=
        (sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt unchanged))).symm
      exact (stays eq _).symm

def close (k : Nat) (G : Equations) (fs : Body) : Equations :=
  let rows := pool G fs
  run k G fs rows rows.length []

theorem close_eq_iterate (k : Nat) (G : Equations) (fs : Body) :
    close k G fs = (advance k G fs (pool G fs))^[(pool G fs).length] [] :=
  run_eq_iterate k G fs _ _ [] ⟨fun _ => false,by simp⟩

theorem close_fixed (k : Nat) (G : Equations) (fs : Body) :
    advance k G fs (pool G fs) (close k G fs) = close k G fs := by
  rw [close_eq_iterate]
  exact iterate_fixed_of_capacity k G fs (pool G fs) _ []
    ⟨fun _ => false,by simp⟩ (by simp)

theorem close_sound (k : Nat) (G : Equations) (fs : Body) (a : Assignment)
    (guard : G.Holds a) (body : Holds fs a) : (close k G fs).Holds a := by
  rw [close_eq_iterate]
  generalize (pool G fs).length = i
  induction i with
  | zero => simp [AffineSystem.Holds]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact advance_sound k G fs _ _ a guard body ih

def guard (k : Nat) (G : Equations) (fs : Body) : Equations := G ++ close k G fs

theorem guard_exact (k : Nat) (G : Equations) (fs : Body) (a : Assignment) :
    (guard k G fs).Holds a ∧ Holds fs a ↔ G.Holds a ∧ Holds fs a := by
  simp only [guard,AffineSystem.Holds,List.forall_mem_append]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,close_sound k G fs a h.1 h.2⟩,h.2⟩⟩

theorem learned (k : Nat) (G : Equations) (fs : Body) {e : Eqn}
    (listed : e ∈ pool G fs) (yes : learns k (guard k G fs) fs e = true) : e ∈ close k G fs := by
  rw [← close_fixed k G fs]
  exact List.mem_filter.mpr ⟨listed,Bool.or_eq_true_iff.mpr (Or.inr yes)⟩

def probe (k : Nat) (G : Equations) (fs : Body) : Option Bool :=
  Target.probe (guard k G fs) fs

theorem probe_exact (k : Nat) (G : Equations) (fs : Body) {b : Bool}
    (found : probe k G fs = some b) : b = true ↔ ∃ a, G.Holds a ∧ Holds fs a :=
  (Target.probe_exact _ _ found).trans (exists_congr (guard_exact k G fs))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning.close_fixed
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Learning.guard_exact
