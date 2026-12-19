import ResidualColourPairRigidContextFusion
import ResidualGuardedParityDelayedSyndromeTarget

/-! Absorb each releasable pair into one shared affine guard. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)
open GuardedParityPath.Cut.Streams
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

abbrev ChoicesList := List Choices
abbrev State := Equations × ChoicesList

def pool (qs : ChoicesList) : Equations := qs.flatMap fun q => q.1 ++ q.2

def names (qs : ChoicesList) : List Nat := XORSAT.labels (pool qs)

def factors (qs : ChoicesList) : Delayed.Factored.Body :=
  qs.map fun q => (([] : List Nat),[q.1,q.2])

def seed (qs : ChoicesList) : Equations := Target.context [] (factors qs)

def initializes (qs : ChoicesList) : State := (AffineRows.normalize (names qs) (seed qs),qs)

def Models (qs : ChoicesList) (a : Nat → Bool) : Prop := ∀ q ∈ qs, HoldsEither q a

def Satisfies (s : State) (a : Nat → Bool) : Prop := s.1.Holds a ∧ Models s.2 a

def Covered (ns : List Nat) (qs : ChoicesList) : Prop :=
  ∀ q ∈ qs, Delayed.Affine.scope ns q.1 ∧ Delayed.Affine.scope ns q.2

def Scoped (ns : List Nat) (s : State) : Prop := AffineRows.Board ns s.1 ∧ Covered ns s.2

def load (s : State) : Nat := s.1.length + (pool s.2).length

def offer (B : Equations) (q : Choices) : Option (Choices × Equations) :=
  (fuseUnder B q).map (fun H => (q,H))

def select (s : State) : Option (Choices × Equations) := s.2.findSome? (offer s.1)

def discard (qs : ChoicesList) (q : Choices) : ChoicesList := qs.filter fun f => f != q

def step (ns : List Nat) (s : State) : State :=
  match select s with
  | none => s
  | some (q,H) => (s.1 ++ AffineRows.normalize ns H,discard s.2 q)

def close (qs : ChoicesList) : State := (step (names qs))^[qs.length] (initializes qs)

def decideState (s : State) : Option Bool :=
  if XORSAT.solve s.1 then (if s.2.isEmpty then some true else none) else some false

def solveBoard (qs : ChoicesList) : Option Bool := decideState (close qs)

theorem normalize_scoped_exact {ns : List Nat} {F : Equations} (unique : ns.Nodup)
    (fits : Delayed.Affine.scope ns F) (a : Nat → Bool) :
    (AffineRows.normalize ns F).Holds a ↔ F.Holds a := by
  unfold AffineRows.normalize
  rw [AffineRows.trim_eval]
  change (∀ e ∈ F.map (AffineRows.canonical ns),e.Holds a) ↔ ∀ e ∈ F,e.Holds a
  simp only [List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun used => AffineRows.canonical_eval e unique (fits e used) a

theorem initial_covered (qs : ChoicesList) : Covered (names qs) qs := by
  intro q used
  have there {r : AffineRows.Eqn} (h : r ∈ q.1 ++ q.2) {v : Nat} (vIn : v ∈ r.vars) : v ∈ names qs :=
    XORSAT.mem_labels.mpr ⟨r,List.mem_flatMap.mpr ⟨q,used,h⟩,vIn⟩
  exact ⟨fun _ h _ hv => there (List.mem_append_left _ h) hv,
    fun _ h _ hv => there (List.mem_append_right _ h) hv⟩

private theorem seed_in_pool {qs : ChoicesList} {e : AffineRows.Eqn} (used : e ∈ seed qs) : e ∈ pool qs := by
  unfold seed Target.context at used
  rw [List.nil_append] at used
  obtain ⟨f,there,h⟩ := List.mem_flatMap.mp used
  obtain ⟨q,listed,rfl⟩ := List.mem_map.mp there
  have inEither : e ∈ q.1 ++ q.2 := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using (List.mem_filter.mp h).1
  exact List.mem_flatMap.mpr ⟨q,listed,inEither⟩

theorem seed_length (qs : ChoicesList) : (seed qs).length ≤ (pool qs).length := by
  have total : ((factors qs).map (fun f => f.2.flatten.length)).sum = (pool qs).length := by
    simp only [factors,pool,List.map_map,Function.comp_def,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.length_flatMap]
  simpa only [seed,List.length_nil,Nat.zero_add,total] using Target.context_length [] (factors qs)

theorem initializes_exact (qs : ChoicesList) (a : Nat → Bool) :
    Satisfies (initializes qs) a ↔ Models qs a := by
  have inScope : Delayed.Affine.scope (names qs) (seed qs) :=
    fun e h v hv => XORSAT.mem_labels.mpr ⟨e,seed_in_pool h,hv⟩
  change (AffineRows.normalize (names qs) (seed qs)).Holds a ∧ Models qs a ↔ Models qs a
  rw [normalize_scoped_exact (ns := names qs) (XORSAT.nodup_labels (pool qs)) inScope]
  refine ⟨And.right,fun m => ⟨Target.context_holds (by simp [AffineSystem.Holds]) ?_,m⟩⟩
  intro f used
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp used
  rcases m q h with left | right
  · exact ⟨q.1,List.mem_cons_self,left⟩
  · exact ⟨q.2,by simp,right⟩

theorem initializes_scoped (qs : ChoicesList) : Scoped (names qs) (initializes qs) :=
  ⟨AffineRows.normalize_board (names qs) (seed qs),initial_covered qs⟩

theorem initializes_load (qs : ChoicesList) : load (initializes qs) ≤ 2 * (pool qs).length := by
  have a := (AffineRows.normalize_length (names qs) (seed qs)).trans (seed_length qs)
  change (AffineRows.normalize (names qs) (seed qs)).length + (pool qs).length ≤ _
  omega

theorem select_exact {s : State} {q : Choices} {H : Equations} (result : select s = some (q,H)) :
    q ∈ s.2 ∧ fuseUnder s.1 q = some H := by
  obtain ⟨f,used,hit⟩ := List.exists_of_findSome?_eq_some result
  unfold offer at hit
  cases chosen : fuseUnder s.1 f with
  | none => simp only [chosen,Option.map_none,reduceCtorEq] at hit
  | some K =>
    have eq : (f,K) = (q,H) := by simpa only [chosen,Option.map_some,Option.some.injEq] using hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨used,chosen⟩

theorem discard_subset (qs : ChoicesList) (q : Choices) : List.Sublist (discard qs q) qs :=
  List.filter_sublist

private theorem discard_mem {qs : ChoicesList} {q f : Choices} :
    f ∈ discard qs q ↔ f ∈ qs ∧ f ≠ q := by simp [discard]

private theorem weigh_discard {qs : ChoicesList} {q : Choices} (used : q ∈ qs) :
    (discard qs q).length < qs.length ∧ (pool (discard qs q)).length + (q.1.length + q.2.length) ≤ (pool qs).length := by
  obtain ⟨as,bs,rfl⟩ := List.mem_iff_append.mp used
  have head : (discard as q).length ≤ as.length := (discard_subset as q).length_le
  have tail : (discard bs q).length ≤ bs.length := (discard_subset bs q).length_le
  let expand (f : Choices) := f.1 ++ f.2
  have hp : (pool (discard as q)).length ≤ (pool as).length :=
    ((discard_subset as q).flatMap expand).length_le
  have tp : (pool (discard bs q)).length ≤ (pool bs).length :=
    ((discard_subset bs q).flatMap expand).length_le
  have split : discard (as ++ q :: bs) q = discard as q ++ discard bs q := by simp [discard]
  constructor
  · rw [split,List.length_append,List.length_append,List.length_cons]; omega
  · rw [split]
    change ((discard as q ++ discard bs q).flatMap expand).length + _ ≤ ((as ++ q :: bs).flatMap expand).length
    simp only [List.flatMap_append,List.flatMap_cons,List.length_append]
    change (pool (discard as q)).length + (pool (discard bs q)).length + _ ≤
      (pool as).length + ((q.1 ++ q.2).length + (pool bs).length)
    simp only [List.length_append]
    omega

theorem step_scoped {ns : List Nat} {s : State} (good : Scoped ns s) : Scoped ns (step ns s) := by
  unfold step
  split
  · exact good
  · rename_i q H chosen
    refine ⟨?_,fun f h => good.2 f (discard_mem.mp h).1⟩
    intro e used
    exact (List.mem_append.mp used).elim (good.1 e) (AffineRows.normalize_board _ _ e)

theorem step_subsets (ns : List Nat) (s : State) : List.Sublist (step ns s).2 s.2 := by
  unfold step
  split
  · exact List.Sublist.refl _
  · exact discard_subset ..

theorem step_load (ns : List Nat) (s : State) : load (step ns s) ≤ load s := by
  unfold step
  split
  · exact le_rfl
  · rename_i q H chosen
    obtain ⟨used,hit⟩ := select_exact chosen
    have upper := (AffineRows.normalize_length ns H).trans (fuse_under_count hit)
    have lower := (weigh_discard used).2
    simp only [load,List.length_append]
    omega

theorem step_exact {ns : List Nat} {s : State} (unique : ns.Nodup) (good : Scoped ns s) (a : Nat → Bool) :
    Satisfies (step ns s) a ↔ Satisfies s a := by
  unfold step
  split
  · rfl
  · rename_i q H chosen
    have ⟨used,hit⟩ := select_exact chosen
    have covers := good.2 q used
    have ref := normalize_scoped_exact unique (fuse_under_scope hit covers.1 covers.2) a
    change (s.1 ++ AffineRows.normalize ns H).Holds a ∧ Models (discard s.2 q) a ↔
      s.1.Holds a ∧ Models s.2 a
    rw [holds_append,ref]
    constructor
    · rintro ⟨⟨guard,merged⟩,tail⟩
      refine ⟨guard,fun f there => ?_⟩
      by_cases eq : f = q
      · subst f
        exact (fuse_under_exact hit guard).mp merged
      · exact tail f (discard_mem.mpr ⟨there,eq⟩)
    · rintro ⟨guard,all⟩
      exact ⟨⟨guard,(fuse_under_exact hit guard).mpr (all q used)⟩,
        fun f there => all f (discard_mem.mp there).1⟩

theorem step_decreases {ns : List Nat} {s : State} (different : step ns s ≠ s) :
    (step ns s).2.length < s.2.length := by
  cases found : select s with
  | none => exact (different (by simp only [step,found])).elim
  | some r =>
    obtain ⟨q,H⟩ := r
    simpa only [step,found] using (weigh_discard (select_exact found).1).1

private theorem stable_iters {s : State} {ns : List Nat} (stable : step ns s = s) (k : Nat) :
    (step ns)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,stable]

theorem within_capacity (ns : List Nat) (k : Nat) {s : State} (enough : s.2.length ≤ k) :
    step ns ((step ns)^[k] s) = (step ns)^[k] s := by
  induction k generalizing s with
  | zero =>
    have empty : s.2 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    change step ns s = s
    have none : select s = none := by simp [select,empty]
    simp only [step,none]
  | succ k ih =>
    by_cases stable : step ns s = s
    · rw [stable_iters stable,stable]
    · have dec := step_decreases stable
      rw [Function.iterate_succ_apply]
      exact ih (by omega)

theorem close_stable (qs : ChoicesList) : step (names qs) (close qs) = close qs :=
  within_capacity (names qs) qs.length (s := initializes qs) (by rfl)

theorem close_subset (qs : ChoicesList) : List.Sublist (close qs).2 qs := by
  have shrink (k : Nat) : List.Sublist (((step (names qs))^[k]) (initializes qs)).2 qs := by
    induction k with
    | zero => exact List.Sublist.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step_subsets ..).trans ih
  exact shrink qs.length

theorem close_resolved_of_absolute {qs : ChoicesList}
    (every : ∀ q ∈ qs,∃ H,fuse q.1 q.2 = some H) : (close qs).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q remains
  obtain ⟨H,hit⟩ := every q ((close_subset qs).subset remains)
  obtain ⟨out,now⟩ := fuse_under_of_absolute hit (close qs).1
  cases trial : select (close qs) with
  | none =>
    have missed := List.findSome?_eq_none_iff.mp trial q remains
    simp only [offer,now,Option.map_some,reduceCtorEq] at missed
  | some found =>
    obtain ⟨chosen,rows⟩ := found
    have strict := (weigh_discard (select_exact trial).1).1
    have still := congrArg (fun s : State => s.2.length) (close_stable qs)
    simp only [step,trial] at still
    omega

theorem close_exact (qs : ChoicesList) (a : Nat → Bool) : Satisfies (close qs) a ↔ Models qs a := by
  have proof (k : Nat) :
      Scoped (names qs) ((step (names qs))^[k] (initializes qs)) ∧
      (Satisfies ((step (names qs))^[k] (initializes qs)) a ↔ Models qs a) := by
    induction k with
    | zero => exact ⟨initializes_scoped qs,initializes_exact qs a⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨step_scoped ih.1,(step_exact (XORSAT.nodup_labels _) ih.1 a).trans ih.2⟩
  exact (proof qs.length).2

theorem decide_state_exact {s : State} {b : Bool} (hit : decideState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  unfold decideState at hit
  split at hit
  · rename_i live
    split at hit
    · rename_i empty
      obtain rfl := Option.some.inj hit
      obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff ..).mp live
      have eq := List.isEmpty_iff.mp empty
      exact ⟨fun _ => ⟨a,fit,by simp [Models,eq]⟩,fun _ => rfl⟩
    · contradiction
  · rename_i dead
    obtain rfl := Option.some.inj hit
    exact iff_of_false (by decide) (fun ⟨a,fit,_⟩ => dead ((XORSAT.solve_eq_true_iff ..).mpr ⟨a,fit⟩))

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (hit : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a := (decide_state_exact hit).trans (exists_congr (close_exact qs))

theorem solve_board_total_of_absolute {qs : ChoicesList}
    (every : ∀ q ∈ qs,∃ H,fuse q.1 q.2 = some H) : ∃ b,solveBoard qs = some b := by
  let s := close qs
  have done : s.2 = [] := close_resolved_of_absolute every
  change ∃ b,decideState s = some b
  cases live : XORSAT.solve s.1
  · exact ⟨false,by simp [decideState,live]⟩
  · exact ⟨true,by simp [decideState,live,done]⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual
