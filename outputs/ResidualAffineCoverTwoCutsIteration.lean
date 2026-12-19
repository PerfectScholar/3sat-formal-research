import ResidualAffineCoverTwoCutsLearning

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverTwoCuts (Answer Correct ask cell repeats_exact)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 14000
set_option maxHeartbeats 1850000

abbrev Frame := (Query × Equations) × Denials
abbrev Stage := Frame × Denials

def pool (ks : Equations) : Denials :=
  (ks.flatMap fun e => ks.map fun f => [f,e]).dedup

def seed (q : Query) : Stage :=
  let ks := keys q
  (((q,ks),pool ks),[])

def premise (s : Stage) : Query := (s.1.1.1.1,s.1.1.1.2 ++ s.2)

def sweep (q : Query) (ks : Equations) : Denials :=
  ks.flatMap (withFirst (q,ks))

def keep (s : Stage) (discovered : Denials) (d : Equations) : Bool :=
  s.2.contains d || discovered.contains d

def tick (s : Stage) : Stage :=
  let discovered := sweep (premise s) s.1.1.2
  (s.1,s.1.2.filter (keep s discovered))

def finish (q : Query) : Stage := (tick^[(seed q).1.2.length]) (seed q)

def runFrom (q : Query) : Answer :=
  match AffineCoverTwoCuts.fallback q with
  | some b => some b
  | none => AffineCoverGrouped.Saturation.run (premise (finish q))

def run (q : Query) : Answer := runFrom (AffineCoverGrouped.Saturation.close q)

theorem pool_exact {ks : Equations} {d : Equations} :
    d ∈ pool ks ↔ ∃ e ∈ ks, ∃ f ∈ ks, d = [f,e] := by
  simp [pool,List.mem_flatMap,List.mem_map,eq_comm]

theorem pool_bound (ks : Equations) : (pool ks).length ≤ ks.length * ks.length := by
  have count (left : Equations) :
      (left.flatMap fun e => ks.map fun f => [f,e]).length = left.length * ks.length := by
    induction left with
    | nil => simp
    | cons e tail ih => simp [Nat.add_mul,ih,Nat.add_comm]
  exact (List.dedup_sublist _).length_le.trans_eq (count ks)

theorem sweep_exact {q : Query} {ks : Equations} {d : Equations} :
    d ∈ sweep q ks ↔ ∃ e ∈ ks, ∃ f ∈ ks, Certified q e f ∧ d = [f,e] := by
  simp only [sweep,withFirst,List.mem_flatMap]
  constructor
  · rintro ⟨e,he,f,hf,hit⟩
    change d ∈ collect ((q,e),AffineCoverClosure.close (AffineCoverTwoCuts.cut q e)) f at hit
    unfold collect at hit
    split at hit
    · rename_i good
      exact ⟨e,he,f,hf,(ready_exact q e f).mp good,List.mem_singleton.mp hit⟩
    · exact (List.not_mem_nil hit).elim
  · rintro ⟨e,he,f,hf,good,rfl⟩
    exact ⟨e,he,f,hf,by simp [collect,(ready_exact q e f).mpr good]⟩

theorem sweep_subset_pool (q : Query) (ks : Equations) : sweep q ks ⊆ pool ks := by
  intro d mem
  obtain ⟨e,he,f,hf,_,rfl⟩ := sweep_exact.mp mem
  exact pool_exact.mpr ⟨e,he,f,hf,rfl⟩

theorem tick_membership {s : Stage} {d : Equations} :
    d ∈ (tick s).2 ↔ d ∈ s.1.2 ∧ (d ∈ s.2 ∨ d ∈ sweep (premise s) s.1.1.2) := by
  simp only [tick,keep,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]

theorem tick_retains {s : Stage} (within : s.2.Sublist s.1.2) : s.2.Sublist (tick s).2 := by
  let p := keep s (sweep (premise s) s.1.1.2)
  have retains : s.2.filter p = s.2 := by
    apply List.filter_eq_self.mpr
    intro r used
    simp only [p,keep,List.contains_iff_mem.mpr used,Bool.true_or]
  change s.2.Sublist (s.1.2.filter p)
  simpa only [retains] using within.filter p

theorem rounds_shape (s : Stage) (n : Nat) (within : s.2.Sublist s.1.2) :
    (tick^[n] s).1 = s.1 ∧ (tick^[n] s).2.Sublist s.1.2 := by
  induction n with
  | zero => exact ⟨rfl,within⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1,show (_ : Denials).Sublist s.1.2 from ih.1 ▸ List.filter_sublist⟩

private theorem enough_rounds (s : Stage) (n : Nat) (within : s.2.Sublist s.1.2)
    (enough : s.1.2.length ≤ s.2.length + n) : tick (tick^[n] s) = tick^[n] s := by
  induction n generalizing s with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Nat.add_zero] at *
    exact Prod.ext rfl ((tick_retains within).eq_of_length_le
      ((show (tick s).2.Sublist s.1.2 from List.filter_sublist).length_le.trans enough)).symm
  | succ n ih =>
    by_cases same : tick s = s
    · rw [Function.iterate_fixed same,same]
    · have strict : s.2.length < (tick s).2.length := by
        have sub := tick_retains within
        exact lt_of_le_of_ne sub.length_le (fun eq => same (Prod.ext rfl (sub.eq_of_length eq).symm))
      rw [Function.iterate_succ_apply]
      exact ih (tick s) List.filter_sublist (by change s.1.2.length ≤ (tick s).2.length + n; omega)

theorem finish_fixed (q : Query) : tick (finish q) = finish q := by
  exact enough_rounds (seed q) _ (List.nil_sublist _) (by simp [seed])

theorem finish_exhausted (q : Query) :
    sweep (premise (finish q)) (finish q).1.1.2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d found
  obtain ⟨e,he,f,hf,good,rfl⟩ := sweep_exact.mp found
  have shape := (rounds_shape (seed q) (seed q).1.2.length (List.nil_sublist _)).1
  change (finish q).1 = (seed q).1 at shape
  have inventory : (finish q).1.2 = pool (finish q).1.1.2 := by rw [shape]; rfl
  have listed : [f,e] ∈ (tick (finish q)).2 :=
    tick_membership.mpr ⟨inventory ▸ pool_exact.mpr ⟨e,he,f,hf,rfl⟩,Or.inr found⟩
  rw [finish_fixed] at listed
  have covered : AffineCoverTwoCuts.repeats (premise (finish q)) e f = true :=
    (repeats_exact (premise (finish q)) e f).mpr
    ⟨[f,e],List.mem_append_right _ listed,fun a on => ((holds_append [f,e] (premise (finish q)).1 a).mp on).1⟩
  rw [good.2.1] at covered
  exact (by decide : false ≠ true) covered

theorem tick_exact (s : Stage) (a : Assignment) (within : s.2.Sublist s.1.2) :
    AffineCoverClosure.Holds (premise (tick s)) a ↔ AffineCoverClosure.Holds (premise s) a := by
  change AffineCoverClosure.Holds (s.1.1.1.1,s.1.1.1.2 ++ (tick s).2) a ↔
    AffineCoverClosure.Holds (s.1.1.1.1,s.1.1.1.2 ++ s.2) a
  constructor
  · intro h
    refine ⟨h.1,fun d used => h.2 d ?_⟩
    rcases List.mem_append.mp used with old | inBank
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ ((tick_retains within).subset inBank)
  · intro h
    refine ⟨h.1,fun d used => ?_⟩
    rcases List.mem_append.mp used with old | inBank
    · exact h.2 d (List.mem_append_left _ old)
    · rcases (tick_membership.mp inBank).2 with haveOld | proof
      · exact h.2 d (List.mem_append_right _ haveOld)
      · obtain ⟨e,_,f,_,good,rfl⟩ := sweep_exact.mp proof
        exact certificate_avoided good a h

theorem rounds_exact (s : Stage) (n : Nat) (a : Assignment) (within : s.2.Sublist s.1.2) :
    AffineCoverClosure.Holds (premise (tick^[n] s)) a ↔ AffineCoverClosure.Holds (premise s) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have shape := rounds_shape s n within
    exact (tick_exact (tick^[n] s) a (shape.1.symm ▸ shape.2)).trans ih

theorem closed_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (premise (finish q)) a ↔ AffineCoverClosure.Holds q a := by
  have original : premise (seed q) = q := by simp [premise,seed]
  simpa only [finish,original] using rounds_exact (seed q) (seed q).1.2.length a (List.nil_sublist _)

theorem rounds_retains (s : Stage) (n : Nat) (within : s.2.Sublist s.1.2) :
    s.2.Sublist (tick^[n] s).2 := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have shape := rounds_shape s n within
    exact ih.trans (tick_retains (shape.1.symm ▸ shape.2))

theorem saturated_contains_round (q : Query) (n : Nat) : (tick^[n] (seed q)).2 ⊆ (finish q).2 := by
  let s := seed q
  let cap := s.1.2.length
  by_cases early : n ≤ cap
  · have eq : cap = (cap - n) + n := by omega
    change (tick^[n] s).2 ⊆ (tick^[cap] s).2
    conv_rhs => rw [eq,Function.iterate_add_apply]
    have shape := rounds_shape s n (List.nil_sublist _)
    exact (rounds_retains _ _ (shape.1.symm ▸ shape.2)).subset
  · have eq : n = (n - cap) + cap := by omega
    change (tick^[n] s).2 ⊆ (finish q).2
    rw [eq,Function.iterate_add_apply]
    change (tick^[(n-cap)] (finish q)).2 ⊆ (finish q).2
    rw [Function.iterate_fixed (finish_fixed q)]

theorem first_round_contains_learned (q : Query) : learn q ⊆ (tick (seed q)).2 := by
  intro d listed
  obtain ⟨e,he,f,hf,good,rfl⟩ := learned_exact.mp listed
  have original : premise (seed q) = q := by simp [premise,seed]
  apply tick_membership.mpr
  exact ⟨pool_exact.mpr ⟨e,he,f,hf,rfl⟩,
    Or.inr (show [f,e] ∈ sweep (premise (seed q)) (keys q) by
      rw [original]; exact sweep_exact.mpr ⟨e,he,f,hf,good,rfl⟩)⟩

theorem final_contains_learned (q : Query) : learn q ⊆ (finish q).2 :=
  fun _ mem => saturated_contains_round q 1 (first_round_contains_learned q mem)

theorem runFrom_correct (q : Query) : Correct (runFrom q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  cases old : AffineCoverTwoCuts.fallback q with
  | some b =>
    exact fallback_correct _ bit (by simpa [runFrom,old] using hit)
  | none =>
    have known : AffineCoverGrouped.Saturation.run (premise (finish q)) = some bit := by
      simpa [runFrom,old] using hit
    exact (AffineCoverGrouped.Saturation.run_exact known).trans (exists_congr (closed_exact q))

theorem run_correct (q : Query) : Correct (run q) (AffineCoverLeaf.SAT q) := by
  intro bit hit
  exact (runFrom_correct _ bit hit).trans (exists_congr (AffineCoverGrouped.Saturation.close_exact q))

theorem runFrom_keeps_one_sweep {q : Query} {bit : Bool} (hit : continueWith q = some bit) :
    runFrom q = some bit := by
  cases old : AffineCoverTwoCuts.fallback q with
  | some b => simpa [runFrom,continueWith,old] using hit
  | none =>
    have eq : (finish q).1.1.1 = q := congrArg (fun p : Frame => p.1.1)
      (rounds_shape (seed q) _ (List.nil_sublist _)).1
    have endPremise : premise (finish q) = (q.1,q.2 ++ (finish q).2) := by
      change ((finish q).1.1.1.1,(finish q).1.1.1.2 ++ (finish q).2) = _
      rw [eq]
    have embeds : (augment q).2 ⊆ (premise (finish q)).2 := by
      rw [endPremise]
      intro d used
      rcases List.mem_append.mp used with old | discovered
      · exact List.mem_append_left _ old
      · exact List.mem_append_right _ (final_contains_learned q discovered)
    have safe : SoundExtension (augment q) (premise (finish q)).2 := by
      intro a on d used
      exact ((closed_exact q a).mpr ((augment_exact q a).mp on)).2 d used
    have kept := saturation_keeps_sound_extension embeds safe
      (show AffineCoverGrouped.Saturation.run (augment q) = some bit from
        by simpa [continueWith,old,runLearned] using hit)
    simpa only [runFrom,old,endPremise,augment] using kept

theorem run_keeps_one_sweep {q : Query} {bit : Bool} (hit : Learning.run q = some bit) :
    run q = some bit := runFrom_keeps_one_sweep hit

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration

