import ResidualAffineCoverTwoCutsDecisionFixture

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Decision

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverTwoCuts (ask cell cut repeats repeats_exact directions probe probe_unshared stage after independent
  join_true scan scan_correct firstWith fallback)
open Product (Named pack fuse pack_mem pack_holds product_cannot_accept product_cannot_refute)
open AffineCoverGrouped.Saturation (Stopped Stable stopped_exact step_progress stable_of_subset ordinary_off)

set_option maxRecDepth 15500
set_option maxHeartbeats 800000

private theorem single_safe {i : Fin 3} {e : Eqn} (available : e ∈ keys (part i))
    (live : XORSAT.Satisfiable (cut (part i) e).1) :
    ask (cut (part i) e) ≠ some false := by
  intro no
  have h := List.all_eq_true.mp (local_single_does_not_refute i) e available
  rw [no,(XORSAT.solve_eq_true_iff _).mpr live] at h
  exact (by decide : false ≠ true) h

private theorem no_cut_safe (i : Fin 3) : ask (part i) ≠ some false := by
  intro no
  have notEmpty : (part i).2.isEmpty = false := by fin_cases i <;> decide +kernel
  change AffineCoverPairClosure.finish (AffineCoverClosure.close (part i)) = some false at no
  rw [part_untouched] at no
  simp only [AffineCoverPairClosure.finish,notEmpty,Bool.false_eq_true,ite_false] at no
  contradiction

theorem learned_root_upper : learn root ⊆ upper := by
  intro d wasLearned
  obtain ⟨e,he,f,hf,good,rfl⟩ := learned_exact.mp wasLearned
  obtain ⟨i,placeE⟩ := root_key_local he
  obtain ⟨j,placeF⟩ := root_key_local hf
  let parts := placed i j e f
  have localLive (k : Fin 3) : XORSAT.Satisfiable (parts k).1 := by
    obtain ⟨a,on⟩ := good.1
    exact ⟨a, (pack_holds.mp ((placement i j e f a).mp on)) k⟩
  have localBad : ∃ k, ask (parts k) = some false := by
    by_contra no
    push Not at no
    exact (product_cannot_refute (location (local_key_located placeE) (local_key_located placeF))
      (q := cell root e f) (parts := parts) rfl (fun a => (placement i j e f a).mpr) no) good.2.2
  obtain ⟨k,refuted⟩ := localBad
  by_cases ae : k = i <;> by_cases af : k = j
  · subst i
    subst j
    have eq : parts k = cell (part k) e f := by simp [parts,placed,cell,cut,part]
    rw [eq] at refuted
    have live : XORSAT.Satisfiable (cell (part k) e f).1 := good.1
    have fresh : repeats (part k) e f = false := by
      apply Bool.eq_false_of_not_eq_true
      intro copy
      obtain ⟨r,used,contains⟩ := (repeats_exact (part k) e f).mp copy
      have reused : repeats root e f = true :=
        (repeats_exact root e f).mpr ⟨r,pack_mem.mpr ⟨k,used⟩,contains⟩
      rw [good.2.1] at reused
      exact (by decide : false ≠ true) reused
    exact pack_mem.mpr ⟨k,local_learning_limit k
      (learned_exact.mpr ⟨e,placeE,f,placeF,⟨live,fresh,refuted⟩,rfl⟩)⟩
  · subst i
    have eq : parts k = cut (part k) e := by simp [parts,placed,af,cut,part]
    exact (single_safe placeE (eq ▸ localLive k) (eq ▸ refuted)).elim
  · subst j
    have eq : parts k = cut (part k) f := by simp [parts,placed,ae,cut,part]
    exact (single_safe placeF (eq ▸ localLive k) (eq ▸ refuted)).elim
  · have eq : parts k = part k := by simp [parts,placed,ae,af,part]
    exact (no_cut_safe k (eq ▸ refuted)).elim

private theorem root_has_a_model : AffineCoverLeaf.SAT root := by
  refine ⟨fun _ => false,?_,?_⟩
  · change AffineSystem.Holds [] _
    simp [AffineSystem.Holds]
  · intro d logged
    obtain ⟨i,used⟩ := pack_mem.mp logged
    intro hit
    have gateOn := hit (gate i) (each_denial_contains_gate used)
    simp [gate,pin,AffineEquation.Holds] at gateOn

private theorem untouched_denial (i : Fin 3) :
    [gate i,switch i,pin i 2 false] ∈ (AffineCoverClosure.close (part i)).2 := by
  rw [part_untouched]
  exact List.mem_cons_self

private theorem scoped_probe_cannot_accept {e f : Eqn} {i j : Fin 3} (a : Named owner i e) (b : Named owner j f) :
    probe root e f ≠ some true := by
  intro accepted
  have spare : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide +kernel
  obtain ⟨k,left,right⟩ := spare i j
  have none {g h : Eqn} (gLocal : Named owner i g) (hLocal : Named owner j h) :
      ask (cell root g h) ≠ some true := by
    have eq : placed i j g h k = part k := by simp [placed,left,right,part]
    apply product_cannot_accept (location gLocal hLocal) (parts := placed i j g h) (q := cell root g h)
      rfl (placement i j g h) (i := k)
    exact eq.symm ▸ untouched_denial k
  by_cases real : independent (stage root e) f = true
  · rw [probe_unshared _ _ _ real] at accepted
    rcases (join_true ..).mp accepted with first | last
    · exact ((join_true ..).mp first).elim (none a b) (none a (show Named owner j (AffineWidthTwo.negate f) from b))
    · have a' : Named owner i (AffineWidthTwo.negate e) := a
      exact ((join_true ..).mp last).elim (none a' b) (none a' (show Named owner j (AffineWidthTwo.negate f) from b))
  · simp [probe,after,real] at accepted

private theorem direction_is_key {q : Query} {e : Eqn} (known : e ∈ directions q) : e ∈ keys q :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,known,List.mem_cons_self⟩)

private theorem root_scan_abstains : scan root = none := by
  have test {q : Query} (model : AffineCoverLeaf.SAT q)
      (no : ∀ e ∈ directions q,∀ f ∈ directions q,probe q e f ≠ some true) : scan q = none := by
    cases found : scan q with
    | none => rfl
    | some b =>
      cases b with
      | false =>
        exact ((by decide : false ≠ true) ((scan_correct q false found).mpr model)).elim
      | true =>
        obtain ⟨e,he,picked⟩ := List.exists_of_findSome?_eq_some found
        obtain ⟨f,hf,reply⟩ := List.exists_of_findSome?_eq_some picked
        exact (no e he f hf reply).elim
  apply test root_has_a_model
  intro e he f hf
  obtain ⟨i,hi⟩ := root_key_local (direction_is_key he)
  obtain ⟨j,hj⟩ := root_key_local (direction_is_key hf)
  exact scoped_probe_cannot_accept (local_key_located hi) (local_key_located hj)

private theorem root_fallback_abstains : fallback root = none := by
  have pending : root.2.isEmpty = false := by decide +kernel
  have atFinish : AffineCoverPairClosure.finish root = none := by
    simp only [AffineCoverPairClosure.finish,pending,Bool.false_eq_true,ite_false]
  rw [fallback,atFinish]
  exact root_scan_abstains

private theorem learn_stage_abstains : runLearned root = none := by
  let max := (([] : Equations),root.2 ++ upper)
  have maxFixed : AffineCoverGrouped.Saturation.step max = max := upper_fixed
  have stopped : Stopped max := by
    by_contra go
    have progress := step_progress go
    rw [maxFixed] at progress
    omega
  obtain ⟨allLive,stable⟩ := (stopped_exact max).mp stopped
  have subset : (augment root).2 ⊆ max.2 := by
    intro d used
    rcases List.mem_append.mp used with keep | add
    · exact List.mem_append_left _ keep
    · exact List.mem_append_right _ (learned_root_upper add)
  have liveActual : ∀ d ∈ (augment root).2, XORSAT.Satisfiable (d ++ (augment root).1) :=
    fun d hd => allLive d (subset hd)
  have stableActual : Stable (augment root).2 (augment root).1 := stable_of_subset subset stable
  have stoppedActual := (stopped_exact (augment root)).mpr ⟨liveActual,stableActual⟩
  have idle : AffineCoverGrouped.Saturation.step (augment root) = augment root := by
    simp only [AffineCoverGrouped.Saturation.step,(ordinary_off _).mpr stoppedActual.1,
      Bool.false_eq_true,ite_false,stoppedActual.2,Option.elim_none]
  have closeActual : AffineCoverGrouped.Saturation.close (augment root) = augment root :=
    Function.iterate_fixed idle _
  have residual : (augment root).2.isEmpty = false := by
    apply Bool.eq_false_of_not_eq_true
    intro empty
    have hx : [gate 0,switch 0,pin 0 2 false] ∈ (augment root).2 :=
      List.mem_append_left _ (pack_mem.mpr ⟨0,List.mem_cons_self⟩)
    rw [List.isEmpty_iff.mp empty] at hx
    exact List.not_mem_nil hx
  change AffineCoverPairClosure.finish (AffineCoverGrouped.Saturation.close (augment root)) = none
  rw [closeActual]
  simp only [AffineCoverPairClosure.finish,residual,Bool.false_eq_true,ite_false]

theorem one_sweep_abstains : Learning.run root = none := by
  rw [Learning.run,root_fixed,continueWith,root_fallback_abstains]
  exact learn_stage_abstains

private theorem local_guard_x (i : Fin 3) : ask (cell (part i) (gate i) (switch i)) = some false := by
  fin_cases i <;> decide +kernel

private theorem first_guard (i : Fin 3) : [switch i,gate i] ∈ learn root := by
  have live : XORSAT.solve (cell root (gate i) (switch i)).1 = true := by fin_cases i <;> decide +kernel
  have fresh : repeats root (gate i) (switch i) = false := by fin_cases i <;> decide +kernel
  have no : ask (cell root (gate i) (switch i)) = some false :=
    ask_refutation_monotone (large := cell (part i) (gate i) (switch i)) (fun _ on => on)
      (fun d used => pack_mem.mpr ⟨i,used⟩) (local_guard_x i)
  obtain ⟨g,x,_⟩ := local_gate_switch i
  exact learned_exact.mpr ⟨gate i,local_to_root_key g,switch i,local_to_root_key x,
    ⟨(XORSAT.solve_eq_true_iff _).mp live,fresh,no⟩,rfl⟩

private theorem later_alternative_local (i : Fin 3) (b : Bool) :
    ask (cell ([],(part i).2 ++ [[switch i,gate i]]) (output i b) (gate i)) = some false := by
  fin_cases i <;> cases b <;> decide +kernel

theorem both_guarded_outputs_second_round (i : Fin 3) (b : Bool) :
    [gate i,output i b] ∉ (tick (seed root)).2 ∧
    [gate i,output i b] ∈ (tick (tick (seed root))).2 := by
  have live : XORSAT.solve (cell root (output i b) (gate i)).1 = true := by
    fin_cases i <;> cases b <;> decide +kernel
  have fresh : repeats root (output i b) (gate i) = false := by
    fin_cases i <;> cases b <;> decide +kernel
  obtain ⟨g,_,lo,hi⟩ := local_gate_switch i
  have out : output i b ∈ keys root := local_to_root_key (by cases b; exact lo; exact hi)
  have unrefuted : ask (cell root (output i b) (gate i)) ≠ some false := by
    intro wrong
    have away : [gate i,output i b] ∉ upper := by fin_cases i <;> cases b <;> decide +kernel
    exact away (learned_root_upper (learned_exact.mpr ⟨output i b,out,gate i,local_to_root_key g,
      ⟨(XORSAT.solve_eq_true_iff _).mp live,fresh,wrong⟩,rfl⟩))
  have triggered : ask (cell (root.1,root.2 ++ [[switch i,gate i]]) (output i b) (gate i)) = some false :=
    ask_refutation_monotone (large := cell ([],(part i).2 ++ [[switch i,gate i]]) (output i b) (gate i))
      (fun _ on => on) (fun d used => by
        rcases List.mem_append.mp used with old | added
        · exact List.mem_append_left _ (pack_mem.mpr ⟨i,old⟩)
        · exact List.mem_append_right _ added) (later_alternative_local i b)
  exact second_round_from_one_certificate out (local_to_root_key g) (first_guard i)
    ((XORSAT.solve_eq_true_iff _).mp live) fresh unrefuted triggered

private theorem selected_in_second : selected ⊆ (tick (tick (seed root))).2 := by
  intro d listed
  obtain ⟨i,here⟩ := pack_mem.mp listed
  change d ∈ [[gate i,output i false],[gate i,output i true]] at here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl
  · exact (both_guarded_outputs_second_round i false).2
  · exact (both_guarded_outputs_second_round i true).2

private theorem answers_if_selected {n : Nat}
    (recorded : selected ⊆ (tick^[n] (seed root)).2) :
    AffineCoverGrouped.Saturation.run (premise (tick^[n] (seed root))) = some true := by
  let s := tick^[n] (seed root)
  have frame : s.1.1.1 = root :=
    congrArg (fun p : Frame => p.1.1) (rounds_shape (seed root) n (List.nil_sublist _)).1
  have target : premise s = ([],root.2 ++ s.2) := by
    change (s.1.1.1.1,s.1.1.1.2 ++ s.2) = _
    rw [frame]
    rfl
  have subset : root.2 ++ selected ⊆ (premise s).2 := by
    intro d logged
    rw [target]
    rcases List.mem_append.mp logged with old | added
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (recorded added)
  have safe : SoundExtension ([],root.2 ++ selected) (premise s).2 := by
    intro a model d used
    have orig : AffineCoverClosure.Holds root a := ⟨model.1,fun b hb => model.2 b (List.mem_append_left _ hb)⟩
    have origStage : AffineCoverClosure.Holds (premise (seed root)) a := orig
    exact ((rounds_exact (seed root) n a (List.nil_sublist _)).mpr origStage).2 d used
  have answer := saturation_keeps_sound_extension subset safe selected_suffices
  have same : (([] : Equations),(premise s).2) = premise s := Prod.ext (congrArg Prod.fst target).symm rfl
  rwa [same] at answer

theorem second_bank_answers : AffineCoverGrouped.Saturation.run (premise (tick (tick (seed root)))) = some true :=
  answers_if_selected (n := 2) selected_in_second

theorem fixed_bank_answers : AffineCoverGrouped.Saturation.run (premise (finish root)) = some true :=
  answers_if_selected (n := (seed root).1.2.length)
    (fun _ present => saturated_contains_round root 2 (selected_in_second present))

theorem iteration_decides : run root = some true := by
  rw [run,root_fixed,runFrom,root_fallback_abstains]
  exact fixed_bank_answers

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Decision

