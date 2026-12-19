import ResidualSemanticSupportPrivateWitnessFusionTagged

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged

open Join (Satisfiable)
open Turing.MultiTapeTM

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500

def run (ts : State) (ps : List Job) : State := ps.foldl replace ts

def prefixes (ts : State) : List Job → List State
  | [] => [ts]
  | p :: tail => ts :: prefixes (replace ts p) tail

def Ready (root ts : State) (ps : List Job) : Prop :=
  Keyed ts ∧ ps.Pairwise Apart ∧ ∀ p ∈ ps, Resident root ts p

theorem ready_perm {root ts : State} {ps qs : List Job}
    (h : Ready root ts ps) (same : ps.Perm qs) : Ready root ts qs :=
  ⟨h.1, (same.pairwise_iff (fun k => apart_symm k)).mp h.2.1,
    fun p hp => h.2.2 p (same.mem_iff.mpr hp)⟩

theorem ready_tail {root ts : State} {p : Job} {ps : List Job}
    (h : Ready root ts (p :: ps)) : Ready root (replace ts p) ps := by
  refine ⟨keyed_replace h.1 p, h.2.1.tail, ?_⟩
  intro q hq
  exact resident_after h.1 ((List.pairwise_cons.mp h.2.1).1 q hq)
    (h.2.2 p List.mem_cons_self) (h.2.2 q (List.mem_cons_of_mem _ hq))

theorem run_exact {root ts : State} {ps : List Job} (h : Ready root ts ps) :
    Satisfiable (eraseKeys (run ts ps)) ↔ Satisfiable (eraseKeys ts) := by
  induction ps generalizing ts with
  | nil => rfl
  | cons p ps ih =>
    exact (ih (ready_tail h)).trans (replace_exact h.1 (h.2.2 p List.mem_cons_self).1)

theorem run_length {root ts : State} {ps : List Job} (h : Ready root ts ps) :
    (run ts ps).length + ps.length = ts.length := by
  induction ps generalizing ts with
  | nil => simp [run]
  | cons p ps ih =>
    have head := replace_length h.1 (h.2.2 p List.mem_cons_self).1
    have tail := ih (ready_tail h)
    change (run (replace ts p) ps).length + (ps.length + 1) = ts.length
    omega

private theorem stage_bits {root ts : State} {p : Job} {ps : List Job}
    (h : Ready root ts (p :: ps)) :
    (bits (replace ts p) : Int) = (bits ts : Int) + delta root p := by
  obtain ⟨live,stays⟩ := h.2.2 p List.mem_cons_self
  rw [step_bits h.1 live]
  simp only [delta, summary, stays]

def untouched (ps : List Job) (f : Cell) : Bool :=
  ps.all fun p => (f.2 != p.1.2) && (f.2 != p.2.2)

private theorem rest_filter (ts : State) (ps : List Job) (p : Job) :
    (rest ts p).filter (untouched ps) = ts.filter (untouched (p :: ps)) := by
  simp only [rest,cut,List.filter_filter]
  apply List.filter_congr
  intro t _
  simp only [untouched,List.all_cons,Bool.and_assoc,Bool.and_comm]

theorem run_decompose {root ts : State} {ps : List Job} (h : Ready root ts ps) :
    run ts ps = (ps.map (summary root)).reverse ++ ts.filter (untouched ps) := by
  induction ps generalizing ts with
  | nil =>
    change ts = ts.filter (fun _ => true)
    simp
  | cons p ps ih =>
    have front := (h.2.2 p List.mem_cons_self).2
    have keep : untouched ps (summary root p) = true := by
      unfold untouched
      apply List.all_eq_true.mpr
      intro q inTail
      have off := (List.pairwise_cons.mp h.2.1).1 q inTail
      have left : (summary root p).2 ≠ q.1.2 := Ne.symm off.1
      have right : (summary root p).2 ≠ q.2.2 := Ne.symm off.2.2.1
      simp [left,right]
    change run (replace ts p) ps = _
    rw [ih (ready_tail h)]
    have form : replace ts p = summary root p :: rest ts p := by
      simp only [replace,summary,front]
    rw [form,List.filter_cons,ite_eq_left keep,rest_filter]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem run_perm {root ts : State} {ps qs : List Job} (h : Ready root ts ps) (same : ps.Perm qs) :
    (run ts ps).Perm (run ts qs) := by
  rw [run_decompose h,run_decompose (ready_perm h same)]
  have sameRest : ts.filter (untouched ps) = ts.filter (untouched qs) := by
    apply List.filter_congr
    intro f _
    apply Bool.eq_iff_iff.mpr
    simp only [untouched,List.all_eq_true]
    exact ⟨fun w p hp => w p (same.mem_iff.mpr hp),fun w p hp => w p (same.mem_iff.mp hp)⟩
  rw [sameRest]
  exact ((List.reverse_perm _).trans
    ((same.map (summary root)).trans (List.reverse_perm _).symm)).append_right _

theorem bits_perm {a b : State} (h : a.Perm b) : bits a = bits b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [bits_cons,ih]
  | swap _ _ _ => simp only [bits_cons]; omega
  | trans _ _ a b => exact a.trans b

def ordered (root : State) (ps : List Job) : List Job :=
  (ps.filter (fun p => decide (delta root p ≤ 0))) ++ (ps.filter fun p => !decide (delta root p ≤ 0))

theorem ordered_perm (root : State) (ps : List Job) : (ordered root ps).Perm ps :=
  List.filter_append_perm _ _

theorem initial_mem_prefixes (ts : State) (ps : List Job) : ts ∈ prefixes ts ps := by
  cases ps <;> simp [prefixes]

theorem final_mem_prefixes (ts : State) (ps : List Job) : run ts ps ∈ prefixes ts ps := by
  induction ps generalizing ts with
  | nil => exact initial_mem_prefixes ts []
  | cons p tail ih => exact List.mem_cons_of_mem _ (ih (replace ts p))

private theorem smaller_prefixes {root ts : State} {ps : List Job} (h : Ready root ts ps)
    (small : ∀ p ∈ ps, delta root p ≤ 0) :
    ∀ b ∈ prefixes ts ps, bits b ≤ bits ts := by
  induction ps generalizing ts with
  | nil => simp [prefixes]
  | cons p tail ih =>
    intro b member
    rw [prefixes] at member
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · have stage := stage_bits h
      have cut := small p List.mem_cons_self
      have bound := ih (ready_tail h) (fun q hq => small q (List.mem_cons_of_mem _ hq)) b later
      omega

private theorem larger_prefixes {root ts : State} {ps : List Job} (h : Ready root ts ps)
    (large : ∀ p ∈ ps, 0 ≤ delta root p) :
    ∀ b ∈ prefixes ts ps, bits b ≤ bits (run ts ps) := by
  induction ps generalizing ts with
  | nil => simp [prefixes,run]
  | cons p tail ih =>
    intro b member
    rw [prefixes] at member
    have next := ih (ready_tail h) (fun q hq => large q (List.mem_cons_of_mem _ hq))
    change bits b ≤ bits (run (replace ts p) tail)
    rcases List.mem_cons.mp member with rfl | later
    · have stage := stage_bits h
      have grows := large p List.mem_cons_self
      exact (by omega : bits b ≤ bits (replace b p)).trans (next _ (initial_mem_prefixes _ _))
    · exact next b later

private theorem split_prefixes {ts b : State} {as bs : List Job} (seen : b ∈ prefixes ts (as ++ bs)) :
    b ∈ prefixes ts as ∨ b ∈ prefixes (run ts as) bs := by
  induction as generalizing ts with
  | nil => exact Or.inr seen
  | cons p tail ih =>
    simp only [List.cons_append,prefixes] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact Or.inl (initial_mem_prefixes _ _)
    · rcases ih later with l | r
      · exact Or.inl (List.mem_cons_of_mem _ l)
      · exact Or.inr r

private theorem ready_after_run {root ts : State} {as bs : List Job} (h : Ready root ts (as ++ bs)) :
    Ready root (run ts as) bs := by
  induction as generalizing ts with
  | nil => exact h
  | cons p tail ih => exact ih (ready_tail h)

theorem ordered_peak {root : State} {ps : List Job} (h : Ready root root ps) :
    ∀ b ∈ prefixes root (ordered root ps), bits b ≤ max (bits root) (bits (run root (ordered root ps))) := by
  have ready := ready_perm h (ordered_perm root ps).symm
  let as := ps.filter fun p => decide (delta root p ≤ 0)
  let bs := ps.filter fun p => !decide (delta root p ≤ 0)
  change Ready root root (as ++ bs) at ready
  intro b member
  change b ∈ prefixes root (as ++ bs) at member
  have small : ∀ p ∈ as, delta root p ≤ 0 :=
    fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have large : ∀ p ∈ bs, 0 ≤ delta root p := by
    intro p hp
    have deltaPos : ¬ delta root p ≤ 0 := by simpa using (List.mem_filter.mp hp).2
    exact (lt_of_not_ge deltaPos).le
  rcases split_prefixes member with first | last
  · have hA : Ready root root as := ⟨ready.1,(List.pairwise_append.mp ready.2.1).1,
      fun p hp => ready.2.2 p (List.mem_append_left _ hp)⟩
    exact (smaller_prefixes hA small _ first).trans (Nat.le_max_left ..)
  · have upper := larger_prefixes (ready_after_run ready) large _ last
    have eq : run root (ordered root ps) = run (run root as) bs := List.foldl_append
    exact (eq ▸ upper).trans (Nat.le_max_right ..)

theorem optimal_peak {root : State} {ps qs : List Job} {cap : Nat} (h : Ready root root ps)
    (same : ps.Perm qs) (fits : ∀ b ∈ prefixes root qs, bits b ≤ cap) :
    ∀ b ∈ prefixes root (ordered root ps), bits b ≤ cap := by
  have eq := bits_perm (run_perm (ready_perm h (ordered_perm root ps).symm) ((ordered_perm root ps).trans same))
  intro b hb
  exact (ordered_peak h _ hb).trans (max_le (fits _ (initial_mem_prefixes _ _))
    (eq ▸ fits _ (final_mem_prefixes _ _)))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged
