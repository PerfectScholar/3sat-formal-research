import ResidualBinarySaturationNative

/-! The binary part of a saturated formula is monotone under clause
inclusion, in the semantic order. Shortening choices can differ. -/
namespace CanonicalResidual.LocalBinary

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 900000

private def Implies (b : CNF Nat) (r : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, b.eval a = true → r.eval a = true

private def Above (s t : State) : Prop :=
  (∀ a : Nat → Bool, t.1.eval a = true → s.1.eval a = true) ∧
  ∀ r ∈ s.2, r ∈ t.2 ∨ Implies t.1 r

private theorem Above.trans {s t u : State} (next : Above s t) (later : Above t u) : Above s u :=
  ⟨fun _ fit => next.1 _ (later.1 _ fit),fun _ hr =>
    (next.2 _ hr).elim (later.2 _) (fun consequence => Or.inr fun a fit => consequence a (later.1 a fit))⟩

private theorem above_of_subset {s t : State} (binary : s.1 ⊆ t.1) (wide : s.2 ⊆ t.2) : Above s t :=
  ⟨fun _ fit => (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp fit r (binary hr)),
    fun _ hr => Or.inl (wide hr)⟩

private theorem insert_above {s : State} (width : Binary s.1) (r : Clause Nat) :
    Above (s.1,r::s.2) (insertRow s r) := by
  cases selected : tryRow s.1 r with
  | none => simpa [insertRow,selected] using (above_of_subset (s := (s.1,r::s.2)) (t := (s.1,r::s.2)) (fun _ => id) (fun _ => id))
  | some short =>
    have law := (tryRow_spec width selected).2
    rw [insertRow,selected]
    constructor
    · intro _a fit
      exact (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_cons] using fit)).2
    · intro _q hq
      rcases List.mem_cons.mp hq with rfl | old
      · apply Or.inr
        intro a fit
        obtain ⟨yes,base⟩ := Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_cons] using fit)
        exact (law a base).trans yes
      · exact Or.inl old

private theorem fold_above (rows : CNF Nat) {s : State} (width : Binary s.1) :
    Above (s.1,rows ++ s.2) (rows.foldl insertRow s) := by
  induction rows generalizing s with
  | nil => exact above_of_subset (fun _ => id) (fun _ => id)
  | cons r rows ih =>
    let next := insertRow s r
    have binary : Binary next.1 := by
      unfold next insertRow
      cases h : tryRow s.1 r with
      | none => exact width
      | some short =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | old
        · exact (tryRow_spec width h).1.le
        · exact width c old
    have part := insert_above width r
    have edge : Above (s.1,(r::rows) ++ s.2) (next.1,rows ++ next.2) := by
      refine ⟨part.1,fun q used => ?_⟩
      have more : q ∈ rows ∨ q ∈ r :: s.2 := by
        simpa [List.mem_append,List.mem_cons,or_left_comm] using used
      exact more.elim (fun h => Or.inl (List.mem_append_left _ h))
        (fun h => (part.2 q h).imp_left (List.mem_append_right _))
    exact edge.trans (ih binary)

private theorem sweep_above {s : State} (width : Binary s.1) : Above s (sweep s) := by
  have report := fold_above s.2 (s := (s.1,[])) width
  simpa [Above,sweep] using report

private theorem saturate_above (f : CNF Nat) : Above (start f) (saturate f) := by
  have go (n : Nat) : Above (start f) ((sweep^[n]) (start f)) ∧ Binary (((sweep^[n]) (start f)).1) := by
    induction n with
    | zero => exact ⟨above_of_subset (fun _ => id) (fun _ => id),start_binary f⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (sweep_above ih.2),(sweep_preserves ih.2 (fun _ => false)).1⟩
  exact (go _).1

private theorem absent_short_mono {b t : CNF Nat} (bw : Binary b) (tw : Binary t)
    (implies : ∀ a : Nat → Bool, t.eval a = true → b.eval a = true) {r : Clause Nat}
    (quiet : tryRow t r = none) : tryRow b r = none := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> try rfl
  have transfer (a b' c : Literal Nat) (yes : probe t a b' c = true) : probe b a b' c = true := by
    obtain ⟨model,fit,ha,hb,hc⟩ := (probe_iff tw a b' c).mp yes
    exact (probe_iff bw a b' c).mpr ⟨model,implies model fit,ha,hb,hc⟩
  have all : probe t x y z = true ∧ probe t x z y = true ∧ probe t y z x = true := by
    cases one : probe t x y z <;> cases two : probe t x z y <;> cases three : probe t y z x <;>
      simp_all [tryRow,shorten]
  simp [tryRow,shorten,transfer x y z all.1,transfer x z y all.2.1,transfer y z x all.2.2]

private theorem insert_simulates {s t : State} (ready : Fixed t) (sw : Binary s.1) (tw : Binary t.1)
    {r : Clause Nat} (stronger : Above (s.1,r::s.2) t) : Above (insertRow s r) t := by
  cases selected : tryRow s.1 r with
  | none => simpa [insertRow,selected] using stronger
  | some q =>
    have rEnters : Implies t.1 r := by
      rcases stronger.2 r List.mem_cons_self with pending | certified
      · have no := absent_short_mono sw tw stronger.1 (ready r pending)
        rw [selected] at no
        contradiction
      · exact certified
    have law := (tryRow_spec sw selected).2
    rw [insertRow,selected]
    refine ⟨fun a h => ?_,fun c hc => stronger.2 c (List.mem_cons_of_mem _ hc)⟩
    exact (Bool.and_eq_true_iff.mpr ⟨(law a (stronger.1 a h)).symm.trans (rEnters a h),stronger.1 a h⟩)

private theorem fold_simulates {t : State} (ready : Fixed t) (tw : Binary t.1)
    (rows : CNF Nat) {s : State} (sw : Binary s.1) (stronger : Above (s.1,rows ++ s.2) t) :
    Above (rows.foldl insertRow s) t := by
  induction rows generalizing s with
  | nil => exact stronger
  | cons r rows ih =>
    let next := insertRow s r
    have step := insert_simulates ready sw tw (r := r)
      ⟨stronger.1,fun c hc => stronger.2 c ((List.mem_cons.mp hc).elim
        (fun eq => eq ▸ List.mem_cons_self) (fun old => List.mem_cons_of_mem _ (List.mem_append_right rows old)))⟩
    have binary : Binary next.1 := by
      unfold next insertRow
      cases h : tryRow s.1 r with
      | none => exact sw
      | some short =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | old
        · exact (tryRow_spec sw h).1.le
        · exact sw c old
    refine ih binary ⟨step.1,fun c hc => ?_⟩
    rcases List.mem_append.mp hc with pending | prior
    · exact stronger.2 c (List.mem_cons_of_mem _ (List.mem_append_left _ pending))
    · exact step.2 c prior

private theorem sweep_simulates {s t : State} (ready : Fixed t)
    (sw : Binary s.1) (tw : Binary t.1) (stronger : Above s t) : Above (sweep s) t := by
  have report := fold_simulates ready tw s.2 (s := (s.1,[])) sw (by simpa using stronger)
  simpa [Above,sweep] using report

theorem saturated_binary_of_fixed {f : CNF Nat} {t : State} (ready : Fixed t) (tw : Binary t.1)
    (base : ∀ a : Nat → Bool, t.1.eval a = true → (start f).1.eval a = true)
    (rows : ∀ r ∈ (start f).2, r ∈ t.2 ∨ ∀ a : Nat → Bool, t.1.eval a = true → r.eval a = true)
    (a : Nat → Bool) (fit : t.1.eval a = true) : (saturate f).1.eval a = true := by
  have go (n : Nat) : Above ((sweep^[n]) (start f)) t ∧ Binary (((sweep^[n]) (start f)).1) := by
    induction n with
    | zero => exact ⟨⟨base,rows⟩,start_binary f⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨sweep_simulates ready ih.2 tw ih.1,(sweep_preserves ih.2 a).1⟩
  exact (go (f.length+1)).1.1 a fit

theorem saturated_binary_monotone {f g : CNF Nat} (included : f ⊆ g) (a : Nat → Bool) :
    (saturate g).1.eval a = true → (saturate f).1.eval a = true := by
  let t := saturate g
  have base : Above (start f) (start g) := above_of_subset
    (fun r hr => List.mem_filter.mpr ⟨included (List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2⟩)
    (fun r hr => List.mem_filter.mpr ⟨included (List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2⟩)
  have tw : Binary t.1 := (saturate_preserves g a).1
  have stronger := base.trans (saturate_above g)
  exact saturated_binary_of_fixed (saturate_fixed g) tw stronger.1 stronger.2 a

theorem saturated_initial_binary (f : CNF Nat) (a : Nat → Bool) :
    (saturate f).1.eval a = true → (start f).1.eval a = true :=
  (saturate_above f).1 a

theorem saturated_accounts_wide {f : CNF Nat} {r : Clause Nat} (seen : r ∈ f) (wide : r.length = 3) :
    r ∈ (saturate f).2 ∨ ∀ a : Nat → Bool, (saturate f).1.eval a = true → r.eval a = true :=
  (saturate_above f).2 r (List.mem_filter.mpr ⟨seen,by simp [isBinary,wide]⟩)

#print axioms saturated_binary_monotone
#print axioms saturated_binary_of_fixed
#print axioms saturated_initial_binary
#print axioms saturated_accounts_wide

end CanonicalResidual.LocalBinary
