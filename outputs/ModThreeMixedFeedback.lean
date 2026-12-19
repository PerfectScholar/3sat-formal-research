import ModThreeMixedRelative

/-! Feed exact binary replacements into the next scan of the same prepared board.
Only clauses with a certified replacement leave the queue. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback

open Cslib.Logic.PL Cslib.Complexity
open PairMasks (seed)
open CoordinateMasks (coordinates)
open Signatures (Trace trace prepare prepare_exact)
open PinSummary.ExteriorScope

abbrev State := CNF Nat × CNF Nat
abbrev Setup := CNF Nat × System × CNF Nat
abbrev Report := Clause Nat × Option (CNF Nat)

def setup (n : Nat) (base : System) : Setup :=
  (BinaryCoreSummary.catalog (List.range n),base,PairMasks.Contract.core base)

def report (p : Setup) (s : State) : List Report :=
  let o := GuardImplicationTable.build (p.2.2 ++ s.1)
  s.2.map fun c => (c,Relative.plan o p.2.1 c)

def pending (rs : List Report) : CNF Nat :=
  (rs.filter fun p => p.2.isNone).map Prod.fst

def grants (rs : List Report) : CNF Nat := rs.flatMap fun p => p.2.getD []

def absorb (catalog old extra : CNF Nat) : CNF Nat :=
  catalog.filter fun r => old.contains r || extra.contains r

def step (p : Setup) (s : State) : State :=
  let rs := report p s
  let todo := pending rs
  if todo.length < s.2.length then (absorb p.1 s.1 (grants rs),todo) else s

def close (p : Setup) (f : CNF Nat) : State := (step p)^[f.length] ([],f)

def offer (p : Setup) (s : State) (c : Clause Nat) : Option (CNF Nat) :=
  Relative.plan (GuardImplicationTable.build (p.2.2 ++ s.1)) p.2.1 c

theorem pending_filter (p : Setup) (s : State) :
    pending (report p s) = s.2.filter (fun c => (offer p s c).isNone) := by
  simp only [pending,report,offer,List.filter_map,List.map_map,Function.comp_def,List.map_id']

theorem pending_spec {p : Setup} {s : State} {c : Clause Nat} :
    c ∈ pending (report p s) ↔ c ∈ s.2 ∧ offer p s c = none := by
  rw [pending_filter,List.mem_filter,Option.isNone_iff_eq_none]

theorem grants_spec {p : Setup} {s : State} {d : Clause Nat} : d ∈ grants (report p s) ↔
    ∃ c ∈ s.2,∃ g,offer p s c = some g ∧ d ∈ g := by
  unfold grants
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨entry,found,hd⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp found
    change d ∈ (offer p s c).getD [] at hd
    cases hit : offer p s c with
    | none => simp [hit] at hd
    | some g => exact ⟨c,hc,g,hit,by simpa only [hit,Option.getD_some] using hd⟩
  · rintro ⟨c,hc,g,hit,hd⟩
    refine ⟨(c,offer p s c),List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    simpa only [hit,Option.getD_some] using hd

theorem step_pending (p : Setup) (s : State) : (step p s).2.Sublist s.2 := by
  unfold step
  dsimp only
  split
  · rw [pending_filter]
    exact List.filter_sublist
  · exact List.Sublist.refl _

theorem step_store {p : Setup} {s : State} (h : s.1.Sublist p.1) : (step p s).1.Sublist p.1 := by
  unfold step
  dsimp only
  split
  · exact List.filter_sublist
  · exact h

theorem round_shape (p : Setup) (f : CNF Nat) (k : Nat) :
    ((step p)^[k] ([],f)).1.Sublist p.1 ∧ ((step p)^[k] ([],f)).2.Sublist f := by
  induction k with
  | zero => exact ⟨List.nil_sublist _,List.Sublist.refl _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_store ih.1,(step_pending ..).trans ih.2⟩

theorem step_stuck (p : Setup) (s : State) : step p s = s ↔ ∀ c ∈ s.2,offer p s c = none := by
  have filtered : (pending (report p s)).Sublist s.2 := by
    rw [pending_filter]
    exact List.filter_sublist
  constructor
  · intro same
    have length : (pending (report p s)).length = s.2.length := by
      apply Nat.le_antisymm filtered.length_le
      apply Nat.le_of_not_gt
      intro less
      have eq : (pending (report p s)).length = s.2.length := by
        simpa only [step,less,ite_true] using congrArg (fun st : State => st.2.length) same
      exact (Nat.ne_of_lt less) eq
    have noDrop := filtered.eq_of_length length
    exact fun c h => pending_spec.mp (noDrop.symm ▸ h) |>.2
  · intro none
    have keep : pending (report p s) = s.2 := by
      rw [pending_filter,List.filter_eq_self]
      exact fun c hc => Option.isNone_iff_eq_none.mpr (none c hc)
    simp [step,keep]

theorem round_fixed (p : Setup) (s : State) (k : Nat) (enough : s.2.length ≤ k) :
    step p ((step p)^[k] s) = (step p)^[k] s := by
  induction k generalizing s with
  | zero =>
    have empt : s.2 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    simpa only [Function.iterate_zero_apply] using (step_stuck p s).mpr (by simp [empt])
  | succ k ih =>
    by_cases same : step p s = s
    · rw [Function.iterate_fixed same]
      exact same
    · have decrease : (step p s).2.length < s.2.length := by
        by_cases smaller : (pending (report p s)).length < s.2.length
        · simp only [step,smaller,ite_true]
        · exact (same (by simp only [step,smaller,ite_false])).elim
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_stuck (p : Setup) (f : CNF Nat) :
    ∀ c ∈ (close p f).2,offer p (close p f) c = none :=
  (step_stuck p _).mp (round_fixed p ([],f) f.length le_rfl)

def Models (n : Nat) (base : System) (s : State) (a : Nat → Bool) : Prop :=
  s.1.eval a = true ∧ ∀ c ∈ s.2,value (clause n base c) (seed n a) ≠ 2

private theorem offer_ready {p : Setup} {s : State} {c : Clause Nat} {g : CNF Nat}
    (hit : offer p s c = some g) : Split.ready p.2.1 c = true := by
  unfold offer Relative.plan at hit
  split at hit
  · assumption
  · contradiction

theorem offer_scope {n : Nat} {base : System} {s : State} {c : Clause Nat} {g : CNF Nat}
    (w : Width n base) (hit : offer (setup n base) s c = some g) : g ⊆ (setup n base).1 := by
  intro d hd
  have ok := offer_ready hit
  have info := Relative.plan_scope hit d hd
  exact (BinaryCoreSummary.catalog_spec _ _).mpr ⟨info.1,fun l hl =>
    List.mem_range.mpr (Split.banks_names w ok (info.2 l hl))⟩

theorem offer_exact {n : Nat} {base : System} {s : State} {c : Clause Nat} {g : CNF Nat}
    (w : Width n base) (hit : offer (setup n base) s c = some g) (a : Nat → Bool)
    (guards : ∀ r ∈ base,value r (seed n a) ≠ 2) (keep : s.1.eval a = true)
    (thin : ∀ d ∈ s.1,d.length ≤ 2) : g.eval a = true ↔ value (clause n base c) (seed n a) ≠ 2 := by
  have core := PairMasks.Contract.core_model w guards
  have binary : ∀ d ∈ PairMasks.Contract.core base ++ s.1,d.length ≤ 2 :=
    fun d hd => (List.mem_append.mp hd).elim (PairMasks.Contract.core_width base d) (thin d)
  rw [Relative.plan_exact binary hit]
  refine Iff.trans ?_ (Split.banks_exact w (offer_ready hit) a guards)
  constructor
  · rintro ⟨b,_,valid,same⟩
    exact (BinaryBankHull.agrees_on_names same).mp valid
  · intro valid
    exact ⟨a,by simp only [CNF.eval_append,core,keep,Bool.and_self],valid,fun _ _ => rfl⟩

theorem step_exact {n : Nat} {base : System} {s : State} (w : Width n base)
    (bounded : s.1.Sublist (setup n base).1) (a : Nat → Bool) (guards : ∀ r ∈ base,value r (seed n a) ≠ 2) :
    Models n base (step (setup n base) s) a ↔ Models n base s a := by
  let p := setup n base
  let rs := report p s
  have thin : ∀ d ∈ s.1,d.length ≤ 2 := fun d hd =>
    ((BinaryCoreSummary.catalog_spec _ _).mp (bounded.subset hd)).1
  have availableRows : grants rs ⊆ p.1 := by
    intro r hr
    obtain ⟨c,_,g,pick,used⟩ := grants_spec.mp hr
    exact offer_scope w pick used
  unfold step
  dsimp only
  split
  · change Models n base (absorb p.1 s.1 (grants rs),pending rs) a ↔ Models n base s a
    have learns {d : Clause Nat} : d ∈ absorb p.1 s.1 (grants rs) ↔ d ∈ s.1 ∨ d ∈ grants rs := by
      simp only [absorb,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]
      exact ⟨And.right,fun h => ⟨h.elim (fun old => bounded.subset old) (fun new => availableRows new),h⟩⟩
    constructor
    · rintro ⟨stored,left⟩
      have old := (CNF.eval_eq_true_iff ..).mpr fun d hd =>
        (CNF.eval_eq_true_iff ..).mp stored d (learns.mpr (Or.inl hd))
      refine ⟨old,fun c hc => ?_⟩
      cases hit : offer p s c with
      | none => exact left c (pending_spec.mpr ⟨hc,hit⟩)
      | some g =>
        apply (offer_exact w hit a guards old thin).mp
        exact (CNF.eval_eq_true_iff ..).mpr fun d hd => (CNF.eval_eq_true_iff ..).mp stored d
          (learns.mpr (Or.inr (grants_spec.mpr ⟨c,hc,g,hit,hd⟩)))
    · rintro ⟨old,hn⟩
      refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun c hc => hn c (pending_spec.mp hc).1⟩
      intro d hd
      rcases learns.mp hd with localRow | gained
      · exact (CNF.eval_eq_true_iff ..).mp old d localRow
      · obtain ⟨c,hc,g,hit,hg⟩ := grants_spec.mp gained
        exact (CNF.eval_eq_true_iff ..).mp ((offer_exact w hit a guards old thin).mpr (hn c hc)) d hg
  · rfl

theorem round_exact {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (k : Nat)
    (a : Nat → Bool) (guards : ∀ r ∈ base,value r (seed n a) ≠ 2) :
    Models n base ((step (setup n base))^[k] ([],f)) a ↔
      ∀ c ∈ f,value (clause n base c) (seed n a) ≠ 2 := by
  induction k with
  | zero => simp [Models,CNF.eval_nil]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact w (round_shape _ _ k).1 a guards).trans ih

theorem close_refusal {n : Nat} {base : System} {f : CNF Nat} {c : Clause Nat}
    (pendingClause : c ∈ (close (setup n base) f).2) (ready : Split.ready base c = true) :
    ¬ ∃ q : CNF Nat,(∀ r ∈ q,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
      GuardedCoreProjection.Projects q (BinaryBankHull.names (Split.banks base c)) a ↔
        RelativeModels (PairMasks.Contract.core base ++ (close (setup n base) f).1) (Split.banks base c) a := by
  have thin : ∀ d ∈ PairMasks.Contract.core base ++ (close (setup n base) f).1,d.length ≤ 2 := by
    intro d hd
    rcases List.mem_append.mp hd with old | gained
    · exact PairMasks.Contract.core_width base d old
    · exact ((BinaryCoreSummary.catalog_spec _ _).mp ((round_shape (setup n base) f f.length).1.subset gained)).1
  intro yes
  obtain ⟨out,hit⟩ := (Relative.plan_iff_aux thin ready).mpr yes
  have none : offer (setup n base) (close (setup n base) f) c = none :=
    close_stuck (setup n base) f c pendingClause
  change offer (setup n base) (close (setup n base) f) c = some out at hit
  rw [none] at hit
  contradiction

def emit (n : Nat) (base : System) (s : State) : System :=
  base ++ s.1.map (PairMasks.Bucket.Sweep.row n) ++ s.2.map (clause n base)

def forms (n : Nat) (base : System) (f : CNF Nat) : System :=
  emit n base (close (setup n base) f)

theorem forms_width (n : Nat) (sys : System) (f : CNF Nat) :
    Width n (forms n (coordinates n (trace n sys)) f) := by
  let base := coordinates n (trace n sys)
  let s := close (setup n base) f
  intro r hr
  change r ∈ (base ++ s.1.map (PairMasks.Bucket.Sweep.row n)) ++ s.2.map (clause n base) at hr
  rcases List.mem_append.mp hr with common | todo
  · rcases List.mem_append.mp common with existing | compiled
    · exact PairMasks.coordinate_width n sys r existing
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp compiled
      exact PairMasks.Bucket.Sweep.row_width n d
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp todo
    have source := (round_shape (setup n base) f f.length).2.subset hc
    exact ModThreeDense.MixedMasks.forms_width n sys f _
      (List.mem_append_right _ (List.mem_map.mpr ⟨c,source,rfl⟩))

theorem forms_exact {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (a : Nat → Bool) :
    (∀ r ∈ forms n base f,value r (seed n a) ≠ 2) ↔
      ∀ r ∈ base ++ f.map (clause n base),value r (seed n a) ≠ 2 := by
  let s := close (setup n base) f
  have within (d : Clause Nat) (hd : d ∈ s.1) : d.length ≤ 2 ∧ ∀ l ∈ d,l.1 < n := by
    have h := (BinaryCoreSummary.catalog_spec _ _).mp ((round_shape (setup n base) f f.length).1.subset hd)
    exact ⟨h.1,fun l hl => List.mem_range.mp (h.2 l hl)⟩
  have stored : s.1.eval a = true ↔ ∀ d ∈ s.1,value (PairMasks.Bucket.Sweep.row n d) (seed n a) ≠ 2 := by
    rw [CNF.eval_eq_true_iff]
    exact forall₂_congr fun d hd => (PairMasks.Bucket.Sweep.row_exact (within d hd).2 (within d hd).1 a).symm
  simp only [forms,emit,List.append_assoc,List.forall_mem_append,List.forall_mem_map]
  apply and_congr_right
  intro guards
  change ((∀ d ∈ s.1,value (PairMasks.Bucket.Sweep.row n d) (seed n a) ≠ 2) ∧ _) ↔ _
  rw [← stored]
  exact round_exact w f f.length a guards

def finish (n : Nat) (base : System) (s : State) : Option Bool :=
  if s.2.isEmpty && base.all PairMasks.available then
    some (TwoSAT.solve (PairMasks.Contract.core base ++ s.1))
  else PairMasks.Contract.verdict n (emit n base s)

def firstPass (n : Nat) (base : System) (f : CNF Nat) : Option Bool :=
  finish n base (close (setup n base) f)

theorem closes_binary {n : Nat} {base : System} {f : CNF Nat}
    (thin : base.all PairMasks.available = true) (empty : (close (setup n base) f).2 = []) :
    firstPass n base f = some (TwoSAT.solve (PairMasks.Contract.core base ++ (close (setup n base) f).1)) := by
  simp only [firstPass,finish,empty,List.isEmpty_nil,thin,Bool.and_self,ite_true]

theorem firstPass_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : firstPass n (coordinates n (trace n sys)) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  let base := coordinates n (trace n sys)
  let s := close (setup n base) f
  let g := PairMasks.Contract.core base ++ s.1
  have w := PairMasks.coordinate_width n sys
  by_cases test : s.2.isEmpty && base.all PairMasks.available = true
  · obtain ⟨e,short⟩ := Bool.and_eq_true_iff.mp test
    have empty : s.2 = [] := List.isEmpty_iff.mp e
    have ans : TwoSAT.solve g = b := by
      have chosen := closes_binary short empty
      exact Option.some.inj (chosen.symm.trans hit)
    have narrow : ∀ d ∈ g,d.length ≤ 2 := by
      intro d hd
      rcases List.mem_append.mp hd with old | added
      · exact PairMasks.Contract.core_width base d old
      · exact ((BinaryCoreSummary.catalog_spec _ _).mp ((round_shape (setup n base) f f.length).1.subset added)).1
    rw [← ans,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right narrow]
    apply exists_congr
    intro a
    have core : (PairMasks.Contract.core base).eval a = true ↔ ∀ r ∈ base,value r (seed n a) ≠ 2 := by
      rw [PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff]
      exact forall₂_congr fun r hr => PairMasks.rowsFor_eval (w r hr) (List.all_eq_true.mp short r hr) a
    change g.eval a = true ↔ ∀ r ∈ base ++ f.map (clause n base),value r (seed n a) ≠ 2
    simp only [g,CNF.eval_append,Bool.and_eq_true,core,List.forall_mem_append,List.forall_mem_map]
    apply and_congr_right
    intro good
    have exactRun := round_exact w f f.length a good
    change Models n base s a ↔ _ at exactRun
    have noPending : ∀ c ∈ s.2,value (clause n base c) (seed n a) ≠ 2 := by simp [empty]
    simpa only [Models,and_iff_left noPending] using exactRun
  · have tried : PairMasks.Contract.verdict n (forms n base f) = some b := by
      change firstPass n base f = _ at hit
      simpa only [firstPass,finish,show ¬ ((close (setup n base) f).2.isEmpty &&
        base.all PairMasks.available) = true from test,Bool.false_eq_true,ite_false,forms] using hit
    exact (PairMasks.Contract.verdict_exact (forms_width n sys f) tried).trans
      (exists_congr (forms_exact w f))

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (firstPass n (coordinates n ps) f).orElse fun _ => Relative.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases fresh : firstPass n (coordinates n (trace n sys)) f with
  | none => exact Relative.verdict_exact (by simpa only [fresh,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [fresh,Option.orElse_some,Option.some.injEq] using hit
    subst b
    exact firstPass_exact fresh

def solve (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => verdict q.1.width ps q.2)
  else none

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : verdict q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (verdict_exact actual).trans
        (ModThreeDense.MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback
