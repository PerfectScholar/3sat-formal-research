import ResidualFourChoiceCofactorLearningNative

/-! Cache the source part of each signed cofactor. Only the learned binary
    bank changes when the same signed key is tested again. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback

open Cslib.Logic.PL Cslib.Complexity

abbrev Thin (g : CNF Nat) := ∀ c ∈ g, c.length ≤ 2
abbrev Entry := Key × (CNF Nat × Bool)
abbrev Stock := List Entry

def seed (f : CNF Nat) (p : Key) : Entry :=
  let s := LocalBinary.start (cofactor f p)
  (p,s.1,s.2.isEmpty)

def prepare (f : CNF Nat) : Stock := (keys f).map (seed f)

def claims (bank : Stock) : CNF Nat := bank.map fun e => denial e.1

def trim (rows : CNF Nat) : CNF Nat :=
  rows.filter fun c => (c.length ≤ 1) || !(c.any fun l => rows.contains [l])

theorem trim_exact (rows : CNF Nat) (a : Nat → Bool) :
    (trim rows).eval a = true ↔ rows.eval a = true := by
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    by_cases implied : (c.any fun l => rows.contains [l]) = true
    · obtain ⟨l,inside,unit⟩ := List.any_eq_true.mp implied
      have unitKept : [l] ∈ trim rows :=
        List.mem_filter.mpr ⟨List.contains_iff_mem.mp unit,by simp⟩
      have signal := (CNF.eval_eq_true_iff ..).mp model _ unitKept
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inside,by simpa using signal⟩
    · have kept : c ∈ trim rows :=
        List.mem_filter.mpr ⟨used,Bool.or_eq_true_iff.mpr (.inr (by
          rw [Bool.eq_false_of_not_eq_true implied]
          rfl))⟩
      exact (CNF.eval_eq_true_iff ..).mp model _ kept
  · intro model
    exact (CNF.eval_eq_true_iff ..).mpr fun c used =>
      (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp used).1

def denials (bank : Stock) : CNF Nat := trim (claims bank)

theorem denial_thin (bank : Stock) : Thin (denials bank) := by
  intro c used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  unfold denial
  split <;> simp

private theorem restricted_thin {g : CNF Nat} (thin : Thin g) (l : Literal Nat) :
    Thin (g.restrict l.1 l.2) := by
  intro r used
  obtain ⟨prior,inG,_,rfl⟩ := CNF.mem_restrict.mp used
  exact (List.length_filter_le _ _).trans (thin _ inG)

theorem cofactor_thin {g : CNF Nat} (thin : Thin g) (p : Key) : Thin (cofactor g p) := by
  by_cases ok : literalCompatible p.1 p.2 = true
  · simpa only [cofactor,ite_eq_left ok] using restricted_thin (restricted_thin thin p.1) p.2
  · simp [cofactor,ok,Thin]

theorem cofactor_append (f g : CNF Nat) {p : Key}
    (ok : literalCompatible p.1 p.2 = true) :
    cofactor (f ++ g) p = cofactor f p ++ cofactor g p := by
  simp [cofactor,ok,CNF.restrict]

theorem source_width {f g : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) (thin : Thin g) :
    ∀ c ∈ f ++ g, c.length ≤ 3 :=
  fun c used => (List.mem_append.mp used).elim (width c) (fun second => (thin c second).trans (by decide))

def reply (e : Entry) (rows : CNF Nat) : Option Bool :=
  if TwoSAT.solve (e.2.1 ++ cofactor rows e.1) then
    if e.2.2 then some true else none
  else some false

theorem seed_reply (f g : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (thin : Thin g)
    (p : Key) (ok : literalCompatible p.1 p.2 = true) :
    reply (seed f p) g = binary (cofactor (f ++ g) p) := by
  have after := cofactor_width (source_width width thin) p
  rw [binary,ite_eq_left ((widthCheck_exact _).mpr after),inspect,cofactor_append f g ok]
  have passes (r : Clause Nat) (used : r ∈ cofactor g p) : LocalBinary.isBinary r = true :=
    decide_eq_true (cofactor_thin thin p r used)
  have keeps : (cofactor g p).filter LocalBinary.isBinary = cofactor g p :=
    List.filter_eq_self.mpr passes
  have drops : (cofactor g p).filter (fun r => !LocalBinary.isBinary r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r used
    simp [passes r used]
  simp [reply,seed,LocalBinary.start,List.filter_append,keeps,drops]

theorem key_compatible {f : CNF Nat} {p : Key} (present : p ∈ keys f) :
    literalCompatible p.1 p.2 = true := by
  have shape := (keys_member f p).mp present |>.2.2
  by_cases same : p.1.1 = p.2.1
  · have eq : p.1 = p.2 := by simp [canonical,same] at shape; exact shape
    simp [eq,literalCompatible]
  · simp [literalCompatible,same]

theorem prepared_reply {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3)
    {e : Entry} (present : e ∈ prepare f) (rows : CNF Nat) (thin : Thin rows) :
    reply e rows = binary (cofactor (f ++ rows) e.1) := by
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp present
  exact seed_reply f rows width thin p (key_compatible used)

def step (stock bank : Stock) : Stock :=
  let rows := denials bank
  if TwoSAT.solve rows then
    stock.filter fun e => bank.contains e || reply e rows == some false
  else stock

theorem step_on_contradiction (stock bank : Stock) (no : TwoSAT.solve (denials bank) = false) :
    step stock bank = stock := by simp [step,no]

theorem step_sublist (stock bank : Stock) : (step stock bank).Sublist stock := by
  by_cases yes : TwoSAT.solve (denials bank) = true
  · simpa only [step,ite_eq_left yes] using (List.filter_sublist :
      (stock.filter fun e => bank.contains e || reply e (denials bank) == some false).Sublist stock)
  · simpa [step,yes] using List.Sublist.refl stock

theorem step_retains {stock bank : Stock} (current : bank.Sublist stock) :
    bank.Sublist (step stock bank) := by
  by_cases yes : TwoSAT.solve (denials bank) = true
  · rw [step,ite_eq_left yes]
    apply List.sublist_filter_iff.mpr
    exact ⟨bank,current,(List.filter_eq_self.mpr (fun _ used =>
      Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used)))).symm⟩
  · simpa [step,yes] using current

def tick (stock : Stock) (q : Stock × Bool) : Stock × Bool :=
  if q.2 then q else
    let next := step stock q.1
    (next,next.length == q.1.length)

def trace (stock : Stock) (k : Nat) : Stock × Bool := (tick stock)^[k] ([],false)

def rounds (stock : Stock) (k : Nat) : Stock := (step stock)^[k] []

def close (stock : Stock) : Stock := (trace stock stock.length).1

private theorem tick_state {stock : Stock} {q : Stock × Bool} (sub : q.1.Sublist stock)
    (frozen : q.2 = true → step stock q.1 = q.1) :
    (tick stock q).1 = step stock q.1 ∧
    (tick stock q).1.Sublist stock ∧
    ((tick stock q).2 = true → step stock (tick stock q).1 = (tick stock q).1) := by
  cases flag : q.2 with
  | true => simpa [tick,flag,frozen flag] using sub
  | false =>
      simp only [tick,flag,Bool.false_eq_true,↓reduceIte,beq_iff_eq,true_and]
      refine ⟨step_sublist ..,fun same => ?_⟩
      have equal := (step_retains sub).eq_of_length same.symm
      rw [← equal]
      exact equal.symm

theorem trace_invariant (stock : Stock) (k : Nat) :
    (trace stock k).1 = rounds stock k ∧
      (trace stock k).1.Sublist stock ∧
      ((trace stock k).2 = true → step stock (trace stock k).1 = (trace stock k).1) := by
  induction k with
  | zero => simp [trace,rounds,List.nil_sublist]
  | succ k ih =>
      rw [trace,Function.iterate_succ_apply']
      obtain ⟨eq,sub,rest⟩ := tick_state ih.2.1 ih.2.2
      refine ⟨?_,sub,rest⟩
      change (tick stock (trace stock k)).1 = rounds stock (k+1)
      rw [eq,ih.1]
      simp only [rounds,Function.iterate_succ_apply']

theorem rounds_sublist (stock : Stock) (k : Nat) : (rounds stock k).Sublist stock :=
  (trace_invariant stock k).1 ▸ (trace_invariant stock k).2.1

theorem close_fixed (stock : Stock) : step stock (close stock) = close stock := by
  have reaches (fuel : Nat) (old : Stock) (sub : old.Sublist stock)
      (room : stock.length ≤ old.length+fuel) :
      step stock ((step stock)^[fuel] old) = ((step stock)^[fuel] old) := by
    induction fuel generalizing old with
    | zero =>
        have kept := step_retains sub
        have cap := (step_sublist stock old).length_le
        have increases := kept.length_le
        exact (kept.eq_of_length (by omega)).symm
    | succ k ih =>
        by_cases fixed : step stock old = old
        · rwa [Function.iterate_fixed fixed]
        · have kept := step_retains sub
          have grows := Nat.lt_of_le_of_ne kept.length_le (fun eq => fixed (kept.eq_of_length eq).symm)
          rw [Function.iterate_succ_apply]
          exact ih _ (step_sublist ..) (by omega)
  rw [close,(trace_invariant _ _).1]
  exact reaches stock.length [] (List.nil_sublist _) (by simp)

theorem rounds_sound {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) {a : Nat → Bool}
    (model : f.eval a = true) (k : Nat) : (denials (rounds (prepare f) k)).eval a = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
      let prior := rounds (prepare f) k
      have current : (f ++ denials prior).eval a = true := by
        simp [CNF.eval_append,model,ih,prior]
      rw [rounds,Function.iterate_succ_apply']
      apply (trim_exact ..).mpr
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      obtain ⟨e,kept,rfl⟩ := List.mem_map.mp used
      have live : TwoSAT.solve (denials prior) = true :=
        (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨denial_thin _,a,ih⟩)
      change e ∈ step (prepare f) prior at kept
      rw [step,ite_eq_left live] at kept
      obtain ⟨atSource,reason⟩ := List.mem_filter.mp kept
      rcases Bool.or_eq_true_iff.mp reason with earlier | new
      · have previous := (trim_exact (claims prior) a).mp ih
        exact (CNF.eval_eq_true_iff ..).mp previous _
          (List.mem_map_of_mem (List.contains_iff_mem.mp earlier))
      · have ran : reply e (denials prior) = some false := beq_iff_eq.mp new
        rw [prepared_reply width atSource _ (denial_thin prior)] at ran
        apply (denial_exact e.1 a).mpr
        intro fits
        exact Bool.false_ne_true ((binary_exact _ _ ran).mpr
          ⟨cofactor_width (source_width width (denial_thin prior)) e.1,
            (cofactor_exact ..).mpr ⟨a,current,fits⟩⟩)

theorem augmented_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (k : Nat)
    (a : Nat → Bool) :
    (f ++ denials (rounds (prepare f) k)).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  exact ⟨And.left,fun model => ⟨model,rounds_sound width model k⟩⟩

def answer (f : CNF Nat) (stock bank : Stock) : Option Bool :=
  let rows := denials bank
  match binary (f ++ rows) with
  | some b => some b
  | none => if stock.any (fun e => reply e rows == some true) then some true else none

theorem answer_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (k : Nat) {b : Bool}
    (hit : answer f (prepare f) (rounds (prepare f) k) = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  let rows := denials (rounds (prepare f) k)
  have thin : Thin rows := denial_thin _
  have same : (f ++ rows).Satisfiable ↔ f.Satisfiable := exists_congr (augmented_exact f width k)
  cases direct : binary (f ++ rows) with
  | some a =>
      have eq : a = b := by simpa [answer,rows,direct] using hit
      exact (binary_exact _ _ (eq ▸ direct)).trans
        ((and_iff_right (source_width width thin)).trans (same.trans (and_iff_right width).symm))
  | none =>
      by_cases any : (prepare f).any (fun e => reply e rows == some true) = true
      · have eq : true = b := by simpa [answer,rows,direct,any] using hit
        obtain ⟨e,used,yes⟩ := List.any_eq_true.mp any
        have found : reply e rows = some true := beq_iff_eq.mp yes
        rw [prepared_reply width used rows thin] at found
        obtain ⟨a,model,_⟩ := (cofactor_exact ..).mp ((binary_exact _ _ found).mp rfl).2
        exact ⟨fun _ => ⟨width,same.mp ⟨a,model⟩⟩,fun _ => eq.symm⟩
      · simp [answer,rows,direct,any] at hit

def fast (f : CNF Nat) : Option Bool :=
  if widthCheck f then
    let stock := prepare f
    answer f stock (close stock)
  else some false

theorem fast_exact : Correct fast := by
  intro f b hit
  by_cases yes : widthCheck f = true
  · have width := (widthCheck_exact f).mp yes
    exact answer_exact f width (prepare f).length (by
      simpa only [fast,yes,↓reduceIte,close,(trace_invariant _ _).1] using hit)
  · have eq : false = b := by simpa [fast,yes] using hit
    exact iff_of_false (eq ▸ Bool.false_ne_true) (fun member => yes ((widthCheck_exact f).mpr member.1))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback
