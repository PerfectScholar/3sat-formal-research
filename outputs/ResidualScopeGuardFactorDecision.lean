import ResidualScopeGuardFactor

/-! Test each witness of a remaining wide clause against the same binary frame. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardFactor

open Cslib.Logic.PL Cslib.Complexity
open GuardComponents (Block Query accepts splitComponents)

def short (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def frame (f : CNF Nat) : CNF Nat := f.filter short

def rest (f : CNF Nat) : CNF Nat := f.filter fun r => !(short r)

def pin (b : CNF Nat) (l : Literal Nat) : Bool := TwoSAT.solve ([l] :: b)

def tryWide (b : CNF Nat) (r : Clause Nat) : Bool := r.any (pin b)

def finish (f : CNF Nat) : Option Bool :=
  if (rest f).isEmpty then some (TwoSAT.solve (frame f))
  else if (rest f).tail.isEmpty then some (tryWide (frame f) ((rest f).getD 0 []))
  else none

private theorem frame_width (f : CNF Nat) : ∀ r ∈ frame f, r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

private theorem pin_exact {b : CNF Nat} (width : ∀ r ∈ b, (r : Clause Nat).length ≤ 2) (l : Literal Nat) :
    pin b l = true ↔ ∃ a : Nat → Bool, b.eval a = true ∧ a l.1 = l.2 := by
  have short : ∀ r ∈ [l] :: b, (r : Clause Nat).length ≤ 2 := by
    intro r present
    rcases List.mem_cons.mp present with rfl | used
    · simp
    · exact width r used
  unfold pin
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right short]
  simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_cons,Literal.eval,and_comm]

theorem tryWide_exact {b : CNF Nat} (width : ∀ r ∈ b, (r : Clause Nat).length ≤ 2) (r : Clause Nat) :
    tryWide b r = true ↔ ∃ a, b.eval a = true ∧ r.eval a = true := by
  rw [tryWide,List.any_eq_true]
  constructor
  · rintro ⟨l,used,pass⟩
    obtain ⟨a,base,hit⟩ := (pin_exact width l).mp pass
    exact ⟨a,base,(Clause.eval_eq_true_iff ..).mpr ⟨l,used,hit⟩⟩
  · rintro ⟨a,base,hit⟩
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp hit
    exact ⟨l,used,(pin_exact width l).mpr ⟨a,base,yes⟩⟩

theorem finish_ready {f : CNF Nat} (bound : (rest f).length ≤ 1) : (finish f).isSome = true := by
  cases h : rest f with
  | nil => simp [finish,h]
  | cons a tail =>
    have empty : tail = [] := by cases tail <;> simp_all
    simp [finish,h,empty]

theorem finish_exact {f : CNF Nat} {b : Bool} (got : finish f = some b) :
    b = true ↔ f.Satisfiable := by
  have separated (a : Nat → Bool) : f.eval a = true ↔ (frame f).eval a = true ∧ (rest f).eval a = true :=
    PairProjection.eval_filter_split f short a
  cases h : rest f with
  | nil =>
    have eq : TwoSAT.solve (frame f) = b := by simpa [finish,h] using got
    rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (frame_width f)]
    exact exists_congr (fun a => by simpa [h] using (separated a).symm)
  | cons r tail =>
    cases tail with
    | nil =>
      have eq : tryWide (frame f) r = b := by simpa [finish,h] using got
      rw [← eq,tryWide_exact (frame_width f)]
      exact exists_congr (fun a => by simpa [h,CNF.eval_cons] using (separated a).symm)
    | cons c tail => simp [finish,h] at got

def visibleBlocks (f : CNF Nat) : List Block := splitComponents (f.map fun r => ([],r))

def slice (b : Block) : CNF Nat := b.map Prod.snd

private theorem source_row {f : CNF Nat} {b : Block} {r : GuardComponents.Row}
    (used : b ∈ visibleBlocks f) (inside : r ∈ b) : r.1 = [] ∧ r.2 ∈ f := by
  have merged := List.mem_flatten.mpr ⟨b,used,inside⟩
  obtain ⟨c,listed,rfl⟩ := List.mem_map.mp ((GuardComponents.components_cover (f.map fun r => ([],r))).mem_iff.mp merged)
  exact ⟨rfl,listed⟩

theorem visible_sat_iff (f : CNF Nat) : f.Satisfiable ↔ ∀ b ∈ visibleBlocks f, (slice b).Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩ b used
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun c found => ?_)⟩
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp found
    exact (CNF.eval_eq_true_iff ..).mp yes _ (source_row used seen).2
  · intro all
    let x : Nat → Bool := fun _ => false
    have models : ∀ b ∈ visibleBlocks f, ∃ a, accepts b x a := by
      intro b used
      obtain ⟨a,yes⟩ := all b used
      exact ⟨a,fun r found => Or.inr ((CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem found))⟩
    obtain ⟨a,joined⟩ :=
      (GuardComponents.glue_exteriors (visibleBlocks f) x (GuardComponents.components_separate _)).mpr models
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun c used => ?_)⟩
    have look : (([],c) : GuardComponents.Row) ∈ (visibleBlocks f).flatten :=
      (GuardComponents.components_cover (f.map fun r => ([],r))).mem_iff.mpr (List.mem_map_of_mem used)
    obtain ⟨b,found,kept⟩ := List.mem_flatten.mp look
    exact (joined b found _ kept).resolve_left (by simp)

def collect (rs : List (Option Bool)) : Option Bool :=
  if rs.any (· == some false) then some false else
  if rs.all (· == some true) then some true else none

def finishSeparable (f : CNF Nat) : Option Bool :=
  collect ((visibleBlocks f).map (fun b => finish (slice b)))

theorem finishSeparable_exact {f : CNF Nat} {b : Bool} (got : finishSeparable f = some b) :
    b = true ↔ f.Satisfiable := by
  let rs := (visibleBlocks f).map fun c => finish (slice c)
  by_cases no : rs.any (· == some false) = true
  · have bit : false = b := by simpa [finishSeparable,collect,rs,no] using got
    obtain ⟨o,listed,bad⟩ := List.any_eq_true.mp no
    obtain ⟨c,used,rfl⟩ := List.mem_map.mp listed
    have missing : ¬ f.Satisfiable := by
      intro yes
      exact Bool.false_ne_true ((finish_exact (beq_iff_eq.mp bad)).mpr ((visible_sat_iff f).mp yes c used))
    simp [← bit,missing]
  · by_cases yes : rs.all (· == some true) = true
    · have bit : true = b := by simpa [finishSeparable,collect,rs,no,yes] using got
      have model : f.Satisfiable := (visible_sat_iff f).mpr fun c used =>
        (finish_exact (beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem used)))).mp rfl
      simp [← bit,model]
    · simp [finishSeparable,collect,rs,no,yes] at got

theorem finishSeparable_covered {f : CNF Nat}
    (bound : ∀ b ∈ visibleBlocks f, (rest (slice b)).length ≤ 1) : (finishSeparable f).isSome = true := by
  let rs := (visibleBlocks f).map fun b => finish (slice b)
  by_cases known : rs.any (· == some false) = true
  · simp [finishSeparable,collect,rs,known]
  · have all : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro r listed
      obtain ⟨b,used,rfl⟩ := List.mem_map.mp listed
      have hit := finish_ready (bound b used)
      cases h : finish (slice b) with
      | none => simp [h] at hit
      | some bit =>
        cases bit with
        | false =>
          exact (known (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem used,by simp [h]⟩)).elim
        | true => simp
    simp [finishSeparable,collect,rs,known,all]

def attempt (q : Query) : Option Bool := (compile q).bind finishSeparable

def run (q : Query) : Option Bool := (attempt q).orElse (fun _ => GuardKnockout.run q)

theorem attempt_exact {q : Query} {b : Bool} (got : attempt q = some b) :
    b = true ↔ q.1.Satisfiable := by
  obtain ⟨f,compiled,solved⟩ := Option.bind_eq_some_iff.mp got
  exact (finishSeparable_exact solved).trans (compile_sat compiled)

theorem run_exact {q : Query} {b : Bool} (got : run q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases h : attempt q with
  | none => exact GuardKnockout.run_exact (by simpa [run,h] using got)
  | some first =>
    have eq : first = b := by simpa [run,h] using got
    exact attempt_exact (eq ▸ h)

end CanonicalResidual.PinSummary.ExteriorScope.GuardFactor
