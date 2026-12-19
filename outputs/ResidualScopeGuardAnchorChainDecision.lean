import ResidualScopeGuardAnchorChain

/-! Validate the chain against the binary frame, then decide its binary slices. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain

open Cslib.Logic.PL Cslib.Complexity
open GuardComponents (Query)
open GuardFactor (short frame)

abbrev Trial := CNF Nat × Clause Nat
abbrev ScopedTrial := Query × Clause Nat

def hit (names : List Nat) (r : Clause Nat) : Bool := r.any fun l => names.contains l.1

def covers (p : Trial) : Bool := p.1.all fun r => short r ||
  (decide (r.length ≤ 3) && hit (p.2.map Prod.fst) r)

def admits (p : Trial) : Bool := covers p && JointPivot.implies (frame p.1,links p.2)

def remainder (pins : Clause Nat) (f : CNF Nat) : CNF Nat :=
  (f.filter (fun r => !(r.any pins.contains))).map (List.filter (fun l => !(pins.map Prod.fst).contains l.1))

def condition (p : Trial) : CNF Nat := (p.2.map fun l => [l]) ++ remainder p.2 p.1

def solveCut (p : Trial) (k : Nat) : Bool := TwoSAT.solve (condition (p.1,phase p.2 k))

def solve (p : Trial) : Option Bool :=
  if admits p then some ((cuts p.2).any (solveCut p)) else none

def attempt (p : ScopedTrial) : Option Bool := (GuardFactor.compile p.1).bind fun f => solve (f,p.2)

def run (p : ScopedTrial) : Option Bool := (attempt p).orElse (fun _ => GuardWitnessCover.run p.1)

theorem phase_names (chain : Clause Nat) (k : Nat) : (phase chain k).map Prod.fst = chain.map Prod.fst := by
  simp only [phase,List.map_append,List.map_map]
  change (chain.take k).map Prod.fst ++ (chain.drop k).map Prod.fst = _
  rw [← List.map_append,List.take_append_drop]

theorem admits_exact (p : Trial) : admits p = true ↔
    (∀ r ∈ p.1, r.length ≤ 2 ∨ r.length ≤ 3 ∧ ∃ l ∈ r, l.1 ∈ p.2.map Prod.fst) ∧
      (∀ a, (frame p.1).eval a = true → (links p.2).eval a = true) := by
  have width : ∀ r ∈ frame p.1, r.length ≤ 2 :=
    fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
  simp [admits,covers,short,hit,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    JointPivot.implies_spec _ _ width]

private theorem pin_sets_name {pins : Clause Nat} {a : Nat → Bool} (fit : Fits pins a) {l : Lit}
    (litGood : l.eval a = true) (present : l.1 ∈ pins.map Prod.fst) : l ∈ pins := by
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp present
  have left := beq_iff_eq.mp litGood
  have right := beq_iff_eq.mp (fit m hm)
  change a l.1 = l.2 at left
  change a m.1 = m.2 at right
  exact (Prod.ext eq (right.symm.trans ((congrArg a eq).trans left)) : m = l) ▸ hm

private theorem filter_model {pins : Clause Nat} {f : CNF Nat} {a : Nat → Bool} (fit : Fits pins a) :
    (remainder pins f).eval a = true ↔ f.eval a = true := by
  constructor
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases known : r.any pins.contains with
    | true =>
      obtain ⟨l,hl,hPin⟩ := List.any_eq_true.mp known
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,beq_iff_eq.mp (fit l (List.contains_iff_mem.mp hPin))⟩
    | false =>
      have survives : r ∈ f.filter (fun r => !(r.any pins.contains)) :=
        List.mem_filter.mpr ⟨hr,by simp [known]⟩
      have kept := (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem survives)
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp kept
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,value⟩
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨used,kept⟩ := List.mem_filter.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
    have away : l.1 ∉ pins.map Prod.fst := by
      intro name
      have inPins := pin_sets_name fit (beq_iff_eq.mpr value) name
      have drop : r.any pins.contains = true := List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr inPins⟩
      change !(r.any pins.contains) = true at kept
      rw [drop] at kept
      contradiction
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [away]⟩,value⟩

theorem condition_exact (f : CNF Nat) (pins : Clause Nat) (a : Nat → Bool) :
    (condition (f,pins)).eval a = true ↔ Fits pins a ∧ f.eval a = true := by
  have allPins : (CNF.eval a (pins.map fun l => [l]) = true) ↔ Fits pins a := by
    simp [CNF.eval_map_eq_true_iff,Fits,Clause.eval_cons,Clause.eval_nil]
  simp only [condition,CNF.eval_append,Bool.and_eq_true,allPins]
  exact and_congr_right fun fit => filter_model fit

theorem condition_binary {p : Trial} (ok : admits p = true) (k : Nat) :
    ∀ r ∈ condition (p.1,phase p.2 k), r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with unit | rest
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    simp
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp rest
    rcases ((admits_exact p).mp ok).1 c (List.mem_filter.mp hc).1 with short_ | ⟨three,l,hl,found⟩
    · exact (List.length_filter_le ..).trans short_
    · have smaller : (c.filter (fun l => !((phase p.2 k).map Prod.fst).contains l.1)).length < c.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨l,hl,by simp [phase_names,found]⟩
      change (c.filter (fun l => !((phase p.2 k).map Prod.fst).contains l.1)).length ≤ 2
      omega

theorem solveCut_exact {p : Trial} (ok : admits p = true) (k : Nat) :
    solveCut p k = true ↔ ∃ a, Fits (phase p.2 k) a ∧ p.1.eval a = true := by
  unfold solveCut
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (condition_binary ok k)]
  exact exists_congr (condition_exact p.1 (phase p.2 k))

theorem solve_exact {p : Trial} {b : Bool} (got : solve p = some b) : b = true ↔ p.1.Satisfiable := by
  cases ok : admits p with
  | false => simp [solve,ok] at got
  | true =>
    have bit : (cuts p.2).any (solveCut p) = b := by simpa [solve,ok] using got
    rw [← bit,List.any_eq_true]
    constructor
    · rintro ⟨k,_,good⟩
      obtain ⟨a,_,model⟩ := (solveCut_exact ok k).mp good
      exact ⟨a,model⟩
    · rintro ⟨a,model⟩
      have core : (frame p.1).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
      have chain := ((admits_exact p).mp ok).2 a core
      obtain ⟨k,hk,fit⟩ := retaining_phase p.2 a chain
      exact ⟨k,hk,(solveCut_exact ok k).mpr ⟨a,fit,model⟩⟩

theorem solve_ready (p : Trial) : (solve p).isSome = admits p := by
  cases good : admits p <;> simp [solve,good]

theorem attempt_exact {p : ScopedTrial} {b : Bool} (got : attempt p = some b) :
    b = true ↔ p.1.1.Satisfiable := by
  obtain ⟨f,compiled,decided⟩ := Option.bind_eq_some_iff.mp got
  exact (solve_exact decided).trans (GuardFactor.compile_sat compiled)

theorem run_exact {p : ScopedTrial} {b : Bool} (got : run p = some b) : b = true ↔ p.1.1.Satisfiable := by
  cases h : attempt p with
  | none => exact GuardWitnessCover.run_exact (by simpa [run,h] using got)
  | some first =>
    have eq : first = b := by simpa [run,h] using got
    exact attempt_exact (eq ▸ h)

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain
