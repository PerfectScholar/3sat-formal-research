import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinaryNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard

open SignedSharing (Form)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1600000

def units (ns : List Nat) (word : List Bool) : CNF Nat :=
  (ns.zip word).map fun l => [l]

theorem units_width (ns : List Nat) (word : List Bool) :
    ∀ r ∈ units ns word, r.length ≤ 2 := by
  intro r used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  exact Nat.succ_le_succ (Nat.zero_le 1)

theorem units_exact (a : Nat → Bool) {ns : List Nat} {word : List Bool}
    (full : word.length = ns.length) : (units ns word).eval a = true ↔ word = ns.map a := by
  induction ns generalizing word with
  | nil =>
    have empty : word = [] := List.length_eq_zero_iff.mp full
    subst word
    simp [units,CNF.eval_nil]
  | cons x rest ih =>
    cases word with
    | nil => simp at full
    | cons b later =>
      change CNF.eval a ([(x,b)] :: units rest later) = true ↔ b :: later = a x :: rest.map a
      rw [CNF.eval_cons,Bool.and_eq_true,ih (Nat.succ.inj full),List.cons.injEq]
      simp only [Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,Bool.or_false,
        Cslib.Logic.PL.Literal.eval,beq_iff_eq]
      exact and_congr eq_comm Iff.rfl

def viable (base : CNF Nat) (ns : List Nat) (word : List Bool) : Bool :=
  TwoSAT.solve (base ++ units ns word)

theorem viable_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : List Nat} {word : List Bool} (full : word.length = ns.length) :
    viable base ns word = true ↔ ∃ a : Nat → Bool, base.eval a = true ∧ word = ns.map a := by
  unfold viable
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have small : ∀ r ∈ base ++ units ns word,r.length ≤ 2 := by
    intro r used
    exact (List.mem_append.mp used).elim (width r) (units_width ns word r)
  rw [and_iff_right small]
  unfold CNF.Satisfiable
  exact exists_congr fun a => by rw [CNF.eval_append,Bool.and_eq_true,units_exact a full]

def schedule (width : Nat) (base : CNF Nat) (ns : List Nat) : List (List Bool × Bool) :=
  (casesAt width ns).map fun word => (word,viable base ns word)

def callCount (plan : List (List Bool × Bool)) : Nat := (plan.filter Prod.snd).length

theorem callCount_exact (width : Nat) (base : CNF Nat) (ns : List Nat) :
    callCount (schedule width base ns) = ((casesAt width ns).filter (viable base ns)).length := by
  rw [callCount,schedule,List.filter_map,List.length_map]
  rfl

theorem callCount_mono {width : Nat} {ns : List Nat} {strong weak : CNF Nat}
    (fit : ns.length ≤ width) (first : ∀ r ∈ strong,r.length ≤ 2) (second : ∀ r ∈ weak,r.length ≤ 2)
    (entails : ∀ a : Nat → Bool, strong.eval a = true → weak.eval a = true) :
    callCount (schedule width strong ns) ≤ callCount (schedule width weak ns) := by
  let ws := casesAt width ns
  have subset (w : List Bool) (used : w ∈ ws) (yes : viable strong ns w = true) :
      viable weak ns w = true := by
    change w ∈ casesAt width ns at used
    rw [casesAt_exact fit,words_exact] at used
    obtain ⟨a,model,agree⟩ := (viable_exact first used).mp yes
    exact (viable_exact second used).mpr ⟨a,entails a model,agree⟩
  have same : (ws.filter (viable weak ns)).filter (viable strong ns) = ws.filter (viable strong ns) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro w used
    by_cases yes : viable strong ns w = true
    · simp [yes,subset w used yes]
    · have no : viable strong ns w = false := Bool.eq_false_iff.mpr yes
      simp [no]
  rw [callCount_exact,callCount_exact]
  change (ws.filter (viable strong ns)).length ≤ (ws.filter (viable weak ns)).length
  rw [← same]
  exact List.length_filter_le ..

def probe (cap : Nat) (q : Query) (ns : List Nat) (entry : List Bool × Bool) : Binary.Reading :=
  (entry.1,if entry.2 then Dominance.solve cap (conditioned q ns entry.1) else some true)

def run (cap : Nat) (q : Query) (ns : List Nat) (plan : List (List Bool × Bool)) : Option (CNF Nat) :=
  Binary.summarize ns (plan.map (probe cap q ns))

def compilePiece (width cap : Nat) (base : CNF Nat) (pins : Ports.Ends) (ks : List Nat)
    (f : Form) : Option (CNF Nat) :=
  let ns := LocalScope.scope ks f
  if ns.length ≤ width then run cap (f,pins) ns (schedule width base ns) else none

section
attribute [local irreducible] conditioned Binary.summarize LocalScope.scope casesAt Dominance.solve viable

theorem compilePiece_spec {width cap : Nat} {base : CNF Nat} {pins : Ports.Ends} {ks : List Nat}
    {f : Form} {g : CNF Nat} (smallBase : ∀ r ∈ base,r.length ≤ 2)
    (hit : compilePiece width cap base pins ks f = some g) :
    (∀ r ∈ g,r.length ≤ width) ∧ ∀ a : Nat → Bool, base.eval a = true → (g.eval a = true ↔
      Pinned (conditioned (f,pins) (LocalScope.scope ks f) ((LocalScope.scope ks f).map a))) := by
  let ns := LocalScope.scope ks f
  let ask := fun w => if viable base ns w then Dominance.solve cap (conditioned (f,pins) ns w) else some true
  change (if ns.length ≤ width then run cap (f,pins) ns (schedule width base ns) else none) = some g at hit
  split at hit
  · rename_i fit
    unfold run schedule at hit
    rw [List.map_map] at hit
    change Binary.summarize ns ((casesAt width ns).map fun w => (w,ask w)) = some g at hit
    have sound (a : Nat → Bool) (b : Bool) (value : ask (ns.map a) = some b) :
        b = true ↔ (viable base ns (ns.map a) = true → Pinned (conditioned (f,pins) ns (ns.map a))) := by
      by_cases allowed : viable base ns (ns.map a) = true
      · have decide := Dominance.solve_sound (show Dominance.solve cap (conditioned (f,pins) ns (ns.map a)) = some b
          from by simpa only [ask,ite_eq_left allowed] using value)
        exact decide.trans ⟨fun h _ => h,fun h => h allowed⟩
      · have eq : b = true := (Option.some.inj (by simpa only [ask,ite_eq_right allowed] using value)).symm
        exact ⟨fun _ accepted => (allowed accepted).elim,fun _ => eq⟩
    obtain ⟨bound,meaning⟩ := Binary.summarize_spec fit hit sound
    refine ⟨fun r used => (bound r used).trans fit,fun a h => (meaning a).trans ?_⟩
    have allowed : viable base ns (ns.map a) = true :=
      (viable_exact smallBase (List.length_map a)).mpr ⟨a,h,rfl⟩
    exact ⟨fun proof => proof allowed,fun v _ => v⟩
  · cases hit

theorem compilePiece_total {width cap : Nat} {base : CNF Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    (fit : (LocalScope.scope ks f).length ≤ width)
    (done : ∀ w ∈ casesAt width (LocalScope.scope ks f), viable base (LocalScope.scope ks f) w = true →
      ∃ b, Dominance.solve cap (conditioned (f,pins) (LocalScope.scope ks f) w) = some b) :
    ∃ g, compilePiece width cap base pins ks f = some g := by
  let ns := LocalScope.scope ks f
  let tab := (schedule width base ns).map (probe cap (f,pins) ns)
  change ∃ g, (if ns.length ≤ width then Binary.summarize ns tab else none) = some g
  have ready : tab.all (fun r => r.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro r used
    obtain ⟨entry,queued,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,inWords,rfl⟩ := List.mem_map.mp queued
    unfold probe
    by_cases keep : viable base ns w = true
    · obtain ⟨b,found⟩ := done w inWords keep
      simp only [ite_eq_left keep]
      exact congrArg Option.isSome found
    · simp only [ite_eq_right keep,Option.isSome_some]
  rw [ite_eq_left fit]
  unfold Binary.summarize
  rw [ite_eq_left ready]
  exact ⟨_,rfl⟩

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.PatternGuard
