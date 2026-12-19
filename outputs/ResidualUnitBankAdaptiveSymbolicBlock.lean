import ResidualUnitBankAdaptiveScopeWindowNative
import ResidualWidthThreeNative

/-! Eliminate a whole block before checking the width of its final projection.
Intermediate clauses are local data for a fixed number of contractions. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SymbolicBlock

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 1500000

abbrev Query := CNF Nat × Names
abbrev Offer := Names × CNF Nat

def fold (f : CNF Nat) (s : Names) : CNF Nat :=
  s.foldl (fun g v => WidthThreeProjection.candidate (g,v)) f

def compile (q : Query) : CNF Nat := fold q.1 (q.2.take 3)

theorem fold_exact (f : CNF Nat) (s : Names) (a : Nat → Bool) :
    (fold f s).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ s,b v = a v) ∧ f.eval b = true := by
  induction s generalizing f a with
  | nil =>
    change f.eval a = true ↔ _
    constructor
    · exact fun model => ⟨a,fun _ _ => rfl,model⟩
    · rintro ⟨b,agree,model⟩
      have same : b = a := funext (fun v => agree v (by simp))
      exact same ▸ model
  | cons v tail ih =>
    change (fold (WidthThreeProjection.candidate (f,v)) tail).eval a = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨b,out,works⟩
      obtain ⟨bit,model⟩ := (WidthThreeProjection.candidate_exact (f,v) b).mp works
      refine ⟨Function.update b v bit,?_,model⟩
      intro u off
      have apart : u ≠ v := fun eq => off (List.mem_cons.mpr (Or.inl eq))
      exact (Function.update_of_ne apart bit b).trans (out u (fun h => off (List.mem_cons_of_mem _ h)))
    · rintro ⟨b,out,model⟩
      let mid := Function.update b v (a v)
      have done : Function.update mid v (b v) = b := by
        funext u
        by_cases eq : u = v
        · subst u
          simp [mid]
        · simp [mid,Function.update_of_ne eq]
      refine ⟨mid,?_,(WidthThreeProjection.candidate_exact (f,v) mid).mpr ⟨b v,done.symm ▸ model⟩⟩
      intro u off
      by_cases eq : u = v
      · subst u
        simp [mid]
      · exact (Function.update_of_ne eq (a v) b).trans (out u (by simp [eq,off]))

theorem fold_scope (f : CNF Nat) (s : Names) {l : Literal Nat} (live : l ∈ (fold f s).flatten) :
    l ∈ f.flatten ∧ l.1 ∉ s := by
  induction s generalizing f with
  | nil => exact ⟨live,by simp⟩
  | cons v tail ih =>
    obtain ⟨prior,off⟩ := ih (WidthThreeProjection.candidate (f,v)) live
    obtain ⟨base,away⟩ := WidthThreeProjection.candidate_scope _ prior
    exact ⟨base,by simp [away,off]⟩

theorem fold_nodup {f : CNF Nat} {s : Names} (nonempty : s ≠ []) : (fold f s).Nodup := by
  induction s using List.reverseRecOn with
  | nil => contradiction
  | append_singleton s v _ =>
    rw [fold,List.foldl_append]
    exact WidthThreeProjection.candidate_nodup (fold f s,v)

theorem compile_agrees {q : Query} (small : q.2.length ≤ 3) : compile q = fold q.1 q.2 :=
  congrArg (fold q.1) (List.take_of_length_le small)

theorem compile_exact {q : Query} (small : q.2.length ≤ 3) (a : Nat → Bool) :
    (compile q).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ q.2,b v = a v) ∧ q.1.eval b = true := by
  rw [compile_agrees small,fold_exact]

theorem compile_scope {q : Query} (small : q.2.length ≤ 3) {v : Nat}
    (used : v ∈ (compile q).distinctVars) : v ∈ q.1.distinctVars ∧ v ∉ q.2 := by
  rw [compile_agrees small] at used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  obtain ⟨there,absent⟩ := fold_scope q.1 q.2 (List.mem_flatten.mpr ⟨r,hr,hl⟩)
  obtain ⟨t,ht,seen⟩ := List.mem_flatten.mp there
  exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨t,ht,b,seen⟩),absent⟩

def offer (f : CNF Nat) (s : Names) : Option Offer :=
  let out := compile (f,s)
  if NAE.SharedSelectors.widthCheck out then some (s,out) else none

def pick (f : CNF Nat) : Option Offer := (ScopeWindow.catalogue f).findSome? (offer f)

theorem pick_spec {f : CNF Nat} {a : Offer} (got : pick f = some a) :
    a.1 ≠ [] ∧ a.1.length ≤ 3 ∧ a.1.Nodup ∧ a.1 ⊆ f.distinctVars ∧
      a.2 = compile (f,a.1) ∧ (∀ r ∈ a.2,r.length ≤ 3) := by
  obtain ⟨pre,s,tail,eq,found,_⟩ := List.findSome?_eq_some_iff.mp got
  have listed : s ∈ ScopeWindow.catalogue f := by simp [eq]
  obtain ⟨positive,small,unique,visible⟩ := ScopeWindow.candidate_shape listed
  by_cases ok : NAE.SharedSelectors.widthCheck (compile (f,s)) = true
  · have same : (s,compile (f,s)) = a := by simpa [offer,ok] using found
    subst a
    exact ⟨positive,small,unique,visible,rfl,(ScopeProjection.width_iff _).mp ok⟩
  · simp [offer,ok] at found

def NoShortBlock (f : CNF Nat) : Prop :=
  ∀ s : Names,s ≠ [] → s.length ≤ 3 → s.Nodup → s ⊆ f.distinctVars →
    ∃ r ∈ compile (f,s),3 < r.length

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔ NoShortBlock f := by
  unfold pick
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro stopped s pos small unique visible
    have absent := stopped s (ScopeWindow.candidate_complete pos small unique visible)
    by_contra no
    have width (r : Clause Nat) (used : r ∈ compile (f,s)) : r.length ≤ 3 :=
      Nat.le_of_not_gt (fun big => no ⟨r,used,big⟩)
    have check := (ScopeProjection.width_iff _).mpr width
    simp [offer,check] at absent
  · intro no s hs
    obtain ⟨pos,small,unique,visible⟩ := ScopeWindow.candidate_shape hs
    obtain ⟨r,used,big⟩ := no s pos small unique visible
    by_cases ok : NAE.SharedSelectors.widthCheck (compile (f,s)) = true
    · exact ((Nat.not_le_of_lt big) ((ScopeProjection.width_iff _).mp ok r used)).elim
    · simp [offer,ok]

def step (f : CNF Nat) : CNF Nat :=
  let localResult := ScopeWindow.step f
  if localResult == f then (pick f).elim f Prod.snd else localResult.dedup

private theorem step_old {f : CNF Nat} (changed : ScopeWindow.step f ≠ f) :
    step f = (ScopeWindow.step f).dedup := by simp [step,changed]

private theorem step_pick {f : CNF Nat} {a : Offer} (same : ScopeWindow.step f = f) (yes : pick f = some a) :
    step f = a.2 := by simp [step,same,yes]

private theorem step_stays {f : CNF Nat} (same : ScopeWindow.step f = f) (no : pick f = none) :
    step f = f := by simp [step,same,no]

theorem step_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases changed : ScopeWindow.step f ≠ f
  · rw [step_old changed]
    exact (exists_congr (fun a => by rw [WidthThreeProjection.dedup_eval])).trans (ScopeWindow.step_sat width)
  · have same := not_not.mp changed
    cases hp : pick f with
    | none => rw [step_stays same hp]
    | some a =>
      obtain ⟨_,small,_,_,eq,_⟩ := pick_spec hp
      rw [step_pick same hp,eq]
      constructor
      · rintro ⟨base,model⟩
        obtain ⟨b,_,good⟩ := (compile_exact small base).mp model
        exact ⟨b,good⟩
      · rintro ⟨b,good⟩
        exact ⟨b,(compile_exact small b).mpr ⟨b,fun _ _ => rfl,good⟩⟩

theorem step_names (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  by_cases changed : ScopeWindow.step f ≠ f
  · rw [step_old changed] at hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    exact ScopeWindow.step_names f (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,hl⟩))
  · have same := not_not.mp changed
    cases hp : pick f with
    | none => rwa [step_stays same hp] at hv
    | some a =>
      obtain ⟨_,small,_,_,eq,_⟩ := pick_spec hp
      rw [step_pick same hp,eq] at hv
      exact (compile_scope small hv).1

theorem step_shape {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    step f = f ∨ ((step f).Nodup ∧ ∀ r ∈ step f,r.length ≤ 3) := by
  by_cases changed : ScopeWindow.step f ≠ f
  · rw [step_old changed]
    exact Or.inr ⟨List.nodup_dedup _,fun r hr => ScopeWindow.step_width width r (List.mem_dedup.mp hr)⟩
  · have same := not_not.mp changed
    cases hp : pick f with
    | none => exact Or.inl (step_stays same hp)
    | some a =>
      obtain ⟨pos,small,_,_,eq,short⟩ := pick_spec hp
      rw [step_pick same hp]
      refine Or.inr ⟨?_,short⟩
      rw [eq,compile_agrees small]
      exact fold_nodup pos

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ step f,r.length ≤ 3 := by
  rcases step_shape width with eq | h
  · rw [eq]; exact width
  · exact h.2

private theorem decreases_from_absent {f : CNF Nat} {v : Nat}
    (old : v ∈ f.distinctVars) (gone : v ∉ (step f).distinctVars) :
    (step f).numVars < f.numVars := by
  have original : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mp old)
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · exact fun u hu => List.mem_toFinset.mpr (CNF.mem_distinctVars.mp
      (step_names f (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp hu))))
  · intro eq
    exact gone (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp (eq.symm ▸ original)))

theorem step_changes_decrease {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (changed : step f ≠ f) : (step f).numVars < f.numVars := by
  by_cases earlier : ScopeWindow.step f ≠ f
  · have cut := ScopeWindow.step_changes_decrease width earlier
    have keeps : (step f).vars.toFinset ⊆ (ScopeWindow.step f).vars.toFinset := by
      intro v hv
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
      have used : r ∈ (ScopeWindow.step f).dedup := step_old earlier ▸ hr
      exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp used,b,hl⟩)
    exact (Finset.card_le_card keeps).trans_lt cut
  · have same := not_not.mp earlier
    cases hp : pick f with
    | none => exact (changed (step_stays same hp)).elim
    | some a =>
      obtain ⟨pos,small,_,visible,eq,_⟩ := pick_spec hp
      obtain ⟨v,here⟩ := List.exists_mem_of_ne_nil _ pos
      apply decreases_from_absent (visible here)
      intro live
      rw [step_pick same hp,eq] at live
      exact (compile_scope small live).2 here

theorem step_fixed_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    step f = f ↔ ScopeWindow.NoWindow f ∧ NoShortBlock f := by
  constructor
  · intro stays
    have earlier : ScopeWindow.step f = f := by
      by_contra wrong
      have shrunk := ScopeWindow.step_changes_decrease width wrong
      have same : (ScopeWindow.step f).dedup = f := (step_old wrong).symm.trans stays
      have incl : f.vars.toFinset ⊆ (ScopeWindow.step f).vars.toFinset := by
        intro v hv
        obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
        exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp (same.symm ▸ hr),b,hl⟩)
      exact (Nat.not_le_of_lt shrunk) (Finset.card_le_card incl)
    refine ⟨((ScopeWindow.step_fixed_iff width).mp earlier).2,(pick_none_iff f).mp ?_⟩
    cases h : pick f with
    | none => rfl
    | some a =>
      obtain ⟨pos,small,_,visible,eq,_⟩ := pick_spec h
      obtain ⟨v,here⟩ := List.exists_mem_of_ne_nil _ pos
      have where_ := step_pick earlier h
      rw [stays,eq] at where_
      exact ((compile_scope small (where_ ▸ visible here)).2 here).elim
  · rintro ⟨noWindow,noShort⟩
    exact step_stays ((ScopeWindow.step_fixed_iff width).mpr
      ⟨ScopeWindow.no_window_scope_core width noWindow,noWindow⟩) ((pick_none_iff f).mpr noShort)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SymbolicBlock
