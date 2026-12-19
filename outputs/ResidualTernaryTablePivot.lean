import ResidualTernaryTableNative
import ResidualJointPhaseSweep
import ResidualJointPivotResources

/-! Budgeted exact ternary projection on all active ordered pairs at a fixed support cap. -/
namespace CanonicalResidual.TernaryTablePivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input localRows outsideRows)
open JointPhaseSelection (Ends)

def project (k : Nat) (p : Input) : Option (CNF Nat) :=
  (TernaryTable.checked k (JointPivot.pool p)).elim none fun g =>
    if g.length ≤ (localRows p).length then some (outsideRows p ++ g) else none

theorem project_spec {k : Nat} {p : Input} {out : CNF Nat} (found : project k p = some out) :
    ∃ g, TernaryTable.checked k (JointPivot.pool p) = some g ∧
      g.length ≤ (localRows p).length ∧ out = outsideRows p ++ g := by
  cases h : TernaryTable.checked k (JointPivot.pool p) with
  | none => simp [project,h] at found
  | some g =>
    by_cases fits : g.length ≤ (localRows p).length
    · exact ⟨g,rfl,fits,by simpa [project,h,fits] using found.symm⟩
    · simp [project,h,fits] at found

theorem project_exact {k : Nat} {p : Input} {out : CNF Nat} (found : project k p = some out)
    (a : Nat → Bool) : out.eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨g,h,_,rfl⟩ := project_spec found
  have same : (outsideRows p ++ g).eval a = true ↔ (PairProjection.project p).eval a = true := by
    simp only [PairProjection.project,CNF.eval_append,Bool.and_eq_true,
      TernaryTable.checked_exact h,JointPivot.pool_eval]
  exact same.trans (PairProjection.project_exact p a)

theorem project_rows {k : Nat} {p : Input} {out : CNF Nat} (found : project k p = some out) :
    out.length ≤ p.1.length := by
  obtain ⟨g,_,budget,rfl⟩ := project_spec found
  have partition := (List.filter_append_perm (PairProjection.touches p.2) p.1).length_eq
  change (localRows p ++ outsideRows p).length = p.1.length at partition
  rw [List.length_append] at partition ⊢
  omega

theorem project_literals {k : Nat} {p : Input} {out : CNF Nat} (found : project k p = some out)
    {l : Literal Nat} (inOutput : l ∈ out.flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  obtain ⟨g,h,_,rfl⟩ := project_spec found
  obtain ⟨r,here,hl⟩ := List.mem_flatten.mp inOutput
  rcases List.mem_append.mp here with old | fresh
  · exact JointPivot.emitted_literals p [] (by simp)
      (List.mem_flatten.mpr ⟨r,List.mem_append_left _ old,hl⟩)
  · have source := (TernaryTable.checked_rows h fresh).2.2 l hl
    obtain ⟨f,hf,hit⟩ := JointPhaseHull.vocabulary_spec.mp source
    exact JointPivot.pool_literals p hf hit

theorem project_names {k : Nat} {p : Input} {out : CNF Nat} (found : project k p = some out)
    {v : Nat} (seen : v ∈ out.vars) : v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨r,hr,b,entry⟩ := CNF.mem_vars.mp seen
  obtain ⟨source,left,right⟩ := project_literals found (List.mem_flatten.mpr ⟨r,hr,entry⟩)
  obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp source
  exact ⟨CNF.mem_vars.mpr ⟨s,hs,b,hit⟩,left,right⟩

theorem project_row_subperm {k : Nat} {p : Input} {out seed : CNF Nat}
    (found : project k p = some out) (ancestry : ∀ r ∈ p.1, r.Subperm seed.flatten) :
    ∀ r ∈ out, r.Subperm seed.flatten := by
  obtain ⟨g,h,_,rfl⟩ := project_spec found
  intro r hr
  rcases List.mem_append.mp hr with old | fresh
  · exact ancestry r (List.mem_filter.mp old).1
  · apply (TernaryTable.checked_rows h fresh).1.subperm
    intro l hl
    have source := (project_literals found (List.mem_flatten.mpr ⟨r,hr,hl⟩)).1
    obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp source
    exact (ancestry s hs).subset hit

def acceptsPair (k : Nat) (p : Input) : Bool :=
  (p.2.1 != p.2.2) && (project k p).isSome

def pickPair (k : Nat) (f : CNF Nat) : Option Ends :=
  (TwoTerminal.endpointPairs f.distinctVars).find? fun ends => acceptsPair k (f,ends)

def next (k : Nat) (f : CNF Nat) : CNF Nat :=
  (pickPair k f).elim f fun ends => (project k (f,ends)).getD f

theorem picked {k : Nat} {f : CNF Nat} {e : Ends} (found : pickPair k f = some e) :
    e.1 ∈ f.vars ∧ e.2 ∈ f.vars ∧ e.1 ≠ e.2 ∧ ∃ out, project k (f,e) = some out := by
  have tested := List.find?_some (p := fun p => acceptsPair k (f,p)) found
  have covered := List.mem_of_find?_eq_some found
  obtain ⟨x,y⟩ := e
  have names : x ∈ f.vars ∧ y ∈ f.vars := by
    simpa [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars] using covered
  have good : x ≠ y ∧ (project k (f,(x,y))).isSome = true := by
    simpa [acceptsPair,Bool.and_eq_true] using tested
  exact ⟨names.1,names.2,good.1,Option.isSome_iff_exists.mp good.2⟩

theorem pickPair_progress {k : Nat} {f out : CNF Nat} {e : Ends} (a : e.1 ∈ f.vars)
    (b : e.2 ∈ f.vars) (apart : e.1 ≠ e.2) (works : project k (f,e) = some out) :
    ∃ chosen, pickPair k f = some chosen := by
  have hx := CNF.mem_distinctVars.mpr a
  have hy := CNF.mem_distinctVars.mpr b
  have offered : e ∈ TwoTerminal.endpointPairs f.distinctVars :=
    List.mem_flatMap.mpr ⟨e.1,hx,List.mem_map.mpr ⟨e.2,hy,rfl⟩⟩
  have yes : acceptsPair k (f,e) = true := by simp [acceptsPair,apart,works]
  cases h : pickPair k f with
  | some chosen => exact ⟨chosen,rfl⟩
  | none => exact (List.find?_eq_none.mp h e offered yes).elim

theorem next_decreases {k : Nat} {f : CNF Nat} {e : Ends} (found : pickPair k f = some e) :
    (next k f).vars.toFinset.card + 2 ≤ f.vars.toFinset.card := by
  obtain ⟨a,b,apart,out,ho⟩ := picked found
  have result : next k f = out := by simp [next,found,ho]
  let old := f.vars.toFinset
  let surviving := (old.erase e.1).erase e.2
  have sub : out.vars.toFinset ⊆ surviving := by
    intro v hv
    obtain ⟨here,left,right⟩ := project_names ho (List.mem_toFinset.mp hv)
    exact Finset.mem_erase.mpr ⟨right,Finset.mem_erase.mpr ⟨left,List.mem_toFinset.mpr here⟩⟩
  have before : e.1 ∈ old := List.mem_toFinset.mpr a
  have after : e.2 ∈ old.erase e.1 := Finset.mem_erase.mpr ⟨Ne.symm apart,List.mem_toFinset.mpr b⟩
  have c1 := Finset.card_erase_add_one before
  have c2 := Finset.card_erase_add_one after
  have count := Finset.card_le_card sub
  change out.vars.toFinset.card ≤ ((old.erase e.1).erase e.2).card at count
  rw [result]
  change out.vars.toFinset.card + 2 ≤ old.card
  omega

theorem next_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (next k f).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∈ (next k f).vars, b v = a v) ∧ f.eval b = true := by
  cases found : pickPair k f with
  | none =>
    simp only [next,found,Option.elim_none]
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,
      fun ⟨_,same,model⟩ => (CNF.eval_congr same).symm.trans model⟩
  | some e =>
    obtain ⟨_,_,_,out,ho⟩ := picked found
    have result : next k f = out := by simp [next,found,ho]
    rw [result]
    constructor
    · intro model
      obtain ⟨b,agree,bModel⟩ := (project_exact ho a).mp model
      exact ⟨b,fun v hv => agree v (project_names ho hv).2.1 (project_names ho hv).2.2,bModel⟩
    · rintro ⟨b,agree,bModel⟩
      exact (CNF.eval_congr agree).symm.trans ((project_exact ho b).mpr ⟨b,fun _ _ _ => rfl,bModel⟩)

theorem next_resources (k : Nat) (f : CNF Nat) :
    (next k f).length ≤ f.length ∧ (next k f).vars ⊆ f.vars ∧
      ∀ seed : CNF Nat, (∀ r ∈ f, r.Subperm seed.flatten) → ∀ r ∈ next k f, r.Subperm seed.flatten := by
  cases found : pickPair k f with
  | none =>
    simp only [next,found,Option.elim_none]
    exact ⟨le_rfl,fun _ h => h,fun _ h => h⟩
  | some e =>
    obtain ⟨_,_,_,out,ho⟩ := picked found
    have result : next k f = out := by simp [next,found,ho]
    rw [result]
    exact ⟨project_rows ho,fun _ h => (project_names ho h).1,fun _ h => project_row_subperm ho h⟩

private abbrev encEnds := encPair encNat encNat
private abbrev encInput := PairProjection.encInput
private abbrev encRow := BatchBinary.encRow

set_option maxHeartbeats 1000000 in
theorem project_poly (k : Nat) :
    ComputableInPolyTime (project k) encInput (encOption encCNF) := by
  let prior := fst encInput encCNF
  let g := snd encInput encCNF
  let size := length_list encRow
  have budget := unary_le' (size.comp g) (size.comp (PairProjection.localRows_poly.comp prior))
  have output := listAppend' (PairProjection.outsideRows_poly.comp prior) g
  have select : ComputableInPolyTime (fun p : Input × CNF Nat =>
        if p.2.length ≤ (localRows p.1).length then some (outsideRows p.1 ++ p.2) else none)
      (encPair encInput encCNF) (encOption encCNF) := by
    apply (budget.ite ((optionSome encCNF).comp output) (const none)).of_enc_eq
    intro p
    simp only [Function.comp_apply,decide_eq_true_eq]
  exact optionElimWithInput (body := fun p g =>
      if g.length ≤ (localRows p).length then some (outsideRows p ++ g) else none)
    ((TernaryTable.checked_poly k).comp JointPivot.pool_poly) (const none) select

theorem pickPair_poly (k : Nat) :
    ComputableInPolyTime (pickPair k) encCNF (encOption encEnds) := by
  let e := snd encCNF encEnds
  have test : ComputableInPolyTime (acceptsPair k) encInput encBool :=
    bool_and' (bool_not.comp (beq e.fst' e.snd')) (optionIsSome (project_poly k))
  exact findWithInput (test := fun f p => acceptsPair k (f,p))
    (TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) test

theorem next_poly (k : Nat) : ComputableInPolyTime (next k) encCNF encCNF := by
  have applyPair : ComputableInPolyTime (fun p : Input => (project k p).getD p.1) encInput encCNF :=
    optionGetDWithInput (project_poly k) (fst encCNF encEnds)
  exact optionElimWithInput (body := fun f e => (project k (f,e)).getD f)
    (pickPair_poly k) id' applyPair

end CanonicalResidual.TernaryTablePivot

#print axioms CanonicalResidual.TernaryTablePivot.project_exact
#print axioms CanonicalResidual.TernaryTablePivot.next_exact
#print axioms CanonicalResidual.TernaryTablePivot.next_decreases
#print axioms CanonicalResidual.TernaryTablePivot.next_poly
