import ResidualSemanticSupportSignedFlood
import ResidualHornPairSaturationNative

/-! Wide rows descend from the input, while the short rows are drawn from its alphabet. -/
namespace CanonicalResidual.SemanticSupport.SignedSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def wideRows (f : CNF Nat) : CNF Nat := f.filter (fun r => decide (2 < r.length))

def smallRows (f : CNF Nat) : CNF Nat := f.filter (fun r => decide (r.length ≤ 2))

theorem wide_sublist {f g : CNF Nat} (sub : f.Sublist g) : (wideRows f).length ≤ (wideRows g).length :=
  (sub.filter _).length_le

theorem wide_map (f : CNF Nat) (transform : Clause Nat → Clause Nat)
    (h : ∀ r, (transform r).length ≤ r.length) :
    (wideRows (f.map transform)).length ≤ (wideRows f).length := by
  unfold wideRows
  rw [List.filter_map,List.length_map,← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro r _ accepted
  exact decide_eq_true ((of_decide_eq_true accepted).trans_le (h r))

private theorem wide_restrict (f : CNF Nat) (v : Nat) (b : Bool) :
    (wideRows (f.restrict v b)).length ≤ (wideRows f).length := by
  unfold CNF.restrict
  exact (wide_map _ _ (fun _ => List.length_filter_le ..)).trans (wide_sublist List.filter_sublist)

private theorem wide_restrictList (f : CNF Nat) (pins : Clause Nat) :
    (wideRows (f.restrictList pins)).length ≤ (wideRows f).length := by
  induction pins generalizing f with
  | nil => exact le_rfl
  | cons l ls ih => exact (ih (f.restrict l.1 l.2)).trans (wide_restrict f l.1 l.2)

private theorem wide_commit (f : CNF Nat) (q : List ForcedFlood.Plan) :
    (wideRows (FloodClosure.commit f q)).length ≤ (wideRows f).length := by
  unfold FloodClosure.commit
  dsimp only
  split
  · simp [wideRows]
  · exact (wide_restrictList _ _).trans (wide_sublist List.filter_sublist)

private theorem wide_advance (k : Nat) (f : CNF Nat) :
    (wideRows (FloodClosure.advance k f)).length ≤ (wideRows f).length := by
  unfold FloodClosure.advance
  split
  · simp [wideRows]
  · exact wide_commit _ _

private theorem rows_commit (f : CNF Nat) (q : List ForcedFlood.Plan) (nonempty : f ≠ []) :
    (FloodClosure.commit f q).length ≤ f.length := by
  unfold FloodClosure.commit
  dsimp only
  split
  · exact List.length_pos_iff.mpr nonempty
  · exact (CNF.length_restrictList_le ..).trans (List.filter_sublist (l := f)).length_le

private theorem rows_advance (k : Nat) (f : CNF Nat) : (FloodClosure.advance k f).length ≤ f.length := by
  cases f with
  | nil => rfl
  | cons r rs =>
    unfold FloodClosure.advance
    split
    · simp
    · exact rows_commit _ _ (by simp)

theorem unary_size (k : Nat) (f : CNF Nat) :
    (FloodClosure.saturate k f).vars ⊆ f.vars ∧
      (wideRows (FloodClosure.saturate k f)).length ≤ (wideRows f).length ∧
      (FloodClosure.saturate k f).length ≤ f.length := by
  unfold FloodClosure.saturate
  generalize f.numVars+1 = n
  induction n with
  | zero => exact ⟨List.Subset.refl _,le_rfl,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun _ h => ih.1 (FloodClosure.advance_vars k _ h),
      (wide_advance k _).trans ih.2.1,(rows_advance k _).trans ih.2.2⟩

private theorem guards_small (ps : List SignedFlood.Profile) :
    wideRows (ForcedFlood.guards (ps.map SignedFlood.asPlan)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have real : r ∈ SignedFlood.summary q := used
  obtain ⟨phase,_,rfl⟩ := List.mem_map.mp real
  simp [TwoTerminal.forbidden]

private theorem wide_frame (k : Nat) (f : CNF Nat) :
    (wideRows (SignedFlood.framed k f)).length ≤ (wideRows f).length := by
  let qs := SignedFlood.planList k f
  let g := ForcedFlood.guards qs
  let out := TwoTerminal.outsideRows f (ForcedFlood.regions g.distinctVars qs).flatten
  change (wideRows (out ++ g)).length ≤ (wideRows f).length
  have partition : wideRows (out ++ g) = wideRows out ++ wideRows g := List.filter_append out g
  rw [partition,show wideRows g = [] from guards_small (SignedFlood.packets k f),List.append_nil]
  exact wide_sublist List.filter_sublist

theorem wide_quotient (f : CNF Nat) (es : List ParityReach.Edge) :
    (wideRows (HornPair.quotientWith f es)).length ≤ (wideRows f).length := by
  let transform (r : Clause Nat) := r.map (SignedPropagationSubstitution.rename (HornPair.assignmentAt f es))
  have sub : (HornPair.quotientWith f es).Sublist (f.map transform) := List.filter_sublist
  exact (wide_sublist sub).trans (wide_map _ _ (by simp [transform]))

theorem binary_names (k : Nat) (f : CNF Nat) : (SignedFlood.prepare k f).vars ⊆ f.vars :=
  fun _ h => SignedFlood.framed_names k f (HornPair.quotientWith_names _ _ (HornPair.clean_names _ h))

theorem binary_wide (k : Nat) (f : CNF Nat) :
    (wideRows (SignedFlood.prepare k f)).length ≤ (wideRows f).length := by
  unfold SignedFlood.prepare HornPair.clean
  exact (wide_map _ _ (fun r => (List.dedup_sublist r).length_le)).trans
    ((wide_quotient _ _).trans (wide_frame k f))

theorem dedup_names (f : CNF Nat) : (CNF.vars f.dedup) ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,used⟩

theorem vars_bound {f g : CNF Nat} (sub : g.vars ⊆ f.vars) : g.numVars ≤ f.numVars :=
  Finset.card_le_card (fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)))

private def alphabet (f : CNF Nat) : Clause Nat := f.distinctVars.flatMap (fun v => [(v,false),(v,true)])

private theorem alphabet_length (f : CNF Nat) : (alphabet f).length = 2 * f.numVars := by
  simp [alphabet,List.length_flatMap,List.map_const',CNF.length_distinctVars,Nat.mul_comm]

private theorem mem_alphabet {f : CNF Nat} {l : Literal Nat} (hv : l.1 ∈ f.vars) : l ∈ alphabet f := by
  obtain ⟨v,b⟩ := l
  apply List.mem_flatMap.mpr
  exact ⟨v,CNF.mem_distinctVars.mpr hv,by cases b <;> simp⟩

private def shortUniverse (f : CNF Nat) : CNF Nat :=
  let ls := alphabet f
  [[]] ++ ls.map (fun l => [l]) ++ ls.flatMap (fun a => ls.map (fun b => [a,b]))

def rowBudget (f : CNF Nat) : Nat := (wideRows f).length + (1 + 2*f.numVars + (2*f.numVars)^2)

private theorem shortUniverse_length (f : CNF Nat) :
    (shortUniverse f).length = 1 + 2*f.numVars + (2*f.numVars)^2 := by
  simp [shortUniverse,List.length_flatMap,List.map_const',alphabet_length,pow_two]
  omega

theorem canonical_rows {f g : CNF Nat} (sub : g.vars ⊆ f.vars)
    (wide : (wideRows g).length ≤ (wideRows f).length) (distinct : g.Nodup) :
    g.length ≤ rowBudget f := by
  have shortSub : (smallRows g).toFinset ⊆ (shortUniverse f).toFinset := by
    intro r hr
    apply List.mem_toFinset.mpr
    have used := List.mem_filter.mp (List.mem_toFinset.mp hr)
    have lit (l : Literal Nat) (hl : l ∈ r) : l ∈ alphabet f :=
      mem_alphabet (sub (CNF.mem_vars.mpr ⟨r,used.1,l.2,by simpa using hl⟩))
    have width : r.length ≤ 2 := of_decide_eq_true used.2
    cases r with
    | nil => simp [shortUniverse]
    | cons x rs =>
      have xIn := lit x List.mem_cons_self
      cases rs with
      | nil =>
        unfold shortUniverse
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem xIn))
      | cons y more =>
        have yIn := lit y (by simp)
        have cap : more.length + 1 + 1 ≤ 2 := width
        have empty : more = [] := List.length_eq_zero_iff.mp (by omega)
        subst more
        unfold shortUniverse
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,xIn,List.mem_map_of_mem yIn⟩)
  have shortUnique : (smallRows g).Nodup := distinct.filter _
  have shortCount : (smallRows g).length ≤ (shortUniverse f).length := by
    rw [← List.toFinset_card_of_nodup shortUnique]
    exact (Finset.card_le_card shortSub).trans (List.toFinset_card_le _)
  have partition : (wideRows g).length + (smallRows g).length = g.length := by
    have same : (fun r : Clause Nat => !decide (2 < r.length)) = (fun r => decide (r.length ≤ 2)) := by
      funext r
      by_cases large : 2 < r.length
      · have no : ¬ r.length ≤ 2 := by omega
        simp [large,no]
      · have yes : r.length ≤ 2 := by omega
        simp [large,yes]
    have p := (List.filter_append_perm (fun r : Clause Nat => decide (2 < r.length)) g).length_eq
    simpa [wideRows,smallRows,List.length_append,same] using p
  rw [← partition]
  exact Nat.add_le_add wide (shortCount.trans_eq (shortUniverse_length f))

end CanonicalResidual.SemanticSupport.SignedSaturation
