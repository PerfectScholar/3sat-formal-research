import ResidualScopeGuardMatchingQuotientBarrier

/-! Verify that the recognizer reaches the canonical matching on actual #445 images. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL
open GuardAnchorChoice (node background block)
open GuardAnchorSelector (Pair prepare fromFormula free table)

private theorem aliases_perm {a b : List Pair} (same : a.Perm b) : (aliases a).Perm (aliases b) :=
  List.Perm.flatMap_right _ same

theorem compile_perm {a b : List Pair} (same : a.Perm b) (nd : Valid b) (rows : List (List Nat)) :
    compile (a,rows) = compile (b,rows) := by
  have records := aliases_perm same
  have first : Valid a := (records.map Prod.fst).nodup_iff.mpr nd
  have read (v : Nat) : lookup (aliases a) v = lookup (aliases b) v := by
    cases x : lookup (aliases a) v with
    | none =>
      cases y : lookup (aliases b) v with
      | none => rfl
      | some l =>
        have known := lookup_mem first (records.mem_iff.mpr (lookup_sound y))
        simp [x] at known
    | some l => exact (lookup_mem nd (records.mem_iff.mp (lookup_sound x))).symm
  unfold compile
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [raw]
  exact List.map_congr_left fun v _ => read v

private theorem in_layer {f : CNF Nat} {i j : Nat} (hi : i ∈ f.distinctVars) (hj : j ∈ f.distinctVars)
    (different : i ≠ j) (s : Bool) : node i s ∈ (GuardAnchorChoice.encode f).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  by_cases early : i < j
  · let r : Clause Nat := [(node i s,false),(node j false,true)]
    have local_ : r ∈ block i j := by cases s <;> simp [r,block,early]
    have inner : r ∈ background f.distinctVars := List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,local_⟩⟩
    exact ⟨r,List.mem_append_left _ inner,false,by simp [r]⟩
  · have before : j < i := by omega
    let r : Clause Nat := [(node j false,false),(node i s,true)]
    have local_ : r ∈ block j i := by cases s <;> simp [r,block,before]
    have inner : r ∈ background f.distinctVars := List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr ⟨i,hi,local_⟩⟩
    exact ⟨r,List.mem_append_left _ inner,true,by simp [r]⟩

private theorem not_fixed (ns : List Nat) (i : Nat) : ¬ GuardAnchorPolarity.Fixed (background ns) i := by
  rintro ⟨v,known⟩
  have on : (background ns).eval (fun _ => true) = true :=
    (GuardAnchorChoice.background_exact ..).mpr (fun _ _ _ _ _ _ _ _ => rfl)
  have off : (background ns).eval (fun _ => false) = true :=
    (GuardAnchorChoice.background_exact ..).mpr (fun _ _ _ _ _ _ _ eq => (Bool.false_ne_true eq).elim)
  exact Bool.false_ne_true ((known _ off).trans (known _ on).symm)

private theorem ordered_same (i : Nat) (s t : Bool) (different : s ≠ t) :
    ordered (node i s,node i t) = (node i false,node i true) := by
  cases s <;> cases t <;> simp_all [ordered,node]

set_option maxHeartbeats 750000 in
theorem recognized_pairs {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3)
    (partner : ∀ v ∈ f.distinctVars, ∃ w ∈ f.distinctVars, v ≠ w) :
    (forbidden (fromFormula (GuardAnchorChoice.encode f)).2).Perm (twins f.distinctVars) := by
  let p : GuardAnchorPolarity.Input := (GuardFactor.frame (GuardAnchorChoice.encode f),(GuardAnchorChoice.encode f).distinctVars)
  let q : GuardAnchorPolarity.Input := (p.1,free p)
  have frames : p.1 = background f.distinctVars := GuardAnchorChoice.exact_frame width
  have widthFrame : ∀ r ∈ p.1, r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have uniq : (twins f.distinctVars).Nodup := (CNF.nodup_distinctVars _).map fun _ _ eq =>
    (GuardAnchorChoice.node_injective (congrArg Prod.fst eq)).1
  change (forbidden (table q)).Perm (twins f.distinctVars)
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) uniq).mpr
  intro pair
  simp only [List.mem_dedup]
  constructor
  · intro found
    obtain ⟨⟨⟨a,b⟩,m⟩,entry,rfl⟩ := List.mem_map.mp found
    obtain ⟨on,absent⟩ := List.mem_filter.mp entry
    obtain ⟨left,right,value⟩ := GuardAnchorSelector.table_mem.mp on
    obtain ⟨i,hi,s,eqL⟩ := GuardAnchorSelector.names_of_encoding (List.mem_filter.mp left).1
    obtain ⟨j,hj,t,eqR⟩ := GuardAnchorSelector.names_of_encoding (List.mem_filter.mp right).1
    change m = GuardAnchorSelector.tag p.1 a b at value
    have no : m = none := by
      cases m with
      | none => rfl
      | some bit =>
        change (!(Option.isSome (some bit))) = true at absent
        exact (Bool.false_ne_true absent).elim
    change a = node i s at eqL
    change b = node j t at eqR
    rw [no,eqL,eqR,frames,GuardAnchorSelector.tag_for_tokens hi hj s t] at value
    have conflict : i = j ∧ s ≠ t := by
      by_contra disagree
      simp [disagree] at value
    obtain ⟨rfl,different⟩ := conflict
    change ordered (a,b) ∈ twins f.distinctVars
    rw [eqL,eqR,ordered_same i s t different]
    exact List.mem_map_of_mem hi
  · intro found
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp found
    obtain ⟨j,hj,different⟩ := partner i hi
    have unforced (s : Bool) : node i s ∈ free p :=
      (GuardAnchorSelector.free_mem widthFrame).mpr ⟨in_layer hi hj different s,frames.symm ▸ not_fixed _ _⟩
    have value : GuardAnchorSelector.tag p.1 (node i false) (node i true) = none := by
      rw [frames,GuardAnchorSelector.tag_for_tokens hi hi]
      simp
    have entry : ((node i false,node i true),none) ∈ table q :=
      GuardAnchorSelector.table_mem.mpr ⟨unforced false,unforced true,value.symm⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨entry,rfl⟩,ordered_same _ _ _ Bool.false_ne_true⟩

private theorem same_obligations {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) :
    GuardAnchorSelector.obligations (GuardAnchorChoice.encode f) = f.map tokenNames := by
  have drop : (background f.distinctVars).filter (fun r => !GuardFactor.short r) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    have row := List.mem_filter.mp used
    simp [GuardFactor.short,GuardAnchorChoice.background_short _ _ row.1] at row
  have retain : (f.map (List.map GuardAnchorChoice.token)).filter (fun r => !GuardFactor.short r) =
      f.map (List.map GuardAnchorChoice.token) := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    simp [GuardFactor.short,width c hc]
  simp only [GuardAnchorSelector.obligations,GuardFactor.rest,GuardAnchorChoice.encode,List.filter_append,drop,retain,List.nil_append]
  simp [List.map_map,Function.comp_def,GuardAnchorChoice.token,tokenNames]

theorem encoded_recovery {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    reduce (fromFormula (GuardAnchorChoice.encode f),GuardAnchorSelector.obligations (GuardAnchorChoice.encode f)) =
      some (f.map (List.map carry)) := by
  have rows : ∀ r ∈ f, r.length = 3 := fun r hr => (width r hr).1
  have partners : ∀ v ∈ f.distinctVars, ∃ w ∈ f.distinctVars, v ≠ w := by
    intro v hv
    obtain ⟨r,hr,b,_⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    obtain ⟨a,b,c,rfl,ab,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (width r hr)
    have named (l : GuardAnchorChain.Lit) (hl : l ∈ [a,b,c]) : l.1 ∈ f.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨[a,b,c],hr,l.2,hl⟩)
    by_cases h : v = a.1
    · exact ⟨b.1,named _ (by simp),h.symm ▸ ab⟩
    · exact ⟨a.1,named _ (by simp),h⟩
  have pairs := recognized_pairs rows partners
  have unshared := twins_valid (CNF.nodup_distinctVars f)
  have tested : valid (forbidden (fromFormula (GuardAnchorChoice.encode f)).2) = true :=
    (valid_exact _).mpr (((aliases_perm pairs).map Prod.fst).nodup_iff.mpr unshared)
  have graph := (onlyPairs_exact _).mpr (GuardAnchorSelector.encoded_pair_only rows)
  rw [reduce,plan]
  simp only [graph,tested,Bool.true_and,ite_true,Option.map_some,same_obligations rows]
  rw [compile_perm pairs unshared]
  exact congrArg some (recovers_source fun r hr => (width r hr).2)

theorem encoded_no_binary {f : CNF Nat} (width : f.IsExactThreeDistinct) (live : f ≠ []) :
    solveFormula (GuardAnchorChoice.encode f) = none := by
  unfold solveFormula solve
  rw [encoded_recovery width,Option.bind_some,← recovers_source fun r hr => (width r hr).2]
  exact exact_three_survives width live

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
