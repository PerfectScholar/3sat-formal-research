import ResidualScopeGuardMiddleCut

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut

open Cslib.Logic.PL

def sweep (ps : List Anchors) (f : CNF Nat) : CNF Nat := ps.foldl add f

theorem sweep_sublist (ps : List Anchors) (f : CNF Nat) : f.Sublist (sweep ps f) := by
  induction ps generalizing f with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    have grows : f.Sublist (add f p) := by
      unfold add
      split
      · exact List.Sublist.refl _
      · exact (List.Sublist.refl _).cons _
    exact grows.trans (ih (add f p))

private theorem added_rows (ps : List Anchors) (f : CNF Nat) :
    ∃ found : CNF Nat, sweep ps f = found ++ f ∧ found.Nodup ∧ found ⊆ ps.map ban ∧
      (∀ r ∈ found, r ∉ f) := by
  induction ps generalizing f with
  | nil => exact ⟨[],rfl,by simp,by simp,by simp⟩
  | cons q qs ih =>
    simp only [sweep,List.foldl_cons]
    unfold add
    split
    · obtain ⟨found,exact_,unique,support,diff⟩ := ih f
      exact ⟨found,exact_,unique,fun _ used => List.mem_cons_of_mem _ (support used),diff⟩
    · rename_i changes
      have fresh : ban q ∉ f := by
        intro present
        apply changes
        simp [present]
      obtain ⟨found,exact_,unique,support,diff⟩ := ih (ban q :: f)
      refine ⟨found ++ [ban q],?_,?_,?_,?_⟩
      · change sweep qs (ban q :: f) = _
        simpa only [List.append_assoc,List.singleton_append] using exact_
      · apply List.nodup_append.mpr
        refine ⟨unique,by simp,fun x hx y hy eq => ?_⟩
        exact diff x hx (List.mem_cons.mpr (Or.inl (eq.trans (List.mem_singleton.mp hy))))
      · intro r used
        rcases List.mem_append.mp used with more | one
        · exact List.mem_cons_of_mem _ (support more)
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp one))
      · intro r used present
        rcases List.mem_append.mp used with more | one
        · exact diff r more (List.mem_cons_of_mem _ present)
        · exact fresh ((List.mem_singleton.mp one) ▸ present)

private theorem execute_range (ps : List Anchors) (n : Nat) (f : CNF Nat) :
    sweep ((List.range n).flatMap fun _ => ps) f = (sweep ps)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,sweep,
      List.foldl_append,Function.iterate_succ_apply']
    exact congrArg (sweep ps) ih

private theorem length_upper (ps : List Anchors) (f : CNF Nat) (n : Nat) :
    ((sweep ps)^[n] f).length ≤ f.length + ps.length := by
  let xs := (List.range n).flatMap fun _ => ps
  obtain ⟨found,exact_,unique,support,_⟩ := added_rows xs f
  have small : found ⊆ ps.map ban := by
    intro r hr
    obtain ⟨q,used,equal⟩ := List.mem_map.mp (support hr)
    have present : q ∈ ps := (List.mem_flatMap.mp used).choose_spec.2
    exact equal ▸ List.mem_map_of_mem present
  have bound := unique.length_le_of_subset small
  rw [List.length_map] at bound
  rw [← execute_range,show (List.range n).flatMap (fun _ => ps) = xs from rfl,exact_,List.length_append]
  omega

private theorem length_lower_while_changing (ps : List Anchors) (f : CNF Nat) (n : Nat)
    (changeNext : sweep ps ((sweep ps)^[n] f) ≠ (sweep ps)^[n] f) :
    f.length + n ≤ ((sweep ps)^[n] f).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at changeNext ⊢
    have changes : sweep ps ((sweep ps)^[n] f) ≠ (sweep ps)^[n] f := fun same => changeNext (by rw [same,same])
    have sub := sweep_sublist ps ((sweep ps)^[n] f)
    have grows : ((sweep ps)^[n] f).length < (sweep ps ((sweep ps)^[n] f)).length :=
      Nat.lt_of_not_ge fun equal => changes (sub.eq_of_length_le equal).symm
    have lower := ih changes
    omega

theorem normalize_fixed (p : GuardManyChains.Instance) : sweep (candidates p) (normalize p) = normalize p := by
  let ps := candidates p
  have same : normalize p = (sweep ps)^[ps.length] p.1 := execute_range ps ps.length p.1
  change sweep ps (normalize p) = normalize p
  rw [same]
  by_contra changed
  have sub := sweep_sublist ps ((sweep ps)^[ps.length] p.1)
  have grows : ((sweep ps)^[ps.length] p.1).length < (sweep ps ((sweep ps)^[ps.length] p.1)).length :=
    Nat.lt_of_not_ge fun equal => changed (sub.eq_of_length_le equal).symm
  have lower := length_lower_while_changing ps p.1 ps.length changed
  have upper := length_upper ps p.1 (ps.length+1)
  rw [Function.iterate_succ_apply'] at upper
  omega

private theorem prefix_covers {base : CNF Nat} (width : LocalBinary.Binary base) {a b c : GuardAnchorChain.Lit}
    (present : [a,b] ∈ base) : LocalBinary.tryRow base [a,b,c] = some [a,b] := by
  have no : LocalBinary.probe base a b c = false := Bool.eq_false_iff.mpr fun tried => by
    obtain ⟨x,context,ha,hb,_⟩ := (LocalBinary.probe_iff width a b c).mp tried
    have yes := (CNF.eval_eq_true_iff ..).mp context _ present
    simp only [Clause.eval_cons,Clause.eval_nil,ha,hb,Bool.false_or,Bool.false_eq_true] at yes
  simp [LocalBinary.tryRow,LocalBinary.shorten,no]

private theorem fold_closes (rows : CNF Nat) (s : LocalBinary.State) (empty : s.2 = [])
    (width : LocalBinary.Binary s.1)
    (prefixes : ∀ r ∈ rows, ∃ a b c, r = [a,b,c] ∧ [a,b] ∈ s.1) :
    (rows.foldl LocalBinary.insertRow s).2 = [] := by
  induction rows generalizing s with
  | nil => exact empty
  | cons r rs ih =>
    obtain ⟨a,b,c,rfl,here⟩ := prefixes r List.mem_cons_self
    simp only [List.foldl_cons,LocalBinary.insertRow,prefix_covers width here]
    apply ih ([a,b] :: s.1,s.2) empty
    · intro t used
      rcases List.mem_cons.mp used with rfl | old
      · simp
      · exact width _ old
    · intro t used
      obtain ⟨x,y,z,eq,before⟩ := prefixes t (List.mem_cons_of_mem _ used)
      exact ⟨x,y,z,eq,List.mem_cons_of_mem _ before⟩

theorem binary_finish_from_prefixes (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3)
    (prefixes : ∀ a b c : GuardAnchorChain.Lit, [a,b,c] ∈ f → [a,b] ∈ f) :
    (LocalBinary.tryBinary f).isSome = true := by
  let start := LocalBinary.start f
  let next := LocalBinary.sweep start
  have checks : ∀ r ∈ start.2, ∃ a b c, r = [a,b,c] ∧ [a,b] ∈ start.1 := by
    intro r used
    obtain ⟨before,wide⟩ := List.mem_filter.mp used
    have below := width r before
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
    · simp [LocalBinary.isBinary] at wide
    · simp [LocalBinary.isBinary] at wide
    · simp [LocalBinary.isBinary] at wide
    · exact ⟨a,b,c,rfl,List.mem_filter.mpr ⟨prefixes a b c before,rfl⟩⟩
    · simp at below
      omega
  have empty := fold_closes start.2 (start.1,[]) rfl (LocalBinary.start_binary f) checks
  have noPending : next.2 = [] := by
    change (start.2.foldl LocalBinary.insertRow (start.1,[])).2.reverse = []
    simp [empty]
  have stable : LocalBinary.sweep next = next := LocalBinary.sweep_of_fixed (by simp [LocalBinary.Fixed,noPending])
  have settled : LocalBinary.saturate f = next := by
    change (LocalBinary.sweep)^[f.length+1] start = next
    rw [Function.iterate_succ_apply]
    change (LocalBinary.sweep)^[f.length] next = next
    rw [Function.iterate_fixed stable]
  simp [LocalBinary.tryBinary,LocalBinary.finishBinary,settled,noPending]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
