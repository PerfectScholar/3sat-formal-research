import ResidualTernaryAffineFanoOnePin

/-! Five omissions defeat every nonconstant parity in a one-pin slice. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

def weakRows (p : Nat) (b : Bool) : Form := (entries.filter (weak p b)).map clause

private def pairedStrong (p : Nat) (b : Bool) (v w : Nat) : Form :=
  (entries.filter fun d => strong p b d && (d.1.contains v && d.1.contains w)).map clause

private theorem pairedStrong_bound : ∀ p ∈ activeNames, ∀ b : Bool,
    ∀ v ∈ activeNames, ∀ w ∈ activeNames, v ≠ w → (pairedStrong p b v w).length ≤ 1 := by decide +kernel

private def singleChoices (p : Nat) (b : Bool) (v : Nat) (value : Bool) : Form :=
  (entries.filter (fun d => strong p b d && (d.1.contains v && (!d.2) == value))).map clause ++
  (entries.filter (fun d => weak p b d && (if d.1.contains v then b else !b) == value)).map clause

private theorem single_bound : ∀ p ∈ activeNames, ∀ b : Bool, ∀ v ∈ activeNames,
    v ≠ p → ∀ value : Bool, (singleChoices p b v value).length ≤ 4 := by decide +kernel

private theorem active_line_inside {d : Entry} (hd : d ∈ entries) : d.1 ⊆ activeNames := by
  have source : clause d ∈ fano := by rw [← entries_rows]; exact List.mem_map_of_mem hd
  simpa only [clause,namesOf_signed] using row_inside source

private theorem some_strong {p : Nat} (hp : p ∈ activeNames) (b : Bool) (todo : Form)
    (enough : 5 ≤ (missing p b todo).length) :
    ∃ d ∈ entries, strong p b d = true ∧ clause d ∈ missing p b todo := by
  by_contra none
  have cover : missing p b todo ⊆ weakRows p b := by
    intro r hr
    obtain ⟨d,used,enabled,rfl,_⟩ := missing_entry hr
    by_cases h : weak p b d = true
    · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨used,h⟩)
    · exact (none ⟨d,used,by simp [strong,enabled,h],hr⟩).elim
  have bound := (missing_nodup p b todo).length_le_of_subset cover
  change (missing p b todo).length ≤ ((entries.filter (weak p b)).map clause).length at bound
  rw [List.length_map,weak_count p hp b] at bound
  omega

private theorem wide_forces_all_weak {p : Nat} (hp : p ∈ activeNames) (b : Bool) {todo : Form}
    (enough : 5 ≤ (missing p b todo).length) {v w : Nat} (hv : v ∈ activeNames) (hw : w ∈ activeNames)
    (different : v ≠ w)
    (shared : ∀ d ∈ entries, strong p b d = true → clause d ∉ todo → v ∈ d.1 ∧ w ∈ d.1) :
    weakRows p b ⊆ missing p b todo := by
  let offered := pairedStrong p b v w ++ weakRows p b
  have cap : offered.length ≤ 5 := by
    have strongBound := pairedStrong_bound p hp b v hv w hw different
    simp only [offered,List.length_append,weakRows,List.length_map,weak_count p hp b]
    omega
  have included : missing p b todo ⊆ offered := by
    intro r hr
    obtain ⟨d,used,enabled,rfl,off⟩ := missing_entry hr
    by_cases h : weak p b d = true
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,h⟩))
    · have isStrong : strong p b d = true := by simp [strong,enabled,h]
      obtain ⟨here,there⟩ := shared d used isStrong off
      have pair : clause d ∈ pairedStrong p b v w :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨used,by simp [isStrong,here,there]⟩)
      exact List.mem_append_left _ pair
  intro r hr
  have rIn : r ∈ offered := List.mem_append_right _ hr
  by_contra remains
  have sub : missing p b todo ⊆ offered.filter (· != r) := by
    intro s hs
    exact List.mem_filter.mpr ⟨included hs,by
      have ne : s ≠ r := fun eq => remains (eq ▸ hs)
      simp [ne]⟩
  have shrinks : (offered.filter (· != r)).length < offered.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,rIn,by simp⟩
  have large := (missing_nodup p b todo).length_le_of_subset sub
  omega

private def weakRead (b : Bool) (d : Entry) (xs : Names) : Bool :=
  (xs.map fun v => if d.1.contains v then b else !b).sum

private def seesDifferent (p : Nat) (b : Bool) (d : Entry) (xs : Names) : Bool :=
  (entries.filter (weak p b)).any fun w => weakRead b w xs != (xs.map fun _ => !d.2).sum

private theorem wide_weak_difference {p : Nat} (hp : p ∈ activeNames) (b : Bool) {d : Entry}
    (listed : d ∈ entries) (kind : strong p b d = true) {xs : Names} (sub : xs.Sublist d.1)
    (size : 2 ≤ xs.length) (free : p ∉ xs) :
    ∃ w ∈ entries, weak p b w = true ∧ weakRead b w xs ≠ (xs.map fun _ => !d.2).sum := by
  let check (p : Nat) (b : Bool) (d : Entry) := d.1.sublists.all fun xs =>
    !(decide (2 ≤ xs.length) && !(xs.contains p)) || seesDifferent p b d xs
  have table : activeNames.all (fun p => ([false,true] : List Bool).all fun b =>
      entries.all (fun d => !strong p b d || check p b d)) = true := by decide +kernel
  have tests := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table p hp) b (by cases b <;> simp)) d listed
  have checked : check p b d = true := (Bool.or_eq_true_iff.mp tests).resolve_left (by simp [kind])
  have bit := List.all_eq_true.mp checked xs (List.mem_sublists.mpr sub)
  have this : seesDifferent p b d xs = true := (Bool.or_eq_true_iff.mp bit).resolve_left (by simp [size,free])
  obtain ⟨w,used,notSame⟩ := List.any_eq_true.mp this
  obtain ⟨member,weakW⟩ := List.mem_filter.mp used
  exact ⟨w,member,weakW,by intro eq; simp [eq] at notSame⟩

theorem no_gain_through_six {p : Nat} (hp : p ∈ activeNames) (b : Bool)
    {todo : Form} (subset : todo ⊆ fano) (size : todo.length ≤ 6) {e : Eqn}
    (entails : ∀ a : Assignment, a p = b → todo.eval a = true → e.Holds a)
    (a : Assignment) (pinned : a p = b) : e.Holds a := by
  let h := removePin p b e
  have unique : h.vars.Nodup := removePin_unique p b e
  have free : p ∉ h.vars := removePin_avoids p b e
  have law (x : Assignment) (pinX : x p = b) (model : todo.eval x = true) : h.Holds x :=
    (removePin_exact p b e x pinX).mpr (entails x pinX model)
  have total := missing_size hp b todo
  have enough : 5 ≤ (missing p b todo).length := by omega
  obtain ⟨d,hd,dStrong,omittedD⟩ := some_strong hp b todo enough
  have dOff : clause d ∉ todo := by simpa [missing] using (List.mem_filter.mp omittedD).2
  have support (x : Entry) (hx : x ∈ entries) (kind : strong p b x = true) (off : clause x ∉ todo) :
      h.vars ⊆ x.1 := strong_omission_support subset hx kind off unique free law
  have domain : h.vars ⊆ activeNames := fun _ u => active_line_inside hd (support d hd dStrong dOff u)
  have holdsStrong (x : Entry) (hx : x ∈ entries) (kind : strong p b x = true) (off : clause x ∉ todo) :
      h.Holds (phase x.1 (!x.2) none) :=
    law _ (strong_phase_pin kind none (by simp))
      (private_satisfies_omission (phase_private (entry_mem.mp hx) x.2 none) subset off)
  have holdsWeak (x : Entry) (hx : x ∈ entries) (kind : weak p b x = true) (off : clause x ∉ todo) :
      h.Holds (phase x.1 b (some p)) :=
    law _ (weak_phase_pin p b x) (private_satisfies_omission (weak_phase_private hx kind) subset off)
  apply (removePin_exact p b e a pinned).mp
  cases shape : h.vars with
  | nil =>
    have model := holdsStrong d hd dStrong dOff
    change h.Holds a
    simpa only [AffineEquation.Holds,shape,List.map_nil] using model
  | cons v tail =>
    have hv : v ∈ h.vars := by simp [shape]
    cases tail with
    | nil =>
      have cover : missing p b todo ⊆ singleChoices p b v h.rhs := by
        intro r hr
        obtain ⟨x,hx,enabled,rfl,off⟩ := missing_entry hr
        by_cases branch : weak p b x = true
        · have bit : phase x.1 b (some p) v = h.rhs := by
            have proof := holdsWeak x hx branch off
            simpa only [AffineEquation.Holds,shape,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
              add_zero] using proof
          have ne : p ≠ v := fun eq => free (eq.symm ▸ hv)
          have fits : (if v ∈ x.1 then b else !b) = h.rhs := by
            simpa [phase,ne] using bit
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,by simp [branch,fits]⟩))
        · have kind : strong p b x = true := by simp [strong,enabled,branch]
          have vIn := support x hx kind off hv
          have fit : (!x.2) = h.rhs := by
            have proof := holdsStrong x hx kind off
            simpa [AffineEquation.Holds,shape,phase,vIn] using proof
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,by simp [kind,vIn,fit]⟩))
      have upper := (missing_nodup p b todo).length_le_of_subset cover
      have cap := single_bound p hp b v (domain hv) (fun eq => free (eq ▸ hv)) h.rhs
      omega
    | cons w rest =>
      have hw : w ∈ h.vars := by simp [shape]
      have ne : v ≠ w := by
        rw [shape] at unique
        exact fun eq => (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (.inl eq))
      have allWeak := wide_forces_all_weak hp b enough (domain hv) (domain hw) ne
        (fun x hx kind off => ⟨support x hx kind off hv,support x hx kind off hw⟩)
      let xs := d.1.filter (h.vars.contains ·)
      have dDistinct : d.1.Nodup := by
        have lines : ∀ l ∈ fanoTriples, l.Nodup := by decide +kernel
        exact lines _ (entry_mem.mp hd)
      have perm : h.vars.Perm xs := (List.perm_ext_iff_of_nodup unique (dDistinct.filter _)).mpr
        (fun v => by
          simp only [List.mem_filter,List.contains_iff_mem]
          exact ⟨fun k => ⟨support d hd dStrong dOff k,k⟩,And.right⟩)
      have wide : 2 ≤ xs.length := by rw [← perm.length_eq,shape]; simp
      have valid : p ∉ xs := fun found => free (perm.mem_iff.mpr found)
      obtain ⟨w,listed,kind,witness⟩ := wide_weak_difference hp b hd dStrong (List.filter_sublist : xs.Sublist d.1) wide valid
      have off : clause w ∉ todo := by
        have missed : clause w ∈ missing p b todo :=
          allWeak (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,kind⟩))
        simpa [missing] using (List.mem_filter.mp missed).2
      have goodStrong := holdsStrong d hd dStrong dOff
      have goodWeak := holdsWeak w listed kind off
      have one : (xs.map fun _ => !d.2).sum = h.rhs := by
        have law : (h.vars.map (phase d.1 (!d.2) none)).sum = h.rhs := goodStrong
        rw [(perm.map _).sum_eq] at law
        have eq : xs.map (phase d.1 (!d.2) none) = xs.map (fun _ => !d.2) := by
          apply List.map_congr_left
          intro v used
          simp [phase,(List.mem_filter.mp used).1]
        rwa [eq] at law
      have two : weakRead b w xs = h.rhs := by
        have law : (h.vars.map (phase w.1 b (some p))).sum = h.rhs := goodWeak
        rw [(perm.map _).sum_eq] at law
        have eq : xs.map (phase w.1 b (some p)) = xs.map (fun v => if w.1.contains v then b else !b) := by
          apply List.map_congr_left
          intro v used
          have ne : p ≠ v := fun eq => valid (eq.symm ▸ used)
          simp [phase,ne]
        rwa [weakRead,← eq]
      exact (witness (two.trans one.symm)).elim

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin
