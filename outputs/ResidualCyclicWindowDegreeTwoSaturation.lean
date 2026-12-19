import ResidualCyclicWindowDegreeTwoBatch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxHeartbeats 6500000

def settle (f : Formula) : Formula := project^[f.distinctVars.length] f

theorem selected_and_surviving (f : Formula) :
    (selected f).length + (project f).distinctVars.length ≤ f.distinctVars.length := by
  have selectedUnique : (selected f).Nodup := ((CNF.nodup_distinctVars f).filter _).filter _
  have clean : (selected f ++ (project f).distinctVars).Nodup :=
    List.nodup_append.mpr ⟨selectedUnique,CNF.nodup_distinctVars _,fun _ hv _ hz eq =>
      (project_names hz).2 (eq ▸ hv)⟩
  have subset : selected f ++ (project f).distinctVars ⊆ f.distinctVars := by
    intro v h
    rcases List.mem_append.mp h with selected | retained
    · exact (selected_scope selected).1
    · exact (project_names retained).1
  simpa only [List.length_append] using clean.length_le_of_subset subset

theorem project_decreases {f : Formula} (work : eligible f ≠ []) :
    (project f).distinctVars.length < f.distinctVars.length := by
  have paid := selected_and_surviving f
  have positive : 0 < (selected f).length := List.length_pos_iff.mpr (chosen_nonempty work)
  omega

theorem settle_stable (f : Formula) : eligible (settle f) = [] := by
  have closes (n : Nat) (g : Formula) (budget : g.distinctVars.length ≤ n) :
      eligible (project^[n] g) = [] := by
    induction n generalizing g with
    | zero =>
      change eligible g = []
      by_contra live
      have smaller := project_decreases (f := g) live
      omega
    | succ n ih =>
      by_cases ready : eligible g = []
      · simpa only [Function.iterate_fixed (project_fixed.mpr ready)] using ready
      · have smaller := project_decreases ready
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact closes _ _ le_rfl

theorem iterate_names (f : Formula) (n : Nat) : (project^[n] f).distinctVars ⊆ f.distinctVars := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => ih (project_names h).1

theorem iterate_exact (f : Formula) (n : Nat) (a : Nat → Bool) :
    (project^[n] f).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∈ (project^[n] f).distinctVars, b v = a v) ∧ f.eval b = true := by
  induction n generalizing a with
  | zero =>
    constructor
    · intro h
      exact ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨b,retained,original⟩
      have same : f.eval a = f.eval b :=
        CNF.eval_congr (fun v hv => (retained v (CNF.mem_distinctVars.mpr hv)).symm)
      exact same.trans original
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := project^[n] f
    constructor
    · intro model
      obtain ⟨mid,away,good⟩ := (project_exact g a).mp model
      obtain ⟨b,retained,original⟩ := (ih mid).mp good
      exact ⟨b,fun v hv => (retained v (project_names hv).1).trans (away v (project_names hv).2),original⟩
    · rintro ⟨b,retained,original⟩
      have mid : g.eval b = true := (ih b).mpr ⟨b,fun _ _ => rfl,original⟩
      have good : (project g).eval b = true := (project_exact g b).mpr ⟨b,fun _ _ => rfl,mid⟩
      have same : (project g).eval a = (project g).eval b :=
        CNF.eval_congr (fun v hv => (retained v (CNF.mem_distinctVars.mpr hv)).symm)
      exact same.trans good

theorem settle_sat (f : Formula) : (settle f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (iterate_exact f f.distinctVars.length a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(iterate_exact f f.distinctVars.length a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

private theorem project_wide_iff {f : Formula} {r : Clause Nat} (wide : 2 < r.length) :
    r ∈ project f ↔ r ∈ f ∧ ∀ l ∈ r,l.1 ∈ (project f).distinctVars := by
  constructor
  · intro used
    refine ⟨?_,fun l hl => CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)⟩
    rcases List.mem_append.mp used with kept | added
    · exact (TwoTerminal.mem_outside.mp kept).1
    · obtain ⟨key,_,hit⟩ := List.mem_flatMap.mp added
      exact (Nat.not_lt_of_ge (summarize_width (ks := key) hit)) wide |>.elim
  · rintro ⟨used,vars⟩
    exact List.mem_append_left _ (TwoTerminal.mem_outside.mpr
      ⟨used,fun l hl => (project_names (vars l hl)).2⟩)

theorem wide_row_survives {f : Formula} {r : Clause Nat} (n : Nat) (wide : 2 < r.length) :
    r ∈ project^[n] f ↔ r ∈ f ∧ ∀ l ∈ r,l.1 ∈ (project^[n] f).distinctVars := by
  induction n with
  | zero =>
    refine ⟨fun h => ⟨h,fun l hl => CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,h,l.2,hl⟩)⟩,And.left⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',project_wide_iff wide,ih]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun l hl => (project_names (h.2 l hl)).1⟩,h.2⟩⟩

theorem settles_binary_iff (f : Formula) :
    (∀ r ∈ settle f,r.length ≤ 2) ↔
      ∀ r ∈ f,2 < r.length → ∃ l ∈ r,l.1 ∉ (settle f).distinctVars := by
  constructor
  · intro narrow r hr wide
    by_contra! all
    exact (Nat.not_lt_of_ge (narrow r ((wide_row_survives _ wide).mpr ⟨hr,all⟩))) wide
  · intro hits r hr
    by_contra! wide
    obtain ⟨old,vars⟩ := (wide_row_survives _ wide).mp hr
    obtain ⟨l,hl,removed⟩ := hits r old wide
    exact removed (vars l hl)

theorem binary_stays {n : Nat} {f : Formula} (binary : ∀ r ∈ f,r.length ≤ 2) :
    ∀ r ∈ project^[n] f,r.length ≤ 2 := by
  intro r used
  by_contra! wide
  exact (Nat.not_lt_of_ge (binary r ((wide_row_survives n wide).mp used).1)) wide

theorem keys_count (f : Formula) (vs : List Nat) : (keys f vs).length ≤ vs.length := by
  simpa only [keys,List.length_map] using (List.dedup_sublist (vs.map (neighborNames f))).length_le

theorem summaries_count (f : Formula) (vs : List Nat) (ks : List (List Nat)) :
    (ks.flatMap (summarize f vs)).length ≤ 2 * ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have cap := summarize_length f vs k
    omega

#print axioms selected_and_surviving
#print axioms settle_stable
#print axioms iterate_exact
#print axioms settle_sat
#print axioms settles_binary_iff
#print axioms keys_count
#print axioms summaries_count

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
