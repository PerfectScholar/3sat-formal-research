import ResidualBorrowedCoverSafeExposure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1600000

abbrev BoardMenu := List (List Job)

/-- A previous pin may already hit the next exposure; its strict extensions are redundant. -/
def addPins (names pins : List Nat) : List (List Nat) :=
  if pins.any names.contains then [pins] else names.map fun n => n :: pins

def pinRows : Nat → List (List Nat) → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | n+1, names::masks => (pinRows n masks).flatMap (addPins names)

def Touches (pins : List Nat) (names : List Nat) : Prop :=
  ∃ n ∈ pins, n ∈ names

private theorem touches_iff {pins names : List Nat} :
    pins.any names.contains = true ↔ Touches pins names := by
  simp only [List.any_eq_true,List.contains_iff_mem,Touches]

private theorem extend_sound {names before after : List Nat} (h : after ∈ addPins names before) :
    before ⊆ after ∧ Touches after names ∧
      (∀ n ∈ after, n ∈ names ∨ n ∈ before) := by
  unfold addPins at h
  split at h
  next used =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨fun _ hx => hx,touches_iff.mp used,fun _ hx => Or.inr hx⟩
  next =>
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact ⟨fun _ hx => List.mem_cons_of_mem _ hx,⟨n,List.mem_cons_self,hn⟩,fun x hx =>
      (List.mem_cons.mp hx).elim (fun eq => Or.inl (eq.symm ▸ hn)) Or.inr⟩

private theorem extend_complete {names before forbidden : List Nat}
    (clean : ∀ n ∈ before, n ∉ forbidden) (hit : ∃ n ∈ names, n ∉ forbidden) :
    ∃ after ∈ addPins names before, ∀ n ∈ after, n ∉ forbidden := by
  unfold addPins
  split
  next => exact ⟨before,List.mem_singleton_self _,clean⟩
  next =>
    obtain ⟨v,hv,allowed⟩ := hit
    refine ⟨v::before,List.mem_map_of_mem hv,?_⟩
    intro n seen
    rcases List.mem_cons.mp seen with rfl | past
    · exact allowed
    · exact clean n past

theorem pin_rows_sound {fuel : Nat} {masks : List (List Nat)} {pins : List Nat}
    (fits : masks.length ≤ fuel) (hit : pins ∈ pinRows fuel masks) :
    (∀ names ∈ masks, Touches pins names) ∧ (∀ n ∈ pins, ∃ names ∈ masks, n ∈ names) := by
  induction fuel generalizing masks pins with
  | zero =>
    have empty : masks = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst masks
    have emptyPins : pins = [] := List.mem_singleton.mp hit
    subst pins
    simp
  | succ k ih =>
    cases masks with
    | nil =>
      have emptyPins : pins = [] := List.mem_singleton.mp hit
      subst pins
      simp
    | cons names masks =>
      obtain ⟨prev,seen,extended⟩ := List.mem_flatMap.mp hit
      obtain ⟨sub,first,provenance⟩ := extend_sound extended
      obtain ⟨all,namesOf⟩ := ih (Nat.le_of_succ_le_succ fits) seen
      constructor
      · intro target present
        rcases List.mem_cons.mp present with rfl | later
        · exact first
        · obtain ⟨n,was,whereSeen⟩ := all target later
          exact ⟨n,sub was,whereSeen⟩
      · intro n hn
        rcases provenance n hn with fresh | old
        · exact ⟨names,List.mem_cons_self,fresh⟩
        · obtain ⟨mask,hmask,entry⟩ := namesOf n old
          exact ⟨mask,List.mem_cons_of_mem _ hmask,entry⟩

theorem pin_rows_complete {fuel : Nat} {masks : List (List Nat)} {forbidden : List Nat}
    (fits : masks.length ≤ fuel) (hits : ∀ names ∈ masks, ∃ n ∈ names, n ∉ forbidden) :
    ∃ pins ∈ pinRows fuel masks, ∀ n ∈ pins, n ∉ forbidden := by
  induction fuel generalizing masks with
  | zero => exact ⟨[],List.mem_singleton_self _,by simp⟩
  | succ k ih =>
    cases masks with
    | nil => exact ⟨[],List.mem_singleton_self _,by simp⟩
    | cons names later =>
      obtain ⟨before,seen,okay⟩ := ih (Nat.le_of_succ_le_succ fits)
        (fun mask used => hits mask (List.mem_cons_of_mem _ used))
      obtain ⟨after,grew,okay⟩ := extend_complete okay (hits _ List.mem_cons_self)
      exact ⟨after,List.mem_flatMap.mpr ⟨before,seen,grew⟩,okay⟩

private theorem count_flatMap {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have one := bound a List.mem_cons_self
    have rest := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      using Nat.add_le_add one rest

theorem pin_rows_count (fuel : Nat) (masks : List (List Nat)) (width : Nat)
    (bound : ∀ mask ∈ masks, mask.length ≤ width) :
    (pinRows fuel masks).length ≤ (width+1)^fuel := by
  induction fuel generalizing masks with
  | zero => simp [pinRows]
  | succ k ih =>
    cases masks with
    | nil => simpa only [pinRows,List.length_singleton] using Nat.one_le_pow (k+1) (width+1) (by omega)
    | cons names later =>
      have prev := ih later (fun mask h => bound mask (List.mem_cons_of_mem _ h))
      have expand : ∀ pins ∈ pinRows k later, (addPins names pins).length ≤ width+1 := by
        intro pins _
        unfold addPins
        split
        · simp
        · exact (List.length_map _).le.trans ((bound names List.mem_cons_self).trans (Nat.le_succ _))
      exact (count_flatMap _ _ _ expand).trans (by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ prev)

def more (p : Profile) (known : BoardMenu) : JobVerdict :=
  findReply ((pinRows 4 (known.map (exposure p))).map (safeMinimal p))

private theorem pins_within {p : Profile} {known : BoardMenu} {pins : List Nat}
    (small : known.length ≤ 4) (hit : pins ∈ pinRows 4 (known.map (exposure p))) : pins ⊆ p.2 := by
  obtain ⟨_,origins⟩ := pin_rows_sound (by simpa only [List.length_map] using small) hit
  intro n hn
  obtain ⟨names,mask,there⟩ := origins n hn
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp mask
  exact (exposure_iff.mp there).1

def KnownGood (p : Profile) (left : List Clause') (known : BoardMenu) : Prop :=
  (∀ xs ∈ known, Full left p.1.2.2 xs ∧ Safe p.1.1 xs ∧ SafeMinimal p left xs) ∧
  known.Pairwise (fun xs ys => ¬ exposure p xs ⊆ exposure p ys ∧ ¬ exposure p ys ⊆ exposure p xs)

def Covers (p : Profile) (left : List Clause') (known : BoardMenu) : Prop :=
  ∀ xs, Full left p.1.2.2 xs → Safe p.1.1 xs →
    ∃ ys ∈ known, exposure p ys ⊆ exposure p xs

theorem more_sat {p : Profile} {left : List Clause'} {known : BoardMenu}
    (fits : Fits p left) (unique : left.Nodup) (small : known.length ≤ 4)
    (good : KnownGood p left known) {xs : List Job} (hit : more p known = some (some xs)) :
    KnownGood p left (xs::known) := by
  obtain ⟨pins,used,replied⟩ := List.mem_map.mp (find_reply_sat hit)
  have within := pins_within small used
  obtain ⟨full,safe,avoids,minimal⟩ := safe_minimal_sat fits unique within replied
  have touches := (pin_rows_sound (by simpa only [List.length_map] using small) used).1
  have oldNot {ys : List Job} (seen : ys ∈ known) : ¬ exposure p ys ⊆ exposure p xs := by
    intro sub
    obtain ⟨n,hpin,hys⟩ := touches (exposure p ys) (List.mem_map_of_mem seen)
    exact (avoids_name_subset within).mp avoids n hpin (sub hys)
  constructor
  · intro ys seen
    rcases List.mem_cons.mp seen with rfl | past
    · exact ⟨full,safe,minimal⟩
    · exact good.1 ys past
  · apply List.pairwise_cons.mpr
    refine ⟨?_,good.2⟩
    intro ys seen
    have y := good.1 ys seen
    exact ⟨fun sub => oldNot seen (y.2.2 xs full safe sub),oldNot seen⟩

theorem more_unsat {p : Profile} {left : List Clause'} {known : BoardMenu}
    (fits : Fits p left) (unique : left.Nodup) (small : known.length ≤ 4)
    (hit : more p known = some none) : Covers p left known := by
  intro xs full safe
  by_contra missing
  have hits : ∀ names ∈ known.map (exposure p), ∃ n ∈ names, n ∉ exposure p xs := by
    intro names used
    obtain ⟨ys,seen,rfl⟩ := List.mem_map.mp used
    have counter : ¬ ∀ n : Nat, n ∈ exposure p ys → n ∈ exposure p xs :=
      fun sub => missing ⟨ys,seen,sub⟩
    push Not at counter
    exact counter
  obtain ⟨pins,used,free⟩ := pin_rows_complete (by simpa only [List.length_map] using small) hits
  have reject := find_reply_unsat hit _ (List.mem_map_of_mem used)
  exact safe_minimal_unsat fits unique reject
    ⟨xs,full,safe,(avoids_name_subset (pins_within small used)).mpr free⟩

/-- The empty result is unresolved. The Boolean distinguishes a closed menu from a fifth witness. -/
abbrev Report := Option (Bool × BoardMenu)

def survey (p : Profile) : Nat → BoardMenu → Report
  | fuel, known =>
    match more p known with
    | none => none
    | some none => some (true,known)
    | some (some xs) =>
      match fuel with
      | 0 => some (false,xs::known)
      | k+1 => survey p k (xs::known)

def surveyFour (p : Profile) : Report := survey p 4 []

private theorem survey_spec {p : Profile} {left : List Clause'} (fits : Fits p left) (unique : left.Nodup)
    {fuel : Nat} {known : BoardMenu} (remaining : known.length + fuel = 4)
    (good : KnownGood p left known) {closed : Bool} {out : BoardMenu}
    (hit : survey p fuel known = some (closed,out)) :
    KnownGood p left out ∧ (if closed then out.length ≤ 4 ∧ Covers p left out else out.length = 5) := by
  induction fuel generalizing known with
  | zero =>
    have small : known.length ≤ 4 := by omega
    unfold survey at hit
    cases replied : more p known with
    | none => simp [replied] at hit
    | some v =>
      cases v with
      | none =>
        simp only [replied,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨good,small,more_unsat fits unique small replied⟩
      | some xs =>
        simp only [replied,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        have count : known.length = 4 := by simpa only [Nat.add_zero] using remaining
        exact ⟨more_sat fits unique small good replied,by change (xs::known).length = 5; simp only [List.length_cons,count]⟩
  | succ k ih =>
    have small : known.length ≤ 4 := by omega
    unfold survey at hit
    cases replied : more p known with
    | none => simp [replied] at hit
    | some v =>
      cases v with
      | none =>
        simp only [replied,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨good,small,more_unsat fits unique small replied⟩
      | some xs =>
        exact ih (known := xs::known) (by simp only [List.length_cons]; omega)
          (more_sat fits unique small good replied) (by simpa only [replied] using hit)

theorem closed_covers {p : Profile} {left : List Clause'} (fits : Fits p left) (unique : left.Nodup)
    {out : BoardMenu} (hit : surveyFour p = some (true,out)) :
    KnownGood p left out ∧ out.length ≤ 4 ∧ Covers p left out :=
  survey_spec fits unique (by decide) ⟨by simp,by simp⟩ hit

theorem overflow_five {p : Profile} {left : List Clause'} (fits : Fits p left) (unique : left.Nodup)
    {out : BoardMenu} (hit : surveyFour p = some (false,out)) :
    KnownGood p left out ∧ out.length = 5 :=
  survey_spec fits unique (by decide) ⟨by simp,by simp⟩ hit

theorem closed_all_minima {p : Profile} {left : List Clause'} (fits : Fits p left) (unique : left.Nodup)
    {out : BoardMenu} (hit : surveyFour p = some (true,out)) {xs : List Job}
    (full : Full left p.1.2.2 xs) (safe : Safe p.1.1 xs) (minimal : SafeMinimal p left xs) :
    ∃ ys ∈ out, exposure p ys ⊆ exposure p xs ∧ exposure p xs ⊆ exposure p ys := by
  obtain ⟨sound,_,cover⟩ := closed_covers fits unique hit
  obtain ⟨ys,seen,sub⟩ := cover xs full safe
  have good := sound.1 ys seen
  exact ⟨ys,seen,sub,minimal ys good.1 good.2.1 sub⟩

theorem lower_bound_for_cover {p : Profile} {left : List Clause'} {known candidates : BoardMenu}
    (good : KnownGood p left known) (legal : ∀ xs ∈ candidates, Full left p.1.2.2 xs ∧ Safe p.1.1 xs)
    (coverage : Covers p left candidates) : known.length ≤ candidates.length := by
  let names (xs : List Job) := (exposure p xs).toFinset
  have unique : (known.map names).Nodup := by
    apply List.pairwise_map.mpr
    apply good.2.imp
    intro xs ys incomparable equal
    apply incomparable.1
    intro n present
    apply List.mem_toFinset.mp
    change n ∈ names ys
    rw [← equal]
    exact List.mem_toFinset.mpr present
  have contained : (known.map names).toFinset ⊆ (candidates.map names).toFinset := by
    intro f present
    obtain ⟨xs,seen,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
    have x := good.1 xs seen
    obtain ⟨ys,used,sub⟩ := coverage xs x.1 x.2.1
    have y := legal ys used
    have back := x.2.2 ys y.1 y.2 sub
    have equal : names ys = names xs := by
      ext n
      simp only [names,List.mem_toFinset]
      exact ⟨fun hn => sub hn,fun hn => back hn⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨ys,used,equal⟩)
  calc
    known.length = (known.map names).toFinset.card := by
      rw [List.toFinset_card_of_nodup unique,List.length_map]
    _ ≤ (candidates.map names).toFinset.card := Finset.card_le_card contained
    _ ≤ candidates.length := by simpa only [List.length_map] using List.toFinset_card_le (candidates.map names)

theorem overflow_obstructs_four {p : Profile} {left : List Clause'} (fits : Fits p left) (unique : left.Nodup)
    {out candidates : BoardMenu} (hit : surveyFour p = some (false,out))
    (legal : ∀ xs ∈ candidates, Full left p.1.2.2 xs ∧ Safe p.1.1 xs)
    (coverage : Covers p left candidates) : 5 ≤ candidates.length := by
  obtain ⟨good,length⟩ := overflow_five fits unique hit
  simpa only [length] using lower_bound_for_cover good legal coverage

theorem more_query_count (p : Profile) (known : BoardMenu) :
    (pinRows 4 (known.map (exposure p))).length ≤ (p.2.length+1)^4 := by
  apply pin_rows_count
  intro names inside
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp inside
  exact List.length_filter_le ..

#print axioms pin_rows_sound
#print axioms pin_rows_complete
#print axioms pin_rows_count
#print axioms more_sat
#print axioms more_unsat
#print axioms closed_covers
#print axioms overflow_five
#print axioms closed_all_minima
#print axioms lower_bound_for_cover
#print axioms overflow_obstructs_four
#print axioms more_query_count

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey
