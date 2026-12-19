import ResidualColourIntervalTileRewrite

namespace CanonicalResidual.ColourApexFold.IntervalTile

def orientations : List Nat → List Ports
  | [] => [(none,none)]
  | [a] => [(some a,none),(none,some a)]
  | [a,b] => [(some a,some b),(some b,some a)]
  | _ => []

theorem orientations_sound {bs : List Nat} {p : Ports} (used : p ∈ orientations bs) :
    (ends p).Perm bs := by
  cases bs with
  | nil =>
    simp [orientations] at used
    subst p
    exact .refl _
  | cons a tail =>
    cases tail with
    | nil =>
      simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl <;> exact .refl _
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl
        · exact .refl _
        · exact .swap _ _ _
      | cons c tail => simp [orientations] at used

theorem orientations_complete {bs : List Nat} {p : Ports} (unique : bs.Nodup) (perm : (ends p).Perm bs) :
    p ∈ orientations bs := by
  rcases p with ⟨a,b⟩
  cases a with
  | none =>
    cases b with
    | none =>
      have eq : bs = [] := perm.symm.eq_nil
      subst bs
      simp [orientations]
    | some b =>
      have eq : bs = [b] := perm.symm.eq_singleton
      subst bs
      simp [orientations]
  | some a =>
    cases b with
    | none =>
      have eq : bs = [a] := perm.symm.eq_singleton
      subst bs
      simp [orientations]
    | some b =>
      have len : bs.length = 2 := perm.length_eq.symm
      obtain ⟨u,v,rfl⟩ : ∃ u v,bs = [u,v] := by
        cases bs with
        | nil => contradiction
        | cons u rest =>
          cases rest with
          | nil => simp at len
          | cons v tail =>
            have nil : tail = [] := by
              apply List.length_eq_zero_iff.mp
              simp only [List.length_cons] at len
              omega
            exact ⟨u,v,by rw [nil]⟩
      have inPair (x : Nat) (used : x ∈ [u,v]) : x = a ∨ x = b := by
        simpa [ends] using perm.mem_iff.mpr used
      have different : u ≠ v := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ List.mem_cons_self)
      rcases inPair u (by simp) with rfl | rfl
      · have eq := (inPair v (by simp)).resolve_left different.symm
        subst v
        simp [orientations]
      · have eq := (inPair v (by simp)).resolve_right different.symm
        subst v
        simp [orientations]

def atStart (g : Graph) (start : Nat) : Option Ports :=
  let r := region g start
  let bs := boundary g r
  if !r.isEmpty && bs.all (fun y => y < start) then
    (orientations bs).find? (localMatch g start r)
  else none

theorem at_start_sound {g : Graph} {s : Nat} {p : Ports} (found : atStart g s = some p) : Valid g s p := by
  dsimp only [atStart] at found
  split at found
  · rename_i conditions
    obtain ⟨notEmpty,below⟩ := Bool.and_eq_true_iff.mp conditions
    have nonempty : region g s ≠ [] := by simpa using notEmpty
    have fit := List.find?_some found
    have present := List.mem_of_find?_eq_some found
    have matchEnds := orientations_sound present
    have sorted : (boundary g (region g s)).Nodup := (List.nodup_dedup g.1).filter _
    have belowEnds : (ends p).all (fun y => y < s) = true := by
      apply List.all_eq_true.mpr
      intro y used
      exact List.all_eq_true.mp below y (matchEnds.mem_iff.mp used)
    exact valid_of_checks rfl nonempty (matchEnds.nodup_iff.mpr sorted) (fun _ => matchEnds.mem_iff) belowEnds fit
  · contradiction

theorem at_start_complete {g : Graph} {s : Nat} {p : Ports} (valid : Valid g s p)
    (exactBoundary : (ends p).Perm (boundary g (region g s))) : atStart g s ≠ none := by
  have unique : (boundary g (region g s)).Nodup := (List.nodup_dedup g.1).filter _
  have present := orientations_complete unique exactBoundary
  have notEmpty : (!(region g s).isEmpty) = true := by simpa using valid.live
  have below : (boundary g (region g s)).all (fun y => y < s) = true := by
    apply List.all_eq_true.mpr
    intro y used
    exact decide_eq_true (valid.below y (exactBoundary.mem_iff.mpr used))
  have enabled : (!(region g s).isEmpty && (boundary g (region g s)).all (fun y => y < s)) = true :=
    Bool.and_eq_true_iff.mpr ⟨notEmpty,below⟩
  have tried : (orientations (boundary g (region g s))).find? (localMatch g s (region g s)) ≠ none := by
    intro nothing
    have fails := List.find?_eq_none.mp nothing p present
    exact fails valid.matched
  simpa only [atStart,ite_eq_left enabled] using tried

def starts (g : Graph) : List Nat := g.1.dedup.flatMap fun x => slots.map (x-·)

def viable (g : Graph) : List Nat := (starts g).dedup.filter fun s => (atStart g s).isSome

def greatest (g : Graph) : Nat := (viable g).foldl max 0

def locate (g : Graph) : Option (Nat × Ports) :=
  let start := greatest g
  (atStart g start).map (start,·)

theorem mem_starts {g : Graph} {s : Nat} (nonempty : region g s ≠ []) : s ∈ starts g := by
  obtain ⟨x,used⟩ : ∃ x : Nat,x ∈ region g s := by
    cases eq : region g s with
    | nil => exact (nonempty eq).elim
    | cons x rest => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨inG,lower,upper⟩ := mem_region.mp used
  exact List.mem_flatMap.mpr ⟨x,List.mem_dedup.mpr inG,
    List.mem_map.mpr ⟨x-s,List.mem_range.mpr (by omega),by omega⟩⟩

theorem start_viable {g : Graph} {s : Nat} (found : atStart g s ≠ none) : s ∈ viable g := by
  cases h : atStart g s with
  | none => exact (found h).elim
  | some p =>
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (mem_starts (at_start_sound h).live),by simp [h]⟩

theorem locate_sound {g : Graph} {s : Nat} {p : Ports} (found : locate g = some (s,p)) : Valid g s p := by
  unfold locate at found
  cases h : atStart g (greatest g) with
  | none => simp [h] at found
  | some v =>
    have eq : (greatest g,v) = (s,p) := by simpa only [h,Option.map_some,Option.some.injEq] using found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact at_start_sound h

theorem locate_at_least {g : Graph} {s : Nat} (available : atStart g s ≠ none) :
    ∃ t p,locate g = some (t,p) ∧ s ≤ t := by
  have viableS := start_viable available
  have notEmpty := List.ne_nil_of_mem viableS
  have maxEq : greatest g = (viable g).max notEmpty := by
    simp [greatest,List.foldl_max_eq_max notEmpty]
  have best : greatest g ∈ viable g := maxEq.symm ▸ List.max_mem notEmpty
  have le : s ≤ greatest g := maxEq.symm ▸ List.le_max_of_mem viableS
  obtain ⟨p,there⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp best).2
  exact ⟨greatest g,p,by simp [locate,there],le⟩

def step (g : Graph) : Graph := (locate g).elim g (fun pair => output g pair.1 pair.2)

theorem step_exact (g : Graph) : Colourable (step g) 3 ↔ Colourable g 3 := by
  cases h : locate g with
  | none => simp [step,h]
  | some e => simpa only [step,h,Option.elim] using output_exact (locate_sound h)

theorem step_strict {g : Graph} (found : locate g ≠ none) : (step g).1.length < g.1.length := by
  cases h : locate g with
  | none => exact (found h).elim
  | some pair => simpa only [step,h,Option.elim] using output_strict (locate_sound h)

end CanonicalResidual.ColourApexFold.IntervalTile
