import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierComponents
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundRowsNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorPatternGuardNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1500000

def rowSeed (pins : Ports.Ends) (t : Triple) : CNF Nat :=
  (Separator.GroundRows.rowReport pins t).getD []

def seed (q : Query) : CNF Nat :=
  Separator.PatternGuard.units [q.2.1,q.2.2] [true,false] ++ q.1.flatMap (rowSeed q.2)

theorem seed_width (q : Query) : ∀ c ∈ seed q,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with grounded | body
  · exact Separator.PatternGuard.units_width _ _ c grounded
  · obtain ⟨t,_,member⟩ := List.mem_flatMap.mp body
    cases h : Separator.GroundRows.rowReport q.2 t with
    | none => simp [rowSeed,h] at member
    | some f => exact (Separator.GroundRows.rowReport_spec h).1 c (by simpa [rowSeed,h] using member)

theorem seed_admits {q : Query} {a : Nat → Bool}
    (hi : a q.2.1 = true) (lo : a q.2.2 = false)
    (works : ∀ t ∈ q.1, ∀ f, Separator.GroundRows.rowReport q.2 t = some f → rowHolds t a) :
    (seed q).eval a = true := by
  rw [seed,CNF.eval_append,Bool.and_eq_true]
  refine ⟨(Separator.PatternGuard.units_exact a rfl).mpr (by simp [hi,lo]),?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c used
  obtain ⟨t,ht,part⟩ := List.mem_flatMap.mp used
  cases h : Separator.GroundRows.rowReport q.2 t with
  | none => simp [rowSeed,h] at part
  | some f =>
    have sat := ((Separator.GroundRows.rowReport_spec h).2 a hi lo).mpr (works t ht f h)
    rw [CNF.eval_eq_true_iff] at sat
    exact sat c (by simpa [rowSeed,h] using part)

theorem seed_reads {q : Query} {a : Nat → Bool} (accepted : (seed q).eval a = true) :
    a q.2.1 = true ∧ a q.2.2 = false ∧
      ∀ t ∈ q.1, ∀ f, Separator.GroundRows.rowReport q.2 t = some f → rowHolds t a := by
  rw [seed,CNF.eval_append,Bool.and_eq_true] at accepted
  obtain ⟨pins,body⟩ := accepted
  have vals := (Separator.PatternGuard.units_exact a rfl).mp pins
  have hi : a q.2.1 = true := by simpa using (List.cons.inj vals).1.symm
  have lo : a q.2.2 = false := by simpa using (List.cons.inj (List.cons.inj vals).2).1.symm
  refine ⟨hi,lo,fun t used f narrowed => ((Separator.GroundRows.rowReport_spec narrowed).2 a hi lo).mp ?_⟩
  rw [CNF.eval_eq_true_iff] at body ⊢
  exact fun c hc => body c (List.mem_flatMap.mpr ⟨t,used,by simpa [rowSeed,narrowed] using hc⟩)

def canFail (base : CNF Nat) (t : Triple) : Bool :=
  Separator.PatternGuard.viable base (Pivot.rowNames t) [false,true,true] ||
    Separator.PatternGuard.viable base (Pivot.rowNames t) [true,false,false]

private theorem rejecting_word (t : Triple) (a : Nat → Bool) :
    ¬ rowHolds t a ↔
    [false,true,true] = (Pivot.rowNames t).map a ∨
      [true,false,false] = (Pivot.rowNames t).map a := by
  unfold rowHolds Pivot.rowNames
  cases hx : a t.1 <;> cases hy : a t.2.1 <;> cases hz : a t.2.2 <;> simp [hx,hy,hz]

theorem canFail_exact {base : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2) (t : Triple) :
    canFail base t = true ↔ ∃ a : Nat → Bool,base.eval a = true ∧ ¬ rowHolds t a := by
  rw [canFail,Bool.or_eq_true,Separator.PatternGuard.viable_exact width rfl,Separator.PatternGuard.viable_exact width rfl]
  constructor
  · rintro (⟨a,model,word⟩ | ⟨a,model,word⟩)
    · exact ⟨a,model,(rejecting_word t a).mpr (.inl word)⟩
    · exact ⟨a,model,(rejecting_word t a).mpr (.inr word)⟩
  · rintro ⟨a,model,no⟩
    exact ((rejecting_word t a).mp no).imp (fun h => ⟨a,model,h⟩) (fun h => ⟨a,model,h⟩)

def keep (pins : Ports.Ends) (base : CNF Nat) (t : Triple) : Bool :=
  match Separator.GroundRows.rowReport pins t with
  | some _ => true
  | none => canFail base t

def trim (q : Query) : Query := (q.1.filter (keep q.2 (seed q)),q.2)

theorem trim_sublist (q : Query) : (trim q).1.Sublist q.1 := List.filter_sublist

theorem seed_unchanged (q : Query) : seed (trim q) = seed q := by
  let checks := keep q.2 (seed q)
  have keeps_seed : ∀ f : Form,
      (f.filter checks).flatMap (rowSeed q.2) = f.flatMap (rowSeed q.2) := by
    intro f
    induction f with
    | nil => rfl
    | cons t rest ih =>
      cases narrow : Separator.GroundRows.rowReport q.2 t with
      | some f' =>
        have kept : checks t = true := by simp [checks,keep,narrow]
        simp [kept,ih]
      | none =>
        have noSeed : rowSeed q.2 t = [] := by simp [rowSeed,narrow]
        cases selected : checks t <;> simp [selected,noSeed,ih]
  unfold seed
  change Separator.PatternGuard.units [q.2.1,q.2.2] [true,false] ++
    (q.1.filter checks).flatMap (rowSeed q.2) =
    Separator.PatternGuard.units [q.2.1,q.2.2] [true,false] ++ q.1.flatMap (rowSeed q.2)
  rw [keeps_seed]

theorem trim_idempotent (q : Query) : trim (trim q) = trim q := by
  apply Prod.ext
  · change ((q.1.filter (keep q.2 (seed q))).filter (keep q.2 (seed (trim q)))) =
      q.1.filter (keep q.2 (seed q))
    rw [seed_unchanged,List.filter_filter]
    simp
  · rfl

theorem trim_models {q : Query} {a : Nat → Bool}
    (hi : a q.2.1 = true) (lo : a q.2.2 = false) : Source (trim q).1 a ↔ Source q.1 a := by
  constructor
  · intro short
    have frame := seed_admits hi lo (fun t ht f binary =>
      short t (List.mem_filter.mpr ⟨ht,by simp [keep,binary]⟩))
    intro t ht
    by_cases retained : keep q.2 (seed q) t = true
    · exact short t (List.mem_filter.mpr ⟨ht,retained⟩)
    · have bad : canFail (seed q) t ≠ true := by
        intro failure
        cases binary : Separator.GroundRows.rowReport q.2 t <;> simp [keep,binary,failure] at retained
      by_contra no
      exact bad ((canFail_exact (seed_width q) t).mpr ⟨a,frame,no⟩)
  · exact fun original t ht => original t (List.mem_filter.mp ht).1

theorem trim_pinned (q : Query) : Pinned (trim q) ↔ Pinned q := by
  constructor <;> rintro ⟨a,model,hi,lo⟩
  · exact ⟨a,(trim_models (q := q) hi lo).mp model,hi,lo⟩
  · exact ⟨a,(trim_models (q := q) hi lo).mpr model,hi,lo⟩

def solve (cap : Nat) (q : Query) : Option Bool :=
  match Components.solve cap (trim q) with
  | some b => some b
  | none => Race.solve cap q

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool}
    (hit : solve cap q = some answer) : answer = true ↔ Pinned q := by
  cases h : Components.solve cap (trim q) with
  | none => exact Race.solve_sound (by simpa [solve,h] using hit)
  | some b =>
    have eq : b = answer := by simpa [solve,h] using hit
    rw [← eq]
    exact (Components.solve_sound h).trans (trim_pinned q)

theorem retains {cap : Nat} {q : Query} {answer : Bool}
    (old : Race.solve cap q = some answer) : solve cap q = some answer := by
  cases next : Components.solve cap (trim q) with
  | none => simpa [solve,next] using old
  | some b =>
    have same := Bool.eq_iff_iff.mpr (((Components.solve_sound next).trans (trim_pinned q)).trans
      (Race.solve_sound old).symm)
    simp [solve,next,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim
