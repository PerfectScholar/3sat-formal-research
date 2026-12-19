import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivot
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimWireSeedNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

open SignedSharing (Form Triple)
open Cslib.Logic.PL

set_option maxHeartbeats 1700000

theorem seed_restrict {small large : Form} {pins : Ports.Ends} (sub : small ⊆ large) {a : Nat → Bool}
    (model : (seed (large,pins)).eval a = true) : (seed (small,pins)).eval a = true := by
  obtain ⟨hi,lo,body⟩ := seed_reads model
  exact seed_admits (q := (small,pins)) hi lo (fun r hr g fact => body r (sub hr) g fact)

theorem keep_restrict {small large : Form} {pins : Ports.Ends} (sub : small ⊆ large) {t : Triple}
    (keepLarge : keep pins (seed (large,pins)) t = true) : keep pins (seed (small,pins)) t = true := by
  cases narrow : Separator.GroundRows.rowReport pins t with
  | some f => simp [keep,narrow]
  | none =>
    rw [keep,narrow] at keepLarge ⊢
    obtain ⟨a,model,failure⟩ := (canFail_exact (seed_width (large,pins)) t).mp keepLarge
    exact (canFail_exact (seed_width (small,pins)) t).mpr ⟨a,seed_restrict sub model,failure⟩

theorem closed_trim_under_deletion {q r : Query} (sub : r.1.Sublist q.1) (pins : r.2 = q.2)
    (stable : trim q = q) : trim r = r := by
  rcases q with ⟨large,largePins⟩
  rcases r with ⟨small,smallPins⟩
  change smallPins = largePins at pins
  subst smallPins
  apply Prod.ext
  · apply List.filter_eq_self.mpr
    intro t keepSmall
    have big : t ∈ large := sub.subset keepSmall
    have kept : t ∈ (trim (large,largePins)).1 := by rw [stable]; exact big
    have keepLarge : keep largePins (seed (large,largePins)) t = true := (List.mem_filter.mp kept).2
    exact keep_restrict sub.subset keepLarge
  · rfl

theorem iterate_sublist (q : Query) (n : Nat) : ((step^[n]) q).1.Sublist q.1 := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

theorem iterate_pins (q : Query) (n : Nat) : ((step^[n]) q).2 = q.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_pins,ih]

theorem iterate_pinned (q : Query) (n : Nat) : Pinned ((step^[n]) q) ↔ Pinned q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_pinned,ih]

theorem iterate_pick_closed (n : Nat) {q : Query} (enough : q.1.length ≤ n) :
    pick ((step^[n]) q) = none := by
  induction n generalizing q with
  | zero =>
    obtain ⟨f,pins⟩ := q
    obtain rfl : f = [] := List.eq_nil_of_length_eq_zero (by simpa using enough)
    rfl
  | succ n ih =>
    cases chosen : pick q with
    | none =>
      have fixed : step q = q := by simp [step,chosen]
      simpa only [Function.iterate_fixed fixed] using chosen
    | some p =>
      rw [Function.iterate_succ_apply]
      have decrease := step_strict chosen
      exact ih (by omega)

theorem fixed_after_peeling {q : Query} (closed : trim q = q) (n : Nat) :
    trim ((step^[n]) q) = (step^[n]) q :=
  closed_trim_under_deletion (iterate_sublist q n) (iterate_pins q n) closed

theorem skip_repeated_trim {q : Query} (initial : trim q = q) (n : Nat) :
    ((fun q => step (trim q))^[n]) q = (step^[n]) q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,fixed_after_peeling initial n]

def core (q : Query) : Query :=
  let first := trim q
  (step^[first.1.length]) first

theorem core_closed (q : Query) : trim (core q) = core q ∧ pick (core q) = none :=
  ⟨fixed_after_peeling (trim_idempotent q) _,iterate_pick_closed _ le_rfl⟩

theorem core_matches_repeated_trim (q : Query) :
    ((fun q => step (trim q))^[(trim q).1.length]) (trim q) = core q :=
  skip_repeated_trim (trim_idempotent q) _

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q :=
  (iterate_pinned (trim q) _).trans (trim_pinned q)

def solve (cap : Nat) (q : Query) : Option Bool :=
  match Components.solve cap (core (WireSeed.enrich q)) with
  | some answer => some answer
  | none => WireSeed.solve cap q

theorem solve_sound {q : Query} {cap : Nat} {answer : Bool}
    (result : solve cap q = some answer) : answer = true ↔ Pinned q := by
  cases h : Components.solve cap (core (WireSeed.enrich q)) with
  | none => exact WireSeed.solve_sound (by simpa [solve,h] using result)
  | some value =>
    have eq : value = answer := by simpa [solve,h] using result
    rw [← eq]
    exact ((Components.solve_sound h).trans (core_pinned (WireSeed.enrich q))).trans (WireSeed.enrich_pinned q)

theorem retains {q : Query} {cap : Nat} {answer : Bool}
    (old : WireSeed.solve cap q = some answer) : solve cap q = some answer := by
  cases h : Components.solve cap (core (WireSeed.enrich q)) with
  | none => simpa [solve,h] using old
  | some value =>
    have sound := ((Components.solve_sound h).trans (core_pinned (WireSeed.enrich q))).trans (WireSeed.enrich_pinned q)
    have same := Bool.eq_iff_iff.mpr (sound.trans (WireSeed.solve_sound old).symm)
    simp [solve,h,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
