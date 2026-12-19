import ResidualPureSweep
import ResidualClosedComponentSqueezePort
import ResidualClosedComponentSaturation

/-! Pure-literal preparation preserves the two tests at every surviving pocket boundary. -/
namespace CanonicalResidual.PureSweep

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open SemanticSupport.NeutralFlood (Fits pinned)
open ClosedComponentSqueeze.Saturation (normalize_live normalize_live_source)

set_option maxHeartbeats 1500000

private theorem names_of_subset {f g : CNF Nat} (subset : g ⊆ f) : g.vars ⊆ f.vars := by
  intro v seen
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
  exact CNF.mem_vars.mpr ⟨r,subset hr,b,hl⟩

private theorem locals_of_subset {f g : CNF Nat} (subset : g ⊆ f) (area : Names) :
    localRows g area ⊆ localRows f area := by
  intro r hr
  obtain ⟨previous,l,hl,inside⟩ := mem_local.mp hr
  exact mem_local.mpr ⟨subset previous,l,hl,inside⟩

theorem sweep_local (f : CNF Nat) (area : Names) (a : Nat → Bool) :
    (localRows (sweep f) area).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∈ (sweep f).vars,b v = a v) ∧ (localRows f area).eval b = true := by
  have commutes : localRows (sweep f) area = (localRows f area).filter (keep f) := by
    simp only [localRows,sweep,List.filter_filter,Bool.and_comm]
  constructor
  · intro model
    exact ⟨repair f a,fun _ h => repair_agrees a h,
      lift_subformula (fun _ h => (mem_local.mp h).1) (commutes ▸ model)⟩
  · rintro ⟨b,agrees,good⟩
    have localScope : (localRows (sweep f) area).vars ⊆ (sweep f).vars :=
      names_of_subset (fun _ h => (mem_local.mp h).1)
    rw [CNF.eval_congr (τ := b) (fun v live => (agrees v (localScope live)).symm)]
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp good r (locals_of_subset (sweep_sublist f).subset area hr))

theorem prepare_local (f : CNF Nat) (area : Names) (a : Nat → Bool) :
    (localRows (prepare f) area).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∈ (prepare f).vars,b v = a v) ∧ (localRows f area).eval b = true := by
  have iterate (n : Nat) (a : Nat → Bool) :
      (localRows (sweep^[n] f) area).eval a = true ↔
        ∃ b : Nat → Bool,(∀ v ∈ (sweep^[n] f).vars,b v = a v) ∧ (localRows f area).eval b = true := by
    induction n generalizing a with
    | zero =>
      constructor
      · exact fun model => ⟨a,fun _ _ => rfl,model⟩
      · rintro ⟨b,agrees,model⟩
        have scope := names_of_subset (g := localRows f area) (fun _ h => (mem_local.mp h).1)
        exact (CNF.eval_congr (τ := b) (fun v h => (agrees v (scope h)).symm)).trans model
    | succ n ih =>
      let previous := sweep^[n] f
      rw [Function.iterate_succ_apply',sweep_local]
      have sub := names_of_subset (sweep_sublist previous).subset
      constructor
      · rintro ⟨mid,agrees,model⟩
        obtain ⟨b,back,old⟩ := (ih mid).mp model
        exact ⟨b,fun v live => (back v (sub live)).trans (agrees v live),old⟩
      · rintro ⟨b,agrees,old⟩
        exact ⟨b,agrees,(ih b).mpr ⟨b,fun _ _ => rfl,old⟩⟩
  exact iterate _ a

theorem prepare_pinned_sat {f : CNF Nat} {port : Nat} (still : port ∈ (prepare f).vars)
    (area : Names) (bit : Bool) :
    (pinned (prepare f) port area bit).Satisfiable ↔ (pinned f port area bit).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [pinned,CNF.eval_restrict] at model
    obtain ⟨b,agrees,good⟩ := (prepare_local f area (Function.update a port bit)).mp model
    have value : b port = bit := (agrees port still).trans (Function.update_self port bit a)
    exact ⟨b,by rwa [pinned,CNF.eval_restrict_of_eq value]⟩
  · rintro ⟨a,model⟩
    rw [pinned,CNF.eval_restrict] at model
    use a
    rw [pinned,CNF.eval_restrict]
    exact (prepare_local f area _).mpr ⟨_,fun _ _ => rfl,model⟩

private def liveArea (f : CNF Nat) (area : Names) : Names := area.filter f.distinctVars.contains

private theorem mem_live_area {f : CNF Nat} {area : Names} {v : Nat} :
    v ∈ liveArea f area ↔ v ∈ area ∧ v ∈ f.distinctVars := by
  simp [liveArea]

private theorem local_live_area (f : CNF Nat) (area : Names) :
    localRows f (liveArea f area) = localRows f area := by
  unfold localRows
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [TwoTerminal.touches_iff,TwoTerminal.touches_iff]
  constructor
  · rintro ⟨l,hl,inside⟩
    exact ⟨l,hl,(mem_live_area.mp inside).1⟩
  · rintro ⟨l,hl,inside⟩
    exact ⟨l,hl,mem_live_area.mpr ⟨inside,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)⟩⟩

private theorem closed_around_live_area {cap : Nat} {f : CNF Nat} {port : Nat} {area : Names}
    (fit : Fits cap f port area) (g : CNF Nat) (subset : g ⊆ f)
    {r : Clause Nat} (used : r ∈ localRows g (liveArea g area)) {l : Literal Nat} (hit : l ∈ r) :
    l.1 ∈ liveArea g area ∨ l.1 = port := by
  have inG : r ∈ g := (mem_local.mp used).1
  rw [local_live_area] at used
  rcases fit.2.2.2 r (locals_of_subset subset area used) l hit with inside | border
  · exact .inl (mem_live_area.mpr ⟨inside,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,inG,l.2,hit⟩)⟩)
  · exact .inr (border.elim id id)

theorem normalize_prepare_removes_forced_pocket {f : CNF Nat} {cap port : Nat} {area : Names}
    {bit : Bool} (fit : Fits cap f port area)
    (yes : (pinned f port area bit).Satisfiable) (no : ¬ (pinned f port area (!bit)).Satisfiable) :
    port ∉ (ClosedComponentSqueeze.normalize cap (prepare f)).vars ∧
      ∀ v ∈ area,v ∉ (ClosedComponentSqueeze.normalize cap (prepare f)).vars := by
  let g := prepare f
  let ready := liveArea g area
  have subset : g ⊆ f := (prepare_sublist f).subset
  have size : ready.length ≤ cap := (List.length_filter_le ..).trans fit.2.2.1
  have active {v : Nat} (inside : v ∈ area) (live : v ∈ (ClosedComponentSqueeze.normalize cap g).vars) :
      v ∈ ready :=
    mem_live_area.mpr ⟨inside,CNF.mem_distinctVars.mpr (normalize_live_source live)⟩
  by_cases still : port ∈ g.vars
  · have compare (b : Bool) : (pinned g port ready b).Satisfiable ↔ (pinned f port area b).Satisfiable := by
      unfold pinned
      rw [local_live_area]
      exact prepare_pinned_sat still area b
    have notOther : ¬ (pinned g port ready (!bit)).Satisfiable := fun bad => no ((compare (!bit)).mp bad)
    have nonempty : ready ≠ [] := by
      intro nil
      apply notOther
      have leaves : localRows g ready = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ h => by
        obtain ⟨_,l,_,inside⟩ := mem_local.mp h
        exact List.not_mem_nil (nil ▸ inside)
      rw [pinned,leaves]
      exact ⟨fun _ => false,rfl⟩
    have fits : Fits cap g port ready := by
      refine ⟨nonempty,fun hit => fit.2.1 (mem_live_area.mp hit).1,size,?_⟩
      intro r hr l hl
      exact (closed_around_live_area fit g subset hr hl).imp_right Or.inl
    obtain ⟨off,privates⟩ := ClosedComponentSqueeze.normalize_removes_forced_pocket fits
      (fun _ hit => (mem_live_area.mp hit).2) ((compare bit).mpr yes) notOther
    exact ⟨off,fun v hv live => privates v (active hv live) live⟩
  · have closed (r : Clause Nat) (used : r ∈ localRows g ready) (l : Literal Nat) (onRow : l ∈ r) :
        l.1 ∈ ready :=
      (closed_around_live_area fit g subset used onRow).resolve_right (fun equal =>
        still (equal ▸ CNF.mem_vars.mpr ⟨r,(mem_local.mp used).1,l.2,onRow⟩))
    exact ⟨fun live => still (normalize_live_source live),fun v hv live =>
      ClosedComponentSqueeze.trim_removes_closed size closed v (active hv live) (normalize_live live)⟩

private def pocket : CNF Nat :=
  [[(0,false),(1,true)],[(0,false),(1,false)],[(0,true),(1,true),(2,true)]]

private def withLivePort : CNF Nat := pocket ++ [[(0,true),(3,true)],[(0,false),(3,false)]]

private theorem pocket_accepts_false : (pinned pocket 0 [1,2] false).Satisfiable :=
  ⟨fun v => v == 2,by decide⟩

private theorem pocket_rejects_true : ¬ (pinned pocket 0 [1,2] true).Satisfiable := by
  rintro ⟨a,good⟩
  have yes : a 1 = true := CNF.eval_eq_of_mem_singleton (by decide : [(1,true)] ∈ pinned pocket 0 [1,2] true) good
  have no : a 1 = false := CNF.eval_eq_of_mem_singleton (by decide : [(1,false)] ∈ pinned pocket 0 [1,2] true) good
  exact Bool.false_ne_true (no.symm.trans yes)

theorem surviving_boundary_control :
    0 ∈ (prepare withLivePort).vars ∧ 2 ∉ (prepare withLivePort).vars ∧
      (pinned (prepare withLivePort) 0 [1,2] false).Satisfiable ∧
      ¬ (pinned (prepare withLivePort) 0 [1,2] true).Satisfiable ∧
      0 ∉ (ClosedComponentSqueeze.normalize 2 (prepare withLivePort)).vars := by
  have still : 0 ∈ (prepare withLivePort).vars := by decide
  have fit : Fits 2 withLivePort 0 [1,2] := (SemanticSupport.NeutralFlood.layout_iff ..).mp (by decide)
  have same : ∀ b : Bool,pinned withLivePort 0 [1,2] b = pinned pocket 0 [1,2] b := by
    intro b
    cases b <;> decide
  have yes : (pinned withLivePort 0 [1,2] false).Satisfiable := by rw [same]; exact pocket_accepts_false
  have no : ¬ (pinned withLivePort 0 [1,2] true).Satisfiable := by rw [same]; exact pocket_rejects_true
  exact ⟨still,by decide,(prepare_pinned_sat still [1,2] false).mpr yes,
    fun bad => no ((prepare_pinned_sat still [1,2] true).mp bad),
    (normalize_prepare_removes_forced_pocket (bit := false) fit yes no).1⟩

theorem removed_boundary_control :
    0 ∉ (prepare pocket).vars ∧ ¬ (pinned pocket 0 [1,2] true).Satisfiable ∧
      (pinned (prepare pocket) 0 [1,2] true).Satisfiable ∧
      ∀ v ∈ [1,2],v ∉ (ClosedComponentSqueeze.normalize 2 (prepare pocket)).vars := by
  have fit : Fits 2 pocket 0 [1,2] := (SemanticSupport.NeutralFlood.layout_iff ..).mp (by decide)
  exact ⟨by decide,pocket_rejects_true,⟨fun _ => false,by decide⟩,
    (normalize_prepare_removes_forced_pocket (bit := false) fit pocket_accepts_false pocket_rejects_true).2⟩

end CanonicalResidual.PureSweep
