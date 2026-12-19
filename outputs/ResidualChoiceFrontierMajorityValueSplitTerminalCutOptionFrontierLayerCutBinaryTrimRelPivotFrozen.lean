import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotCoreNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Frozen

open SignedSharing (Form Triple)
open Pivot (mentions incident erase)
open Cslib.Logic.PL

set_option maxHeartbeats 1850000

abbrev Frame := CNF Nat × List Nat

def contributors (q : Query) : Form := q.1.filter fun t => !(rowSeed q.2 t).isEmpty

def frame (q : Query) : Frame :=
  (seed q,q.2.1 :: q.2.2 :: (Pivot.names (contributors q)).dedup)

def guards (d : Frame) (f : Form) (p : Nat) : Bool :=
  !d.2.contains p && allowed d.1 p (incident f p)

theorem guards_exact (d : Frame) (f : Form) (p : Nat) :
    guards d f p = true ↔ p ∉ d.2 ∧ allowed d.1 p (incident f p) = true := by
  simp [guards]

theorem guards_restrict {d : Frame} {large small : Form} {p : Nat} (sub : small ⊆ large)
    (can : guards d large p = true) : guards d small p = true := by
  obtain ⟨away,all⟩ := (guards_exact ..).mp can
  refine (guards_exact ..).mpr ⟨away,?_⟩
  have inside : incident small p ⊆ incident large p := by
    intro t used
    obtain ⟨live,focus⟩ := List.mem_filter.mp used
    exact List.mem_filter.mpr ⟨sub live,focus⟩
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp (List.all_eq_true.mp all r (inside hr)) s (inside hs)

private theorem empty_of_unprotected {q : Query} {p : Nat} (free : p ∉ (frame q).2)
    {t : Triple} (listed : t ∈ q.1) (on : mentions t p = true) : rowSeed q.2 t = [] := by
  cases h : rowSeed q.2 t with
  | nil => rfl
  | cons x xs =>
    have member : t ∈ contributors q := List.mem_filter.mpr ⟨listed,by simp [h]⟩
    have named : p ∈ Pivot.names (contributors q) := Pivot.mem_names.mpr ⟨t,member,on⟩
    exact (free (by simp [frame,named])).elim

private theorem erased_frame_equal {q : Query} {f : Form} {p : Nat}
    (within : f ⊆ q.1) (free : p ∉ (frame q).2) :
    seed (erase f p,q.2) = seed (f,q.2) := by
  have flatten : (erase f p).flatMap (rowSeed q.2) = f.flatMap (rowSeed q.2) := by
    induction f with
    | nil => rfl
    | cons t rest ih =>
      have later := ih (fun v hv => within (List.mem_cons_of_mem _ hv))
      cases on : mentions t p
      · simp [erase,on,show (rest.filter fun r => !mentions r p).flatMap (rowSeed q.2) =
          rest.flatMap (rowSeed q.2) from later]
      · have empty := empty_of_unprotected free (within List.mem_cons_self) on
        simp [erase,on,empty,show (rest.filter fun r => !mentions r p).flatMap (rowSeed q.2) =
          rest.flatMap (rowSeed q.2) from later]
  unfold seed
  rw [flatten]

theorem unprotected_test_exact {q : Query} {f : Form} {p : Nat}
    (within : f ⊆ q.1) (same : seed (f,q.2) = seed q) (free : p ∉ (frame q).2) :
    guards (frame q) f p = eligible (f,q.2) p := by
  have off0 : p ≠ q.2.1 := by intro eq; exact free (by simp [frame,eq])
  have off1 : p ≠ q.2.2 := by intro eq; exact free (by simp [frame,eq])
  have outside : seed (exterior (f,q.2) p) = seed q :=
    (erased_frame_equal within free).trans same
  change (!(frame q).2.contains p && allowed (seed q) p (incident f p)) =
    ((p != q.2.1 && p != q.2.2) && allowed (seed (exterior (f,q.2) p)) p (incident f p))
  rw [outside]
  simp [free,off0,off1]

def Closed (d : Frame) (f : Form) : Prop := ∀ p ∈ Pivot.names f, guards d f p = false

inductive Reach (d : Frame) (f : Form) : Form → Prop
  | here : Reach d f f
  | remove {g : Form} {p : Nat} (prior : Reach d f g) (live : p ∈ Pivot.names g)
      (safe : guards d g p = true) : Reach d f (erase g p)

private theorem erase_subset (f : Form) (p : Nat) : (erase f p).Sublist f := List.filter_sublist

theorem reachable_sublist {d : Frame} {f g : Form} (run : Reach d f g) : g.Sublist f := by
  induction run with
  | here => exact List.Sublist.refl _
  | @remove g p prior live safe ih => exact (erase_subset g p).trans ih

theorem reachable_frame {q : Query} {out : Form} (path : Reach (frame q) q.1 out) :
    seed (out,q.2) = seed q := by
  induction path with
  | here => rfl
  | @remove f p prior live safe ih =>
    rw [erased_frame_equal (reachable_sublist prior).subset ((guards_exact ..).mp safe).1,ih]

theorem reachable_pinned {q : Query} {out : Form} (path : Reach (frame q) q.1 out) :
    Pinned (out,q.2) ↔ Pinned q := by
  induction path with
  | here => rfl
  | @remove f p before listed safe ih =>
    obtain ⟨free,upper⟩ := (guards_exact ..).mp safe
    have off0 : p ≠ q.2.1 := by intro eq; exact free (by simp [frame,eq])
    have off1 : p ≠ q.2.2 := by intro eq; exact free (by simp [frame,eq])
    have frameEq : seed (exterior (f,q.2) p) = seed q :=
      reachable_frame (.remove before listed safe)
    have okay : eligible (f,q.2) p = true := by
      change (p != q.2.1 && p != q.2.2) && allowed (seed (exterior (f,q.2) p)) p (incident f p) = true
      rw [frameEq]
      simp [off0,off1,show allowed (seed q) p (incident f p) = true from upper]
    exact (exterior_pinned okay).trans ih

theorem keeps_closed_subformula {d : Frame} {f g stable : Form} (before : stable ⊆ f)
    (closed : Closed d stable) (path : Reach d f g) : stable ⊆ g := by
  induction path with
  | here => exact before
  | @remove current p prior live safe ih =>
    intro t used
    apply List.mem_filter.mpr
    refine ⟨ih used,?_⟩
    cases found : mentions t p
    · rfl
    · have witness : p ∈ Pivot.names stable := Pivot.mem_names.mpr ⟨t,used,found⟩
      have inherits := guards_restrict ih safe
      rw [closed p witness] at inherits
      contradiction

private theorem reach_filter {d : Frame} {f g : Form} (path : Reach d f g) :
    ∃ keep : Triple → Bool, g = f.filter keep := by
  induction path with
  | here => exact ⟨fun _ => true,by simp⟩
  | @remove current p prior live safe ih =>
    obtain ⟨keep,eq⟩ := ih
    exact ⟨_,by rw [erase,eq,List.filter_filter]⟩

theorem terminal_unique {d : Frame} {f g h : Form} (runG : Reach d f g) (runH : Reach d f h)
    (closeG : Closed d g) (closeH : Closed d h) : g = h := by
  have includes := keeps_closed_subformula (reachable_sublist runG).subset closeG runH
  have back := keeps_closed_subformula (reachable_sublist runH).subset closeH runG
  obtain ⟨chooseG,eqG⟩ := reach_filter runG
  obtain ⟨chooseH,eqH⟩ := reach_filter runH
  rw [eqG,eqH]
  apply List.filter_congr
  intro t live
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun yes => (List.mem_filter.mp (eqH ▸ includes (eqG.symm ▸ List.mem_filter.mpr ⟨live,yes⟩))).2,
    fun yes => (List.mem_filter.mp (eqG ▸ back (eqH.symm ▸ List.mem_filter.mpr ⟨live,yes⟩))).2⟩

def pick (d : Frame) (f : Form) : Option Nat :=
  (Pivot.names f).dedup.find? (guards d f)

def advance (d : Frame) (f : Form) : Form := (pick d f).elim f (erase f)

theorem advance_sublist (d : Frame) (f : Form) : (advance d f).Sublist f := by
  cases chosen : pick d f with
  | none => simp [advance,chosen]
  | some p => simpa [advance,chosen] using erase_subset f p

theorem pick_closed (d : Frame) (f : Form) : pick d f = none ↔ Closed d f := by
  simp only [pick,Closed,List.find?_eq_none,List.mem_dedup,Bool.eq_false_iff]

private theorem advance_strict {d : Frame} {f : Form} {p : Nat} (chosen : pick d f = some p) :
    (advance d f).length < f.length := by
  obtain ⟨r,listed,seen⟩ := Pivot.mem_names.mp (List.mem_dedup.mp (List.mem_of_find?_eq_some chosen))
  rw [advance,chosen,Option.elim_some,erase]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by simp [seen]⟩

theorem iterate_reachable (d : Frame) (f : Form) (rounds : Nat) : Reach d f ((advance d)^[rounds] f) := by
  induction rounds with
  | zero => exact .here
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases chosen : pick d ((advance d)^[n] f) with
    | none => simpa [advance,chosen] using ih
    | some p => exact (by
      rw [advance,chosen,Option.elim_some]
      exact .remove ih (List.mem_dedup.mp (List.mem_of_find?_eq_some chosen)) (List.find?_some chosen))

theorem iterate_closed (d : Frame) (rounds : Nat) {f : Form} (enough : f.length ≤ rounds) :
    Closed d ((advance d)^[rounds] f) := by
  apply (pick_closed ..).mp
  induction rounds generalizing f with
  | zero =>
    obtain rfl : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ n ih =>
    cases chosen : pick d f with
    | none =>
      have fixed : advance d f = f := by simp [advance,chosen]
      simpa only [Function.iterate_fixed fixed] using chosen
    | some p =>
      rw [Function.iterate_succ_apply]
      exact ih (by have shrinks := advance_strict chosen; omega)

def core (q : Query) : Query := (((advance (frame q))^[q.1.length] q.1),q.2)

theorem core_closed (q : Query) : Closed (frame q) (core q).1 :=
  iterate_closed (frame q) _ le_rfl

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q :=
  reachable_pinned (iterate_reachable (frame q) q.1 q.1.length)

theorem core_identifies_terminal {q : Query} {out : Form}
    (run : Reach (frame q) q.1 out) (closed : Closed (frame q) out) : (core q).1 = out :=
  terminal_unique (iterate_reachable (frame q) q.1 q.1.length) run (core_closed q) closed

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Frozen
