import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundContext
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinaryCoverage

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext

open SignedSharing (Form)
open Cslib.Logic.PL

set_option maxHeartbeats 1700000

section
attribute [local irreducible] Shared.layout boundaryNames formReport Binary.compilePieceAt

theorem compileAt_preserves {width cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (enough : 2 ≤ width) (prior : compile cap q candidates = some g) :
    compileAt width cap q candidates = some g := by
  let d := Shared.layout q (boundaryNames q candidates)
  let head := d.2.2.1.map (formReport d.1)
  let tail := d.2.2.2
  let priorRead := Binary.compilePieceAt 2 cap d.1 d.2.1
  let newRead := Binary.compilePieceAt width cap d.1 d.2.1
  change Binary.assemble q.2 (head ++ tail.map priorRead) = some g at prior
  change Binary.assemble q.2 (head ++ tail.map newRead) = some g
  have same : tail.map newRead = tail.map priorRead := by
    apply List.map_congr_left
    intro f used
    have listed : priorRead f ∈ head ++ tail.map priorRead :=
      List.mem_append_right _ (List.mem_map_of_mem used)
    obtain ⟨localReport,found⟩ := Binary.assemble_present prior listed
    exact Binary.compilePieceAt_eq_binary enough (Binary.compilePieceAt_fits found)
  rw [same]
  exact prior

theorem solveAt_preserves {width cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (enough : 2 ≤ width) (prior : solve cap q candidates = some b) :
    solveAt width cap q candidates = some b := by
  cases compiled : compile cap q candidates with
  | none => simp [solve,compiled] at prior
  | some g =>
    have retained := compileAt_preserves enough compiled
    simpa [solveAt,retained] using (show answer g = some b from by simpa [solve,compiled] using prior)

theorem compileAt_total_at_piece_size {width cap m : Nat} {q : Query} {candidates : List Nat}
    (room : 2^m ≤ cap)
    (fit : ∀ f ∈ (Shared.layout q (boundaryNames q candidates)).2.2.2,
      (LocalScope.scope (boundaryNames q candidates) f).length ≤ width ∧ f.length ≤ m) :
    ∃ g, compileAt width cap q candidates = some g := by
  let ks := boundaryNames q candidates
  let d := Shared.layout q ks
  have header : d.1 = q.2 ∧ d.2.1 = ks := by
    unfold d Shared.layout
    exact ⟨rfl,rfl⟩
  change ∃ g, Binary.assemble q.2
    ((d.2.2.1.map (formReport d.1)) ++ d.2.2.2.map (Binary.compilePieceAt width cap d.1 d.2.1)) = some g
  rw [header.1,header.2]
  apply Binary.assemble_total
  intro out used
  rcases List.mem_append.mp used with ground | body
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp ground
    exact ⟨GroundRows.rowFormula q.2 t,by unfold formReport; rfl⟩
  · obtain ⟨f,inBody,rfl⟩ := List.mem_map.mp body
    exact Binary.compilePieceAt_total_at_rows (fit f inBody).1 (fit f inBody).2 room

end

theorem three_readings_bound {cap : Nat} {pins : Ports.Ends} {f : Form} {ns : List Nat}
    (fit : ns.length ≤ 3) : (Binary.readingsAt 3 cap pins f ns).length ≤ 8 := by
  rw [Binary.readingsAt_count fit]
  exact Nat.pow_le_pow_right (by decide) fit

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext
