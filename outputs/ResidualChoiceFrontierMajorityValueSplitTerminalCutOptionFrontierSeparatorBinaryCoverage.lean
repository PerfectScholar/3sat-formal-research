import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary

open SignedSharing (Form)
open Cslib.Complexity

set_option maxHeartbeats 1200000

section
attribute [local irreducible] LocalScope.scope LocalScope.pieces conditioned Shared.layout boundaryNames
  casesAt Dominance.solve compilePieceAt compilePiece

theorem compilePieceAt_total {width cap : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    (small : (LocalScope.scope ks f).length ≤ width)
    (done : ∀ w ∈ casesAt width (LocalScope.scope ks f), ∃ b,
      Dominance.solve cap (conditioned (f,pins) (LocalScope.scope ks f) w) = some b) :
    ∃ g, compilePieceAt width cap pins ks f = some g := by
  let ns := LocalScope.scope ks f
  let tab := readingsAt width cap pins f ns
  have ready : tab.all (fun r => r.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro entry used
    obtain ⟨w,atWord,rfl⟩ := List.mem_map.mp used
    obtain ⟨b,answer⟩ := done w atWord
    change (Dominance.solve cap (conditioned (f,pins) ns w)).isSome = true
    exact congrArg Option.isSome answer
  unfold compilePieceAt
  rw [ite_eq_left small]
  change ∃ g, summarize ns tab = some g
  unfold summarize
  rw [ite_eq_left ready]
  exact ⟨_,rfl⟩

theorem compilePiece_total {cap : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    (small : (LocalScope.scope ks f).length ≤ 2)
    (done : ∀ w ∈ casesAt 2 (LocalScope.scope ks f), ∃ b,
      Dominance.solve cap (conditioned (f,pins) (LocalScope.scope ks f) w) = some b) :
    ∃ g, compilePiece cap pins ks f = some g := by
  unfold compilePiece
  exact compilePieceAt_total small done

theorem compilePieceAt_total_at_rows {width cap m : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    (small : (LocalScope.scope ks f).length ≤ width) (size : f.length ≤ m) (room : 2^m ≤ cap) :
    ∃ g, compilePieceAt width cap pins ks f = some g := by
  refine compilePieceAt_total small (fun w _ => Components.local_total ?_)
  let p := conditioned (f,pins) (LocalScope.scope ks f) w
  have len : p.1.length = f.length := by
    unfold p conditioned IncidentEquality.Batch.renameQuery
    exact List.length_map _
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Components.prepared_length p).trans (len.trans_le size))).trans room

theorem solve_total {cap : Nat} {q : Query} {candidates : List Nat}
    (fit : ∀ f ∈ LocalScope.pieces (Shared.layout q (boundaryNames q candidates)),
      (LocalScope.scope (boundaryNames q candidates) f).length ≤ 2)
    (done : ∀ f ∈ LocalScope.pieces (Shared.layout q (boundaryNames q candidates)),
      let ns := LocalScope.scope (boundaryNames q candidates) f
      ∀ w ∈ casesAt 2 ns, ∃ b, Dominance.solve cap (conditioned (f,q.2) ns w) = some b) :
    ∃ b, solve cap q candidates = some b := by
  let ks := boundaryNames q candidates
  let d := Shared.layout q ks
  have header : d.1 = q.2 ∧ d.2.1 = ks := by
    unfold d Shared.layout
    exact ⟨rfl,rfl⟩
  have ready : (pieceReports cap d).all Option.isSome = true := by
    unfold pieceReports
    rw [header.1,header.2]
    apply List.all_eq_true.mpr
    intro answer used
    obtain ⟨f,atPiece,rfl⟩ := List.mem_map.mp used
    obtain ⟨g,answer⟩ := compilePiece_total (fit f atPiece) (done f atPiece)
    exact congrArg Option.isSome answer
  unfold solve compile assemble
  change ∃ b, ((if (pieceReports cap d).all Option.isSome then
    some ([(q.2.1,true)] :: [(q.2.2,false)] :: (pieceReports cap d).flatMap (fun r => r.getD []))
    else none).map TwoSAT.solve) = some b
  rw [ite_eq_left ready]
  exact ⟨_,rfl⟩

theorem solve_total_at_piece_size {cap m : Nat} {q : Query} {candidates : List Nat}
    (room : 2^m ≤ cap)
    (fit : ∀ f ∈ LocalScope.pieces (Shared.layout q (boundaryNames q candidates)),
      (LocalScope.scope (boundaryNames q candidates) f).length ≤ 2)
    (size : ∀ f ∈ LocalScope.pieces (Shared.layout q (boundaryNames q candidates)), f.length ≤ m) :
    ∃ b, solve cap q candidates = some b := by
  refine solve_total fit (fun f used w _ => Components.local_total ?_)
  let p := conditioned (f,q.2) (LocalScope.scope (boundaryNames q candidates) f) w
  have len : p.1.length = f.length := by
    unfold p conditioned IncidentEquality.Batch.renameQuery
    exact List.length_map _
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Components.prepared_length p).trans (len.trans_le (size f used)))).trans room

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary
