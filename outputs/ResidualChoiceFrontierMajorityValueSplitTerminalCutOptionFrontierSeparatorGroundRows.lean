import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinaryCoverage
import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBinary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundRows

open SignedSharing (Form Triple Source rowHolds)
open IncidentEquality (Projection)
open IncidentEquality.Batch (lookup)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1400000

theorem groundBefore_visible {pins : Ports.Ends} {ks : List Nat} {f : Form} {t : Triple}
    (used : t ∈ groundBefore pins ks f) {x : Nat} (occurs : x ∈ Pivot.rowNames t) :
    x ∈ ks ∨ x = pins.1 ∨ x = pins.2 := by
  have rejects := List.all_eq_true.mp (List.mem_filter.mp used).2 x occurs
  by_cases inside : x ∈ ks
  · exact Or.inl inside
  · refine Or.inr (by
      by_contra different
      obtain ⟨hi,lo⟩ := not_or.mp different
      have keep : retained pins ks x = true := retained_exact.mpr ⟨⟨hi,lo⟩,inside⟩
      simp [keep] at rejects)

theorem grounded_exact {q : Query} {ks : List Nat} (unique : ks.Nodup)
    (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) {a : Nat → Bool}
    (yes : a q.2.1 = true) (no : a q.2.2 = false) :
    let f := groundBefore q.2 ks q.1
    let ns := LocalScope.scope ks f
    Pinned (conditioned (f,q.2) ns (ns.map a)) ↔ Source f a := by
  intro f ns
  rw [← LocalScope.conditioned_scope (q := (f,q.2)) unique hi lo a]
  constructor
  · rintro ⟨b,model,bTrue,bFalse⟩
    let ρ := lookup (labels q.2 ks (ks.map a))
    let p := conditioned (f,q.2) ks (ks.map a)
    have view : Projection (f,q.2) p ρ := ⟨rfl,rfl⟩
    have newPins : p.2 = q.2 := conditioned_pins hi lo _
    change b p.2.1 = true at bTrue
    change b p.2.2 = false at bFalse
    rw [newPins] at bTrue bFalse
    intro t used
    apply (Ports.row_congr (a := b ∘ ρ) (b := a) ?_).mp ((view.source_exact b).mp model t used)
    intro x occurs
    change b (lookup (labels q.2 ks (ks.map a)) x) = a x
    rw [lookup_model_word q.2 unique]
    rcases groundBefore_visible used occurs with inside | fixed | fixed
    · rw [ite_eq_left inside]
      cases a x <;> simp [port,bTrue,bFalse]
    · subst x
      rw [ite_eq_right hi,bTrue,yes]
    · subst x
      rw [ite_eq_right lo,bFalse,no]
  · intro model
    exact conditioned_model model yes no

theorem layout_spec {q : Query} {ks : List Nat} (unique : ks.Nodup)
    (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) :
    Pinned q ↔ ∃ a : Nat → Bool, a q.2.1 = true ∧ a q.2.2 = false ∧
      Source (Shared.layout q ks).2.2.1 a ∧
      ∀ f ∈ (Shared.layout q ks).2.2.2, let ns := LocalScope.scope ks f
        Pinned (conditioned (f,q.2) ns (ns.map a)) := by
  rw [LocalScope.pieces_exact unique hi lo]
  apply exists_congr
  intro a
  refine and_congr_right (fun yes => and_congr_right (fun no => ?_))
  unfold LocalScope.pieces
  rw [List.forall_mem_cons]
  exact and_congr (grounded_exact unique hi lo yes no) Iff.rfl

def anchorState (pins : Ports.Ends) : Anchors.State := (([],pins),[])

/-- Substitute the fixed values in this row, then merge repeated literals. -/
def rowFormula (pins : Ports.Ends) (t : Triple) : CNF Nat :=
  (Anchors.rowResidual (anchorState pins) t).map List.dedup

def rowReport (pins : Ports.Ends) (t : Triple) : Option (CNF Nat) :=
  let f := rowFormula pins t
  if Anchors.narrow f then some f else none

theorem rowFormula_exact (pins : Ports.Ends) (t : Triple) (a : Nat → Bool)
    (yes : a pins.1 = true) (no : a pins.2 = false) :
    (rowFormula pins t).eval a = true ↔ rowHolds t a := by
  have known : Anchors.Respect (anchorState pins).2 a := by
    intro _ h
    exact (List.not_mem_nil h).elim
  rw [← Anchors.rowResidual_exact (anchorState pins) a known yes no t]
  simp only [rowFormula,CNF.eval_eq_true_iff,List.forall_mem_map,
    Cslib.Logic.PL.Clause.eval_eq_true_iff,List.mem_dedup]

theorem rowReport_spec {pins : Ports.Ends} {t : Triple} {g : CNF Nat}
    (found : rowReport pins t = some g) : (∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a : Nat → Bool, a pins.1 = true → a pins.2 = false → (g.eval a = true ↔ rowHolds t a) := by
  change (if Anchors.narrow (rowFormula pins t) then some (rowFormula pins t) else none) = some g at found
  split at found
  · rename_i narrow
    obtain rfl := (Option.some.inj found).symm
    exact ⟨Anchors.narrow_exact.mp narrow, rowFormula_exact pins t⟩
  · cases found

def groundReports (d : Shared.Layout) : List (Option (CNF Nat)) :=
  d.2.2.1.map (rowReport d.1)

def bodyReportsAt (width cap : Nat) (d : Shared.Layout) : List (Option (CNF Nat)) :=
  d.2.2.2.map (Binary.compilePieceAt width cap d.1 d.2.1)

def bodyReports (cap : Nat) (d : Shared.Layout) : List (Option (CNF Nat)) :=
  bodyReportsAt 2 cap d

def compileWithAt (encode : Ports.Ends → Triple → Option (CNF Nat))
    (width cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  let d := Shared.layout q (boundaryNames q candidates)
  Binary.assemble q.2 ((d.2.2.1.map (encode d.1)) ++ bodyReportsAt width cap d)

def compileWith (encode : Ports.Ends → Triple → Option (CNF Nat))
    (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  compileWithAt encode 2 cap q candidates

def compile (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  compileWith rowReport cap q candidates

section
attribute [local irreducible] rowReport Binary.compilePieceAt conditioned boundaryNames LocalScope.scope Shared.layout

theorem compileWithAt_spec {width k cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    {encode : Ports.Ends → Triple → Option (CNF Nat)} (units : 1 ≤ k) (enough : width ≤ k)
    (spec : ∀ {pins t sub}, encode pins t = some sub → (∀ r ∈ sub,r.length ≤ k) ∧
      ∀ a : Nat → Bool, a pins.1 = true → a pins.2 = false → (sub.eval a = true ↔ rowHolds t a))
    (hit : compileWithAt encode width cap q candidates = some g) :
    (∀ r ∈ g, r.length ≤ k) ∧ (g.Satisfiable ↔ Pinned q) := by
  let ks := boundaryNames q candidates
  let d := Shared.layout q ks
  let all := (d.2.2.1.map (encode q.2)) ++ (d.2.2.2.map (Binary.compilePieceAt width cap q.2 ks))
  have header : d.1 = q.2 ∧ d.2.1 = ks := by
    unfold d Shared.layout
    exact ⟨rfl,rfl⟩
  change Binary.assemble q.2 ((d.2.2.1.map (encode d.1)) ++
    d.2.2.2.map (Binary.compilePieceAt width cap d.1 d.2.1)) = some g at hit
  rw [header.1,header.2] at hit
  change Binary.assemble q.2 all = some g at hit
  have small (sub : CNF Nat) (used : some sub ∈ all) : ∀ r ∈ sub, r.length ≤ k := by
    rcases List.mem_append.mp used with ground | inner
    · obtain ⟨_,_,found⟩ := List.mem_map.mp ground
      exact (spec found).1
    · obtain ⟨_,_,found⟩ := List.mem_map.mp inner
      exact fun r inside => ((Binary.compilePieceAt_spec found).1 r inside).trans enough
  obtain ⟨limit,meaning⟩ := Binary.assemble_bounded_spec units hit small
  refine ⟨limit,?_⟩
  have unique : ks.Nodup := by
    unfold ks boundaryNames
    exact List.nodup_dedup _
  have hi : q.2.1 ∉ ks := fun h => (boundaryNames_exact.mp h).2.1 rfl
  have lo : q.2.2 ∉ ks := fun h => (boundaryNames_exact.mp h).2.2 rfl
  rw [layout_spec unique hi lo]
  apply exists_congr
  intro a
  rw [meaning]
  refine and_congr_right (fun yes => and_congr_right (fun no => ?_))
  constructor
  · intro valid
    refine ⟨?_,?_⟩
    · intro t used
      have listed : encode q.2 t ∈ all := List.mem_append_left _ (List.mem_map_of_mem used)
      obtain ⟨sub,found⟩ := Binary.assemble_present hit listed
      exact ((spec found).2 a yes no).mp (valid sub (found ▸ listed))
    · intro f used
      have listed : Binary.compilePieceAt width cap q.2 ks f ∈ all :=
        List.mem_append_right _ (List.mem_map_of_mem used)
      obtain ⟨sub,found⟩ := Binary.assemble_present hit listed
      exact ((Binary.compilePieceAt_spec found).2 a).mp (valid sub (found ▸ listed))
  · rintro ⟨ground,inner⟩ sub used
    rcases List.mem_append.mp used with fromGround | fromInner
    · obtain ⟨t,listed,found⟩ := List.mem_map.mp fromGround
      exact ((spec found).2 a yes no).mpr (ground t listed)
    · obtain ⟨f,listed,found⟩ := List.mem_map.mp fromInner
      exact ((Binary.compilePieceAt_spec found).2 a).mpr (inner f listed)

theorem compileWith_spec {k cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    {encode : Ports.Ends → Triple → Option (CNF Nat)} (enough : 2 ≤ k)
    (spec : ∀ {pins t sub}, encode pins t = some sub → (∀ r ∈ sub,r.length ≤ k) ∧
      ∀ a : Nat → Bool, a pins.1 = true → a pins.2 = false → (sub.eval a = true ↔ rowHolds t a))
    (hit : compileWith encode cap q candidates = some g) :
    (∀ r ∈ g, r.length ≤ k) ∧ (g.Satisfiable ↔ Pinned q) :=
  compileWithAt_spec ((by decide : 1 ≤ 2).trans enough) enough spec hit

theorem compile_spec {cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (hit : compile cap q candidates = some g) :
    (∀ r ∈ g, r.length ≤ 2) ∧ (g.Satisfiable ↔ Pinned q) :=
  compileWith_spec (Nat.le_refl 2) (fun hit => rowReport_spec hit) hit

end

def tryRows (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compile cap q candidates).map TwoSAT.solve

theorem tryRows_sound {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : tryRows cap q candidates = some b) : b = true ↔ Pinned q := by
  unfold tryRows at hit
  cases found : compile cap q candidates with
  | none => simp [found] at hit
  | some g =>
    have equal : TwoSAT.solve g = b := by simpa [found] using hit
    have spec := compile_spec found
    rw [← equal,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right spec.1,spec.2]

def selectGround (cap : Nat) (d : Shared.Layout) : List (Option (CNF Nat)) :=
  let gs := groundReports d
  if gs.all Option.isSome then gs else [Binary.compilePiece cap d.1 d.2.1 d.2.2.1]

def run (cap : Nat) (d : Shared.Layout) : Option Bool :=
  (Binary.assemble d.1 (selectGround cap d ++ bodyReports cap d)).map TwoSAT.solve

def solve (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  run cap (Shared.layout q (boundaryNames q candidates))

theorem solve_eq (cap : Nat) (q : Query) (candidates : List Nat) :
    solve cap q candidates =
      if (groundReports (Shared.layout q (boundaryNames q candidates))).all Option.isSome then
        tryRows cap q candidates else Binary.solve cap q candidates := by
  let d := Shared.layout q (boundaryNames q candidates)
  have header : d.1 = q.2 := rfl
  have old : Binary.pieceReports cap d = [Binary.compilePiece cap d.1 d.2.1 d.2.2.1] ++ bodyReports cap d := rfl
  change (Binary.assemble d.1
    ((if (groundReports d).all Option.isSome then groundReports d
      else [Binary.compilePiece cap d.1 d.2.1 d.2.2.1]) ++ bodyReports cap d)).map TwoSAT.solve =
    if (groundReports d).all Option.isSome then tryRows cap q candidates else Binary.solve cap q candidates
  by_cases ready : (groundReports d).all Option.isSome = true
  · rw [ite_eq_left ready,ite_eq_left ready,header]
    rfl
  · rw [ite_eq_right ready,ite_eq_right ready,← old,header]
    rfl

theorem solve_sound {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solve cap q candidates = some b) : b = true ↔ Pinned q := by
  rw [solve_eq] at hit
  split at hit
  · exact tryRows_sound hit
  · exact Binary.solve_sound hit

theorem tryRows_total {cap : Nat} {q : Query} {candidates : List Nat}
    (ground : ∀ out ∈ groundReports (Shared.layout q (boundaryNames q candidates)), ∃ g, out = some g)
    (body : ∀ out ∈ bodyReports cap (Shared.layout q (boundaryNames q candidates)), ∃ g, out = some g) :
    ∃ b, tryRows cap q candidates = some b := by
  obtain ⟨g,compiled⟩ : ∃ g, compile cap q candidates = some g :=
    Binary.assemble_total (fun r used => (List.mem_append.mp used).elim (ground r) (body r))
  exact ⟨TwoSAT.solve g,by rw [tryRows,compiled]; rfl⟩

theorem solve_preserves {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (prior : Binary.solve cap q candidates = some b) : solve cap q candidates = some b := by
  let d := Shared.layout q (boundaryNames q candidates)
  rw [solve_eq]
  change (if (groundReports d).all Option.isSome then tryRows cap q candidates else
    Binary.solve cap q candidates) = some b
  split
  · rename_i ready
    have ground : ∀ out ∈ groundReports d, ∃ g, out = some g := by
      intro out used
      have someOut := List.all_eq_true.mp ready _ used
      cases out with
      | none => contradiction
      | some g => exact ⟨g,rfl⟩
    have body : ∀ out ∈ bodyReports cap d, ∃ g, out = some g := by
      intro out used
      cases found : Binary.compile cap q candidates with
      | none => simp [Binary.solve,found] at prior
      | some g =>
        have compiled : Binary.assemble q.2 (Binary.pieceReports cap d) = some g := found
        have listed : out ∈ Binary.pieceReports cap d := List.mem_cons_of_mem _ used
        exact Binary.assemble_present compiled listed
    obtain ⟨a,tried⟩ := tryRows_total ground body
    have agrees : a = true ↔ b = true := (tryRows_sound tried).trans ((Binary.solve_sound prior).symm)
    have same : a = b := by
      cases a <;> cases b <;> simp_all
    exact same ▸ tried
  · exact prior

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundRows
