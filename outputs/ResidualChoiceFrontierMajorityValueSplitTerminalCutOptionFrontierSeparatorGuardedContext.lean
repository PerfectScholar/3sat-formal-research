import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorInteriorContext
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorPatternGuardNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GuardedContext

open SignedSharing (Form Source)
open Cslib.Logic.PL

set_option maxHeartbeats 1900000

def short (d : Shared.Layout) (f : Form) : Bool :=
  (LocalScope.scope d.2.1 f).length ≤ 2

def shortBodies (d : Shared.Layout) : List Form := d.2.2.2.filter (short d)

def wideBodies (d : Shared.Layout) : List Form := d.2.2.2.filter fun f => !short d f

def seed (cap : Nat) (d : Shared.Layout) : Option (CNF Nat) :=
  Binary.assemble d.1 ((shortBodies d).map (Binary.compilePiece cap d.1 d.2.1))

def expand (cap : Nat) (d : Shared.Layout) (base : CNF Nat) : Option (CNF Nat) :=
  Binary.assemble d.1 (some base :: ((d.2.2.1.map (GroundContext.formReport d.1)) ++
    (wideBodies d).map (PatternGuard.compilePiece 3 cap base d.1 d.2.1)))

def run (cap : Nat) (d : Shared.Layout) : Option (CNF Nat) :=
  (seed cap d).bind (expand cap d)

def compile (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  run cap (Shared.layout q (boundaryNames q candidates))

def extendsPiece (d : Shared.Layout) (f : Form) (a : Nat → Bool) : Prop :=
  let ns := LocalScope.scope d.2.1 f
  Pinned (conditioned (f,d.1) ns (ns.map a))

section
attribute [local irreducible] shortBodies wideBodies LocalScope.scope conditioned Binary.compilePiece
  PatternGuard.compilePiece GroundRows.rowFormula

theorem seed_spec {cap : Nat} {d : Shared.Layout} {base : CNF Nat} (hit : seed cap d = some base) :
    (∀ r ∈ base,r.length ≤ 2) ∧ ∀ a : Nat → Bool, base.eval a = true ↔
      a d.1.1 = true ∧ a d.1.2 = false ∧ ∀ f ∈ shortBodies d,extendsPiece d f a := by
  let reports := (shortBodies d).map (Binary.compilePiece cap d.1 d.2.1)
  change Binary.assemble d.1 reports = some base at hit
  have width (sub : CNF Nat) (used : some sub ∈ reports) : ∀ r ∈ sub,r.length ≤ 2 := by
    obtain ⟨_,_,found⟩ := List.mem_map.mp used
    exact (Binary.compilePiece_spec found).1
  obtain ⟨narrow,meaning⟩ := Binary.assemble_spec hit width
  refine ⟨narrow,fun a => (meaning a).trans ?_⟩
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro all f used
    have member : Binary.compilePiece cap d.1 d.2.1 f ∈ reports := List.mem_map_of_mem used
    obtain ⟨sub,emitted⟩ := Binary.assemble_present hit member
    exact ((Binary.compilePiece_spec emitted).2 a).mp (all sub (emitted ▸ member))
  · intro all sub used
    obtain ⟨f,kept,emitted⟩ := List.mem_map.mp used
    exact ((Binary.compilePiece_spec emitted).2 a).mpr (all f kept)

theorem expand_spec {cap : Nat} {d : Shared.Layout} {base g : CNF Nat}
    (small : ∀ r ∈ base,r.length ≤ 2) (hit : expand cap d base = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ ∀ a : Nat → Bool, g.eval a = true ↔
      a d.1.1 = true ∧ a d.1.2 = false ∧ base.eval a = true ∧ Source d.2.2.1 a ∧
      ∀ f ∈ wideBodies d, extendsPiece d f a := by
  let ground := d.2.2.1.map (GroundContext.formReport d.1)
  let wide := (wideBodies d).map (PatternGuard.compilePiece 3 cap base d.1 d.2.1)
  let all := some base :: (ground ++ wide)
  change Binary.assemble d.1 all = some g at hit
  have width (sub : CNF Nat) (used : some sub ∈ all) : ∀ r ∈ sub,r.length ≤ 3 := by
    rcases List.mem_cons.mp used with same | rest
    · obtain rfl := Option.some.inj same
      exact fun r h => (small r h).trans (by decide)
    · rcases List.mem_append.mp rest with fromGround | fromWide
      · obtain ⟨t,_,same⟩ := List.mem_map.mp fromGround
        obtain rfl := (Option.some.inj same).symm
        exact GroundContext.rowFormula_width d.1 t
      · obtain ⟨_,_,reported⟩ := List.mem_map.mp fromWide
        exact (PatternGuard.compilePiece_spec small reported).1
  obtain ⟨narrow,meaning⟩ := Binary.assemble_bounded_spec (by decide : 1 ≤ 3) hit width
  refine ⟨narrow,fun a => (meaning a).trans ?_⟩
  refine and_congr_right (fun yes => and_congr_right (fun no => ?_))
  constructor
  · intro ok
    have b : base.eval a = true := ok base List.mem_cons_self
    refine ⟨b,?_,?_⟩
    · intro t used
      have listed : some (GroundRows.rowFormula d.1 t) ∈ all :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := GroundContext.formReport d.1) used))
      exact (GroundRows.rowFormula_exact d.1 t a yes no).mp (ok _ listed)
    · intro f used
      have listed : PatternGuard.compilePiece 3 cap base d.1 d.2.1 f ∈ all :=
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem used))
      obtain ⟨sub,compiled⟩ := Binary.assemble_present hit listed
      exact ((PatternGuard.compilePiece_spec small compiled).2 a b).mp (ok sub (compiled ▸ listed))
  · rintro ⟨b,rows,locals⟩ sub used
    rcases List.mem_cons.mp used with same | rest
    · obtain rfl := Option.some.inj same
      exact b
    · rcases List.mem_append.mp rest with fromGround | fromWide
      · obtain ⟨t,whereRow,same⟩ := List.mem_map.mp fromGround
        obtain rfl := (Option.some.inj same).symm
        exact (GroundRows.rowFormula_exact d.1 t a yes no).mpr (rows t whereRow)
      · obtain ⟨f,whereBody,compiled⟩ := List.mem_map.mp fromWide
        exact ((PatternGuard.compilePiece_spec small compiled).2 a b).mpr (locals f whereBody)

end

theorem compile_spec {cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (hit : compile cap q candidates = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ (g.Satisfiable ↔ Pinned q) := by
  let ks := boundaryNames q candidates
  let d := Shared.layout q ks
  change (seed cap d).bind (expand cap d) = some g at hit
  cases found : seed cap d with
  | none => simp [found] at hit
  | some base =>
    have expanded : expand cap d base = some g := by simpa [found] using hit
    obtain ⟨small,seedMeaning⟩ := seed_spec found
    obtain ⟨width,meaning⟩ := expand_spec small expanded
    refine ⟨width,?_⟩
    have unique : ks.Nodup := List.nodup_dedup _
    have hi : q.2.1 ∉ ks := fun h => (boundaryNames_exact.mp h).2.1 rfl
    have lo : q.2.2 ∉ ks := fun h => (boundaryNames_exact.mp h).2.2 rfl
    rw [GroundRows.layout_spec unique hi lo]
    apply exists_congr
    intro a
    change g.eval a = true ↔ a d.1.1 = true ∧ a d.1.2 = false ∧ Source d.2.2.1 a ∧
      ∀ f ∈ d.2.2.2, extendsPiece d f a
    rw [meaning a,seedMeaning a]
    refine and_congr_right (fun yes => and_congr_right (fun no => ?_))
    constructor
    · rintro ⟨⟨_,_,narrow⟩,ground,wide⟩
      refine ⟨ground,fun f used => ?_⟩
      cases b : short d f
      · exact wide f (List.mem_filter.mpr ⟨used, by simp [b]⟩)
      · exact narrow f (List.mem_filter.mpr ⟨used,b⟩)
    · rintro ⟨ground,all⟩
      exact ⟨⟨yes,no,fun f used => all f (List.mem_filter.mp used).1⟩,ground,
        fun f used => all f (List.mem_filter.mp used).1⟩

def solve (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compile cap q candidates).bind GroundContext.answer

theorem solve_sound {cap : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solve cap q candidates = some b) : b = true ↔ Pinned q := by
  cases out : compile cap q candidates with
  | none => simp [solve,out] at hit
  | some g =>
    have answer : GroundContext.answer g = some b := by simpa [solve,out] using hit
    exact (GroundContext.answer_sound answer).trans (compile_spec out).2

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GuardedContext
