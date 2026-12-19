import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPadding
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutReduction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Pins := encPair N N
private abbrev Q := encQuery

theorem padRows_count (f : Form) : (padRows f).length = 22 * f.length := by
  have namesCount (g : Form) : (names g).length = 3 * g.length := by
    induction g with
    | nil => rfl
    | cons r rs ih =>
      simp only [names,List.flatMap_cons,List.length_append,rowNames,List.length_cons,List.length_nil]
      change 3 + (names rs).length = 3 * (rs.length + 1)
      omega
  have blocksCount (ns : List Nat) : (ns.flatMap block).length = 7 * ns.length := by
    induction ns with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,block,List.length_map,cycle,List.length_cons,List.length_nil]
      omega
  simp only [padRows,List.length_append,List.length_map,blocksCount,namesCount]
  omega

theorem tag_poly : ComputableInPolyTime (fun x : Nat × Nat => tag x.1 x.2) Pins N :=
  binary_add' (binary_mul' (const 8) (fst N N)) (snd N N)

private theorem tagZero_poly : ComputableInPolyTime (fun v => tag v 0) N N :=
  tag_poly.comp (id'.prod (const 0))

private theorem originalRow_poly : ComputableInPolyTime (rename (fun v => tag v 0)) T T := by
  let r := snd N Pins
  exact (tagZero_poly.comp (fst N Pins)).prod
    ((tagZero_poly.comp r.fst').prod (tagZero_poly.comp r.snd'))

private theorem block_poly : ComputableInPolyTime block N F := by
  let v := fst N T
  let r := snd N T
  have x := tag_poly.comp (v.prod r.fst')
  have y := tag_poly.comp (v.prod r.snd'.fst')
  have z := tag_poly.comp (v.prod r.snd'.snd')
  exact mapWithInput (f := fun (v : Nat) (r : Triple) => rename (tag v) r) (const cycle)
    (x.prod (y.prod z))

theorem padRows_poly : ComputableInPolyTime padRows F F := by
  have all := flatMapWithInput (f := fun (_ : Form) (v : Nat) => block v) names_poly
    (block_poly.comp (snd F N))
  exact listAppend' (map originalRow_poly) all

theorem pad_poly : ComputableInPolyTime pad Q Q := by
  let pins := snd F Pins
  exact (padRows_poly.comp (fst F Pins)).prod
    ((tagZero_poly.comp pins.fst').prod (tagZero_poly.comp pins.snd'))

def ClosedPinned : Set Query := {q | pick q.1 q.2 = none ∧ Pinned q}

theorem padded_reduction : PolyTimeReducible Q Q PinnedProblem ClosedPinned :=
  ⟨pad,pad_poly,fun q => by simp [PinnedProblem,ClosedPinned,pad_closed,pad_pinned]⟩

theorem closed_npHard : NPHard Q ClosedPinned := pinned_npHard.trans padded_reduction

theorem P_eq_NP_of_closed_solver (solve : Query → Bool) (native : ComputableInPolyTime solve Q encBool)
    (spec : ∀ q,pick q.1 q.2 = none → (solve q = true ↔ Pinned q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_pinned_solver (solve ∘ pad) (native.comp pad_poly)
    (fun q => (spec (pad q) (pad_closed q)).trans (pad_pinned q)) enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot
