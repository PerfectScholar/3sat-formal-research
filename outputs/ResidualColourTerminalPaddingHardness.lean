import ResidualColourTerminalPaddingNative
import ResidualColourTerminalPaddingNormalize
import ResidualColourBalancedPortBridge

namespace CanonicalResidual.ColourApexFold.TerminalPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev InputGraph := SquareParityPadding.InputGraph

def base (g : InputGraph) : Graph := CutFactor.prepare (SquareParityPadding.fromStandard g)

theorem base_scoped (g : InputGraph) : PairQuotient.ScopedEdges (base g) :=
  OnePortPeel.induced_scope _ _

theorem base_nodup (g : InputGraph) : (base g).1.Nodup := List.nodup_dedup _

theorem base_loopless (g : InputGraph) : ∀ x ∈ (base g).1,adjacent (base g) x x = false := by
  intro x used
  apply Bool.eq_false_iff.mpr
  intro edge
  have old := (induced_adjacent (g := SquareParityPadding.fromStandard g) used used).symm.trans edge
  have real : (x,x) ∈ (SquareParityPadding.fromStandard g).2 := (adjacent_iff.mp old).elim id id
  exact SquareParityPadding.fromStandard_loopless g (x,x) real rfl

def embed (g : InputGraph) : Graph := PairQuotient.normalize (pad (base g))

theorem embed_poly : ComputableInPolyTime embed encGraph encNetwork :=
  PairQuotient.normalize_poly.comp (pad_poly.comp (CutFactor.prepare_poly.comp SquareParityPadding.fromStandard_poly))

theorem embed_exact (g : InputGraph) : Colourable (embed g) 3 ↔ g ∈ ThreeColoring :=
  ((PairQuotient.normalize_exact _ 3).trans (pad_exact (base_scoped g))).trans
    ((CutFactor.prepare_exact _).trans (SquareParityPadding.fromStandard_exact g))

theorem embed_terminal (g : InputGraph) : BalancedPort.locate (embed g) = none :=
  BalancedPort.no_pair_split_terminal (pad_nodup (base_nodup g))
    ((normalize_no_pair_split _).mpr (pad_no_pair_split (base g)))

theorem embed_recovers (g : InputGraph) :
    ∃ out,Erase.scan (embed g) = some out ∧ out.1 = oldNames (base g) ∧
      (Colourable out 3 ↔ g ∈ ThreeColoring) := by
  obtain ⟨out,hit,names,colour⟩ := normalized_pad_recovers (base_scoped g)
  exact ⟨out,hit,names,colour.trans ((CutFactor.prepare_exact _).trans (SquareParityPadding.fromStandard_exact g))⟩

def TerminalGraph (g : Graph) : Prop :=
  g.1.Nodup ∧ PairQuotient.ScopedEdges g ∧ (∀ v,adjacent g v v = false) ∧
    BalancedPort.NoPairSplit g ∧ PairQuotient.normalize g = g

theorem embed_terminal_graph (g : InputGraph) : TerminalGraph (embed g) := by
  refine ⟨pad_nodup (base_nodup g),PairQuotient.normalize_scoped _,?_,
    (normalize_no_pair_split _).mpr (pad_no_pair_split (base g)),normalize_idempotent _⟩
  intro v
  by_cases live : v ∈ (pad (base g)).1
  · exact (PairQuotient.normalize_adjacent live live).trans (pad_loopless (base_loopless g) (base_scoped g) v)
  · apply Bool.eq_false_iff.mpr
    intro edge
    have used : (v,v) ∈ (embed g).2 := (adjacent_iff.mp edge).elim id id
    exact live (PairQuotient.normalize_scoped _ (v,v) used).1


def TerminalColourable : Set Graph := {g | TerminalGraph g ∧ Colourable g 3}

theorem terminal_reduction : PolyTimeReducible encGraph encNetwork ThreeColoring TerminalColourable := by
  refine ⟨embed,embed_poly,fun g => ?_⟩
  exact ⟨fun h => ⟨embed_terminal_graph g,(embed_exact g).mpr h⟩,fun h => (embed_exact g).mp h.2⟩

theorem terminal_npHard : NPHard encNetwork TerminalColourable :=
  ThreeColoring_npHard.trans terminal_reduction

theorem threeSAT_to_terminal : PolyTimeReducible encCNF encNetwork ThreeSAT TerminalColourable :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans terminal_reduction

theorem P_eq_NP_of_terminal_solver (solve : Graph → Bool)
    (fast : ComputableInPolyTime solve encNetwork encBool)
    (correct : ∀ g, TerminalGraph g → (solve g = true ↔ Colourable g 3))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ embed,fast.comp embed_poly,fun g =>
    ((correct (embed g) (embed_terminal_graph g)).trans (embed_exact g)).symm⟩

end CanonicalResidual.ColourApexFold.TerminalPadding
