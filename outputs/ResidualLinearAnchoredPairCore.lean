import ResidualLinearSevenAnchoredLearning
import ResidualTwoClauseBinaryConsequencesNative

/-! Test two wide rows at a time through one binary implication table. -/
namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (base base_width check_model check_poly)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
  (full wideRows learns learns_exact learns_poly)

set_option maxHeartbeats 800000

abbrev Frame := CNF Nat × CNF Nat

def Conflicts (p : Frame) : Prop :=
  ¬ p.1.Satisfiable ∨ ∃ r ∈ p.2, ∃ s ∈ p.2, ¬ (full (p.1,r,s)).Satisfiable

def blocks (p : Frame) : Bool :=
  let o := GuardImplicationTable.build p.1
  !ProjectedPins.Shared.check o [] || learns o p.2 []

theorem blocks_exact {p : Frame} (width : ∀ r ∈ p.1,r.length ≤ 2) :
    blocks p = true ↔ Conflicts p := by
  let o := GuardImplicationTable.build p.1
  have live : ProjectedPins.Shared.check o [] = true ↔ p.1.Satisfiable := by
    simpa [o,CNF.Satisfiable] using (check_model width ([] : Row))
  have pair (r s : Row) :
      (∀ a : Nat → Bool,(full (p.1,r,s)).eval a = true → Clause.eval a [] = true) ↔
        ¬ (full (p.1,r,s)).Satisfiable := by
    constructor
    · rintro impossible ⟨a,yes⟩
      exact Bool.false_ne_true (impossible a yes)
    · exact fun no a yes => (no ⟨a,yes⟩).elim
  have double : learns o p.2 [] = true ↔ p.1.Satisfiable ∧
      ∃ r ∈ p.2,∃ s ∈ p.2, ¬ (full (p.1,r,s)).Satisfiable := by
    simpa [o,CNF.Satisfiable,Clause.eval_nil,pair] using (learns_exact width p.2 ([] : Row))
  change (!ProjectedPins.Shared.check o [] || learns o p.2 []) = true ↔ _
  rw [Bool.or_eq_true_iff,double]
  by_cases sat : p.1.Satisfiable
  · simp [Conflicts,sat,live.mpr sat]
  · have no := Bool.eq_false_iff.mpr (fun hit => sat (live.mp hit))
    simp [Conflicts,sat,no]

theorem conflicts_sound {p : Frame} (blocked : Conflicts p) : ¬ (p.1 ++ p.2).Satisfiable := by
  rintro ⟨a,yes⟩
  have parts := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans yes)
  rcases blocked with no | ⟨r,hr,s,hs,no⟩
  · exact no ⟨a,parts.1⟩
  · have l := (CNF.eval_eq_true_iff ..).mp parts.2 r hr
    have m := (CNF.eval_eq_true_iff ..).mp parts.2 s hs
    apply no
    refine ⟨a,?_⟩
    simp [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,parts.1,l,m]

theorem conflicts_congr {p q : Frame} (sameBinary : ∀ r,r ∈ p.1 ↔ r ∈ q.1)
    (sameWide : ∀ r,r ∈ p.2 ↔ r ∈ q.2) : Conflicts p ↔ Conflicts q := by
  have baseSat : p.1.Satisfiable ↔ q.1.Satisfiable := by
    apply exists_congr
    intro a
    simp only [CNF.eval_eq_true_iff,sameBinary]
  have jointSat (r s : Row) : (full (p.1,r,s)).Satisfiable ↔ (full (q.1,r,s)).Satisfiable := by
    apply exists_congr
    intro a
    simp only [full,CNF.eval_eq_true_iff,List.mem_append,sameBinary]
  simp only [Conflicts,baseSat,sameWide,jointSat]

def blocked (f : CNF Nat) : Bool := blocks (base f,wideRows f)

theorem blocked_exact (f : CNF Nat) : blocked f = true ↔ Conflicts (base f,wideRows f) :=
  blocks_exact (base_width f)

theorem blocked_sound {f : CNF Nat} (hit : blocked f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  apply conflicts_sound ((blocked_exact f).mp hit)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
  have inF : r ∈ f := (List.mem_append.mp hr).elim
    (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
  exact (CNF.eval_eq_true_iff ..).mp model r inF

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev O := GuardImplicationTable.encOracle
private abbrev B := encBool
private abbrev S := encPair O C

attribute [local irreducible] GuardImplicationTable.build ProjectedPins.Shared.check learns ComputableInPolyTime in
set_option maxHeartbeats 1800000 in
theorem blocks_poly : ComputableInPolyTime blocks (encPair C C) B := by
  have init : ComputableInPolyTime (fun p : Frame => (GuardImplicationTable.build p.1,p.2)) (encPair C C) S :=
    (GuardImplicationTable.build_poly.comp (fst C C)).prod (snd C C)
  have first : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × CNF Nat =>
      !ProjectedPins.Shared.check p.1 []) S B :=
    bool_not.comp (check_poly.comp ((fst O C).prod (const (encOut := R) [])))
  have second : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × CNF Nat => learns p.1 p.2 []) S B :=
    learns_poly.comp ((id' (encIn := S)).prod (const (encOut := R) []))
  exact (bool_or' first second).comp init

theorem blocked_poly : ComputableInPolyTime blocked C B := by
  have short : ComputableInPolyTime base C C := filter (unary_le' (length_list L) (const 2))
  have long : ComputableInPolyTime wideRows C C := filter (unary_lt' (const 2) (length_list L))
  exact blocks_poly.comp (short.prod long)

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe
