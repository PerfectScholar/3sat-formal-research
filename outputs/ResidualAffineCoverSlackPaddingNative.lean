import ResidualAffineCoverSlackPadding
import ResidualAffineDisjointCoverNative
import PvsNPNativeBridge

/-! The fixed-point promise still contains a width-preserving
polynomial image of ordinary 3-SAT. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 14500
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev R := encClause N
private abbrev G := XORSAT.encoding
private abbrev Q := encPair G (encList G)

def Narrow (f : CNF Nat) : Prop := ∀ c ∈ f,c.length ≤ 3

def fixed (f : CNF Nat) : Prop := Narrow f ∧ finishBoard (query f) = []

def fixedLanguage : Set (CNF Nat) := {f | fixed f ∧ f.Satisfiable}

def widthCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

theorem widthCheck_exact (f : CNF Nat) : widthCheck f = true ↔ Narrow f := by
  simp [widthCheck,Narrow,List.all_eq_true]

theorem padded_width {f : CNF Nat} (short : Narrow f) (r : Nat) : Narrow (padded r f) := by
  intro c used
  simp only [padded,lifted,CNF.relabel,units,List.mem_append] at used
  rcases used with upper | lower
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp upper
    simpa [Clause.relabel] using short d hd
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp lower
    simp

theorem padded_fixed {f : CNF Nat} (short : Narrow f) : fixed (padded 5 f) :=
  ⟨padded_width short 5,padding_fixed f⟩

def image (f : CNF Nat) : CNF Nat :=
  padded 5 (if widthCheck f then f else [[]])

theorem image_fixed (f : CNF Nat) : fixed (image f) := by
  apply padded_fixed
  by_cases h : widthCheck f = true
  · simpa only [h,ite_true] using (widthCheck_exact f).mp h
  · simp [h,Narrow]

theorem image_exact (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ ThreeSAT := by
  unfold image
  rw [padded_sat]
  change _ ↔ Narrow f ∧ f.Satisfiable
  by_cases h : widthCheck f = true
  · simp only [h,ite_true,(widthCheck_exact f).mp h,true_and]
  · have narrow : ¬ Narrow f := fun yes => h ((widthCheck_exact f).mpr yes)
    simp [h,narrow,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]

theorem lifted_poly (r : Nat) : ComputableInPolyTime (lifted r) C C :=
  CNF.computableInPolyTime_relabel (binary_add' (const (encOut := N) r) id')

theorem padded_poly (r : Nat) : ComputableInPolyTime (padded r) C C :=
  listAppend' (lifted_poly r) (const (units r))

theorem query_poly : ComputableInPolyTime query C Q :=
  (const ([] : AffineRows.Equations)).prod (map AffineClauseVolume.deny_poly)

theorem widthCheck_poly : ComputableInPolyTime widthCheck C B :=
  computableInPolyTime_all_length_le 3

attribute [local irreducible] padded widthCheck in
theorem image_poly : ComputableInPolyTime image C C := by
  unfold image
  exact (padded_poly 5).comp (widthCheck_poly.ite id' (const [[]]))

theorem fixedLanguage_npHard : NPHard C fixedLanguage := by
  have reduction : PolyTimeReducible C C ThreeSAT fixedLanguage :=
    ⟨image,image_poly,fun f => ⟨fun yes => ⟨image_fixed f,(image_exact f).mpr yes⟩,
      fun yes => (image_exact f).mp yes.2⟩⟩
  exact ThreeSAT_npHard.trans reduction

theorem P_eq_NP_of_fixed_solver (solver : AffineCoverLeaf.Query → Bool)
    (time : ComputableInPolyTime solver Q B)
    (correct : ∀ f : CNF Nat, fixed f → (solver (query f) = true ↔ AffineCoverLeaf.SAT (query f)))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let decideSource := solver ∘ query ∘ image
  have native : ComputableInPolyTime decideSource C B := time.comp (query_poly.comp image_poly)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideSource native _ enc
  intro f
  exact (correct (image f) (image_fixed f)).trans ((query_sat _).trans (image_exact _))

#print axioms widthCheck_exact
#print axioms padded_width
#print axioms padded_fixed
#print axioms image_fixed
#print axioms image_exact
#print axioms padded_poly
#print axioms query_poly
#print axioms widthCheck_poly
#print axioms image_poly
#print axioms fixedLanguage_npHard
#print axioms P_eq_NP_of_fixed_solver

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding
