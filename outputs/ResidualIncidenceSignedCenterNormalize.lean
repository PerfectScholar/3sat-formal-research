import ResidualIncidenceSignedCenterGlobal
import ResidualIncidenceClauseSquarePrecheck
import ResidualSingletonScopeNative
import ResidualFourChoiceClauseInputNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

def signedTriple (r : Clause Nat) : Bool :=
  if r.length == 3 then r.dedup.length == 3 else false

theorem signed_triple_exact (r : Clause Nat) :
    signedTriple r = true ↔ r.length = 3 ∧ r.Nodup := by
  constructor
  · intro yes
    by_cases width : r.length = 3
    · have reduced : r.dedup.length = 3 := by simpa [signedTriple,width] using yes
      exact ⟨width,List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length (reduced.trans width.symm))⟩
    · simp [signedTriple,width] at yes
  · rintro ⟨length,unique⟩
    simp [signedTriple,length,List.dedup_eq_self.mpr unique]

def hasSignedTriple (f : CNF Nat) : Bool := f.any signedTriple

def solveSigned (f : CNF Nat) : Option Bool :=
  if hasSignedTriple f then none else solveSquareInput (build f)

theorem early_refusal_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    hasSignedTriple f = true ↔ solveSquareInput (build f) = none := by
  rw [hasSignedTriple,List.any_eq_true]
  constructor
  · rintro ⟨r,hr,detect⟩
    obtain ⟨length,unique⟩ := (signed_triple_exact r).mp detect
    cases result : solveSquareInput (build f) with
    | none => rfl
    | some b =>
      have repeatAt := (signed_decision_exact width).mp (by simp [result]) r hr length
      exact (repeatAt unique).elim
  · intro result
    by_contra no
    have ready : ∀ r ∈ f, r.length = 3 → ¬ r.Nodup :=
      fun r hr length unique => no ⟨r,hr,(signed_triple_exact r).mpr ⟨length,unique⟩⟩
    have hit := (signed_decision_exact width).mpr ready
    simp [result] at hit

theorem solve_signed_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    solveSigned f = solveSquareInput (build f) := by
  unfold solveSigned
  split
  · next h => exact ((early_refusal_exact width).mp h).symm
  · rfl

theorem normalize_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ SingletonScope.normalize f, r.length ≤ 3 := by
  intro r hr
  obtain ⟨source,inSource,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact (List.dedup_sublist source).length_le.trans (width source inSource)

def solveNormalized (f : CNF Nat) : Option Bool :=
  if ClauseInput.widthCheck f then solveSigned (SingletonScope.normalize f) else none

theorem normalized_decides_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (solveNormalized f).isSome = true ↔ ∀ r ∈ SingletonScope.normalize f, r.length ≤ 2 := by
  have raw := (ClauseInput.widthCheck_exact f).mpr width
  have clean := SingletonScope.normalize_clean f
  rw [solveNormalized,ite_eq_left raw,solve_signed_exact (normalize_width width)]
  exact clean_decision_iff_width_two (normalize_width width) (fun r hr _ => clean r hr)

theorem normalized_answers_exact {f : CNF Nat} {b : Bool} (hit : solveNormalized f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveNormalized at hit
  split at hit
  next check =>
    have width := (ClauseInput.widthCheck_exact f).mp check
    rw [solve_signed_exact (normalize_width width)] at hit
    have result := (solve_squared_exact hit).trans (build_exact _ (normalize_width width))
    have sat : (SingletonScope.normalize f).Satisfiable ↔ f.Satisfiable :=
      exists_congr (fun a => by rw [SingletonScope.normalize_eval])
    exact result.trans (sat.trans (and_iff_right width).symm)
  next => cases hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem signed_triple_poly : ComputableInPolyTime signedTriple R B := by
  let count := length_list L
  let unique := count.comp (AutarkyProfile.dedup_poly L)
  exact (beq count (const 3)).ite (beq unique (const 3)) (const false)

theorem signed_refusal_poly : ComputableInPolyTime hasSignedTriple encCNF B :=
  anyWithInput id' (signed_triple_poly.comp (snd encCNF R))

theorem solve_signed_poly : ComputableInPolyTime solveSigned encCNF (encOption B) :=
  signed_refusal_poly.ite (const none) (solve_squared_poly.comp build_poly)

theorem solve_normalized_poly : ComputableInPolyTime solveNormalized encCNF (encOption B) :=
  ClauseInput.widthCheck_poly.ite (solve_signed_poly.comp SingletonScope.normalize_poly) (const none)

#print axioms early_refusal_exact
#print axioms normalized_decides_exact
#print axioms normalized_answers_exact
#print axioms signed_refusal_poly
#print axioms solve_normalized_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
