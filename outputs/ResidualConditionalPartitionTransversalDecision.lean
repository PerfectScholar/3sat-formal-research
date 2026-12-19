import ResidualConditionalPartitionTransversalMatching

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)

set_option maxRecDepth 9000
set_option maxHeartbeats 2300000

def binary (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

theorem binary_exact (f : CNF Nat) : binary f = true ↔ ∀ r ∈ f,r.length ≤ 2 := by
  simp [binary,List.all_eq_true]

def decideResidual (p : Residual) : Option Bool :=
  if TwoSAT.solve p.1 || TwoSAT.solve p.2 then some true
  else if binary p.1 && binary p.2 then some false else none

theorem decideResidual_exact {p : Residual} {b : Bool} (hit : decideResidual p = some b) :
    b = true ↔ Satisfiable p := by
  unfold decideResidual at hit
  split at hit
  · rename_i live
    obtain rfl := Option.some.inj hit
    refine iff_of_true rfl ?_
    rcases Bool.or_eq_true_iff.mp live with left | right
    · exact .inl ((TwoSAT.solve_eq_true_iff _).mp left).2
    · exact .inr ((TwoSAT.solve_eq_true_iff _).mp right).2
  · rename_i dead
    split at hit
    · rename_i small
      obtain rfl := Option.some.inj hit
      refine iff_of_false Bool.false_ne_true ?_
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp small
      rintro (model | model)
      · exact dead (Bool.or_eq_true_iff.mpr (.inl
          ((TwoSAT.solve_eq_true_iff _).mpr ⟨(binary_exact ..).mp left,model⟩)))
      · exact dead (Bool.or_eq_true_iff.mpr (.inr
          ((TwoSAT.solve_eq_true_iff _).mpr ⟨(binary_exact ..).mp right,model⟩)))
    · cases hit

def solveAt (p : Query × Nat) : Option Bool := (projectAt p).bind decideResidual

theorem solveAt_exact {p : Query × Nat} {b : Bool} (hit : solveAt p = some b) :
    b = true ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1 a := by
  obtain ⟨out,project,solved⟩ := Option.bind_eq_some_iff.mp hit
  exact (decideResidual_exact solved).trans (projectAt_exact project)

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev R := encPair C C
private abbrev P := encPair encQuery N

private theorem binary_poly : ComputableInPolyTime binary C B := by
  let bound := unary_le' (length_list (encPair N B)) (const 2 (encOut := encUnary))
  exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 2))
    (id' (encIn := C)) (bound.comp (snd C (encList (encPair N B))))

theorem decideResidual_poly : ComputableInPolyTime decideResidual R (encOption B) := by
  let left := fst C C
  let right := snd C C
  let live := bool_or' (TwoSAT.computableInPolyTime_solve.comp left) (TwoSAT.computableInPolyTime_solve.comp right)
  let small := bool_and' (binary_poly.comp left) (binary_poly.comp right)
  exact live.ite (const (some true)) (small.ite (const (some false)) (const none))

theorem solveAt_poly : ComputableInPolyTime solveAt P (encOption B) := by
  let done := optionElimWithInput (body := fun (_ : Query × Nat) (r : Residual) => decideResidual r)
    projectAt_poly (const none) (decideResidual_poly.comp (snd P R))
  exact done.of_enc_eq (fun p => by cases h : projectAt p <;> simp [solveAt,h])

theorem raw_crossed_automatically_decides :
    solveAt (CanonicalResidual.AlternatingCycleParity.input 2,0) = some true := by
  rw [solveAt,raw_crossed_automatically_projects]
  decide +kernel

theorem two_blocks_one_target {s : Switch} {u v : Nat}
    (ul : u ∈ names s) (vl : v ∈ names s) (apart : tagAt s false u ≠ tagAt s false v)
    (confined : ∀ x ∈ names s,∀ y ∈ names s,tagAt s false x = tagAt s false u →
      tagAt s false y = tagAt s false v → tagAt s true x = tagAt s true y) :
    ¬ ∃ ks : Keys,Valid s ks := by
  rintro ⟨ks,live⟩
  obtain ⟨x,left,hx⟩ := live.2.1 false u ul
  obtain ⟨y,right,hy⟩ := live.2.1 false v vl
  have eq := live.2.2 true x y left right (confined x (live.1 left) y (live.1 right) hx hy)
  subst y
  exact apart (hx.symm.trans hy)

theorem bottleneck_has_no_certificate : ¬ ∃ ks : Keys,Valid bottleneck ks := by
  refine two_blocks_one_target (u := 1) (v := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun x hx y hy left right => ?_)
  have exactX : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    simp [names,bottleneck] at hx
    tauto
  have exactY : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
    simp [names,bottleneck] at hy
    tauto
  have xOne : x = 1 := by
    rcases exactX with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim ((by decide +kernel : ¬ tagAt bottleneck false 2 = tagAt bottleneck false 1) left)
    · exact False.elim ((by decide +kernel : ¬ tagAt bottleneck false 3 = tagAt bottleneck false 1) left)
    · exact False.elim ((by decide +kernel : ¬ tagAt bottleneck false 4 = tagAt bottleneck false 1) left)
  have yTwo : y = 2 := by
    rcases exactY with rfl | rfl | rfl | rfl
    · exact False.elim ((by decide +kernel : ¬ tagAt bottleneck false 1 = tagAt bottleneck false 2) right)
    · rfl
    · exact False.elim ((by decide +kernel : ¬ tagAt bottleneck false 3 = tagAt bottleneck false 2) right)
    · exact False.elim ((by decide +kernel : ¬ tagAt bottleneck false 4 = tagAt bottleneck false 2) right)
  rw [xOne,yTwo]
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal
