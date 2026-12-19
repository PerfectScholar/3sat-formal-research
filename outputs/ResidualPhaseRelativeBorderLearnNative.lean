import ResidualPhaseRelativeBorderLearnJoint

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Learn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseSubclause (removeLiteral)

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev O := encOption encBool

set_option maxHeartbeats 950000
attribute [local irreducible] HullSplit.solve

theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem without_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => removeLiteral p.1 p.2) (encPair R L) R := by
  let args := encPair R L
  have same := beq (snd args L) (fst args L).snd'
  exact filterWithInput (test := fun (p : Clause Nat × Literal Nat) l => l != p.2)
    (fst R L) (bool_not.comp same)

private theorem subsumes_poly : ComputableInPolyTime WidthThreeProjection.subsumes (encPair R R) encBool :=
  allWithInput (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

theorem canDrop_poly : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat => canDrop p.1.1 p.1.2 p.2)
    (encPair (encPair C R) L) encBool := by
  let A := encPair C R
  let parent := fst A L
  have body := without_poly.comp (parent.snd'.prod (snd A L))
  have flipped := flip_poly.comp (snd A L)
  have target := cons' flipped body
  have witnesses := anyWithInput (test := fun (p : CNF Nat × Clause Nat) d => WidthThreeProjection.subsumes (d,p.2))
    (fst C R) (subsumes_poly.comp ((snd A R).prod (fst A R).snd'))
  exact witnesses.comp (parent.fst'.prod target)

theorem shorten_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => shorten p.1 p.2) (encPair C R) R := by
  let A := encPair C R
  let row := snd C R
  have find := findWithInput (test := fun (p : CNF Nat × Clause Nat) l => canDrop p.1 p.2 l) row canDrop_poly
  exact optionElimWithInput (body := fun (p : CNF Nat × Clause Nat) l => removeLiteral p.2 l)
    find row (without_poly.comp ((fst A L).snd'.prod (snd A L)))

theorem sweep_poly : ComputableInPolyTime sweep C C := mapWithInput (f := shorten) id' shorten_poly

theorem step_poly : ComputableInPolyTime step C C := GuardObstruction.clean_poly.comp sweep_poly

private theorem bounded_iterate {advance : CNF Nat → CNF Nat} {count : CNF Nat → Nat}
    (advancePoly : ComputableInPolyTime advance C C) (countPoly : ComputableInPolyTime count C encUnary)
    (bounded : ∀ f, Minimum.bits (advance f) ≤ Minimum.bits f) :
    ComputableInPolyTime (fun f => advance^[count f] f) C C :=
  (iterate_spec countPoly id' advancePoly (fun (f : CNF Nat) _ g => Minimum.bits g ≤ Minimum.bits f)
    (fun _ => le_rfl) (fun _ _ g _ h => (bounded g).trans h)
    (size := Minimum.bits) PolyBounded.self (fun _ _ _ _ h => h)).1

theorem run_poly : ComputableInPolyTime run C C := bounded_iterate step_poly (encoding_length C) step_bits

theorem jointStep_poly : ComputableInPolyTime jointStep C C := Search.step_poly.comp step_poly

theorem jointRun_poly : ComputableInPolyTime jointRun C C := by
  have names := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have count : ComputableInPolyTime rank C encUnary := by
    apply (unary_add' (encoding_length C) names).of_enc_eq
    intro f
    change encUnary ((C f).length + f.numVars) = encUnary ((C f).length + f.distinctVars.length)
    rw [CNF.length_distinctVars]
  exact bounded_iterate jointStep_poly count joint_bits

theorem solve_poly : ComputableInPolyTime solve C O := by
  have fallback := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) HullSplit.solve_poly
    Pool.solve_poly ((optionSome encBool).comp (snd C encBool))
  apply (fallback.comp jointRun_poly).of_enc_eq
  intro f
  change O ((HullSplit.solve (jointRun f)).orElse fun _ => Pool.solve (jointRun f)) =
    O ((HullSplit.solve (jointRun f)).elim (Pool.solve (jointRun f)) some)
  cases HullSplit.solve (jointRun f) <;> rfl

abbrev FixedThree := {f : CNF Nat // (∀r∈f, r.length ≤ 3) ∧ Ready f ∧ GuardObstruction.clean f = f ∧ Search.detect f = none}

def encFixed : FixedThree ↪ List Bool := (Function.Embedding.subtype _).trans C

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀r∈f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedThree :=
  if wide : widthCheck f then
    ⟨jointRun f,jointRun_width ((widthCheck_iff f).mp wide),jointRun_fixed f⟩
  else
    ⟨jointRun [[]],jointRun_width (by simp),jointRun_fixed [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed C encFixed := by
  have test : ComputableInPolyTime widthCheck C encBool := computableInPolyTime_all_length_le 3
  apply (test.ite jointRun_poly (const (jointRun [[]]))).of_enc_eq
  intro f
  by_cases h : widthCheck f = true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_exact (f : CNF Nat) : (reduceToFixed f).val.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).val.Satisfiable ↔ (∀r∈f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f = true
  · simpa [reduceToFixed,h] using jointRun_sat f
  · have no : ¬ (jointRun [[]]).Satisfiable := by
      rw [jointRun_sat]
      simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

theorem P_eq_NP_of_fixed_solver (ask : FixedThree → Bool) (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀f, ask f = true ↔ f.val.Satisfiable) {Input : Type} (encoding : Input ↪ List Bool) :
    P encoding = NP encoding :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_exact f)) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.Learn
