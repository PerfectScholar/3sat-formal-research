import ResidualScopeCubicEquations
import ResidualScopeQuadraticJoinSampleNative

/-! Binary naming, cubic consequence generation, and the shared XOR test. -/
namespace CanonicalResidual.NAE.CubicMoments

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedSelectors (Lit)
open PhaseJoin.AffineRows (encEqn encSystem)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev NS := encList N
private abbrev W := encPair NS C
private abbrev P := encPair N N
private abbrev V := encPair N P
private abbrev T := encPair L (encPair L L)
private abbrev PreparedRow := (List Nat × CNF Nat) × Clause Nat

theorem lower_poly : ComputableInPolyTime lower N N := binary_mul' (const 2) id'

private theorem orderPair_poly :
    ComputableInPolyTime (fun p : Nat × Nat => orderPair p.1 p.2) P P := by
  let x := fst N N
  let y := snd N N
  exact ((binary_lt' y x).ite (y.prod x) id').of_enc_eq (fun p => by
    by_cases le : p.1 ≤ p.2
    · simp [orderPair,le,Nat.not_lt_of_ge le]
    · simp [orderPair,le,Nat.lt_of_not_ge le])

set_option maxHeartbeats 800000 in
private theorem insertName_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => insertName p.1 p.2) (encPair P N) V := by
  let x := (fst P N).fst'
  let y := (fst P N).snd'
  let z := snd P N
  exact ((binary_lt' z x).ite (z.prod (x.prod y))
    ((binary_lt' y z).ite (x.prod (y.prod z)) (x.prod (z.prod y)))).of_enc_eq
    (fun p => by simp [insertName])

private theorem oddCode_poly : ComputableInPolyTime oddCode V N :=
  binary_add' (binary_mul' (const 2)
    (binary_pair' (fst N P) (binary_pair' (snd N P).fst' (snd N P).snd'))) (const 1)

set_option maxHeartbeats 800000 in
theorem triple_poly : ComputableInPolyTime (fun p : Triple => triple p.1 p.2.1 p.2.2) V N := by
  let x := fst N P
  let y := (snd N P).fst'
  let z := (snd N P).snd'
  let xyz := insertName_poly.comp ((orderPair_poly.comp (x.prod y)).prod z)
  let xz := lower_poly.comp (QuadraticMoments.pair_poly.comp (x.prod z))
  let xy := lower_poly.comp (QuadraticMoments.pair_poly.comp (x.prod y))
  exact ((decide_eq' x y).ite xz ((decide_eq' x z).ite xy
    ((decide_eq' y z).ite xy (oddCode_poly.comp xyz)))).of_enc_eq (fun p => by
    by_cases xy : p.1 = p.2.1 <;> by_cases xz : p.1 = p.2.2 <;> by_cases yz : p.2.1 = p.2.2 <;>
      simp [triple,ordered,xy,xz,yz])

private theorem args_poly : ComputableInPolyTime args R T :=
  (QuadraticMoments.accessor_poly 0).prod
    ((QuadraticMoments.accessor_poly 1).prod (QuadraticMoments.accessor_poly 2))

private theorem emit_poly {A : Type} {E : A ↪ List Bool} {b : A → Bool} {x : A → Nat}
    (ask : ComputableInPolyTime b E B) (key : ComputableInPolyTime x E N) :
    ComputableInPolyTime (fun a => emit (b a) (x a)) E NS := ask.ite (cons' key (const [])) (const [])

private theorem mk_poly :
    ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2) (encPair NS B) encEqn := by fun_prop

private theorem liftEquation_poly : ComputableInPolyTime liftEquation encEqn encEqn :=
  mk_poly.comp (((map lower_poly).comp (encAffineEquation_vars_polyTime encNat id')).prod
    (encAffineEquation_rhs_polyTime encNat id'))

set_option maxHeartbeats 1500000 in
private theorem corner_poly : ComputableInPolyTime corner T encEqn := by
  let x := (fst L (encPair L L))
  let y := (snd L (encPair L L)).fst'
  let z := (snd L (encPair L L)).snd'
  let nx := bool_not.comp x.snd'
  let ny := bool_not.comp y.snd'
  let nz := bool_not.comp z.snd'
  let xyz := triple_poly.comp (x.fst'.prod (y.fst'.prod z.fst'))
  let yz := lower_poly.comp (QuadraticMoments.pair_poly.comp (y.fst'.prod z.fst'))
  let xz := lower_poly.comp (QuadraticMoments.pair_poly.comp (x.fst'.prod z.fst'))
  let xy := lower_poly.comp (QuadraticMoments.pair_poly.comp (x.fst'.prod y.fst'))
  let vx := lower_poly.comp (QuadraticMoments.atom_poly.comp x.fst')
  let vy := lower_poly.comp (QuadraticMoments.atom_poly.comp y.fst')
  let vz := lower_poly.comp (QuadraticMoments.atom_poly.comp z.fst')
  let fields := cons' xyz (listAppend' (emit_poly nx yz)
    (listAppend' (emit_poly ny xz) (listAppend' (emit_poly nz xy)
      (listAppend' (emit_poly (bool_and' ny nz) vx)
        (listAppend' (emit_poly (bool_and' nx nz) vy) (emit_poly (bool_and' nx ny) vz))))))
  exact (mk_poly.comp (fields.prod (bool_and' (bool_and' nx ny) nz))).of_enc_eq
    (fun _ => by simp [corner,List.append_assoc])

set_option maxHeartbeats 1600000 in
private theorem multiple_poly :
    ComputableInPolyTime (fun p : SignedTriple × Nat => multiple p.1 p.2) (encPair T N) encEqn := by
  let t := fst T N
  let v := snd T N
  let x := t.fst'
  let y := t.snd'.fst'
  let z := t.snd'.snd'
  let vxy := triple_poly.comp (v.prod (x.fst'.prod y.fst'))
  let vxz := triple_poly.comp (v.prod (x.fst'.prod z.fst'))
  let vyz := triple_poly.comp (v.prod (y.fst'.prod z.fst'))
  let xy := beq x.snd' y.snd'
  let xz := beq x.snd' z.snd'
  let yz := beq y.snd' z.snd'
  let vx := lower_poly.comp (QuadraticMoments.pair_poly.comp (v.prod x.fst'))
  let vy := lower_poly.comp (QuadraticMoments.pair_poly.comp (v.prod y.fst'))
  let vz := lower_poly.comp (QuadraticMoments.pair_poly.comp (v.prod z.fst'))
  let own := lower_poly.comp (QuadraticMoments.atom_poly.comp v)
  let keys := cons' vxy (cons' vxz (cons' vyz (listAppend' (emit_poly yz vx)
    (listAppend' (emit_poly xz vy) (listAppend' (emit_poly xy vz) (emit_poly (bool_and' xy yz) own))))))
  exact (mk_poly.comp (keys.prod (const false))).of_enc_eq (fun _ => by simp [multiple,List.append_assoc])

private theorem consequences_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => consequences p.1 p.2) (encPair NS R) encSystem := by
  let t := args_poly.comp (snd NS R)
  let idx := snd (encPair NS R) N
  let rest := mapWithInput (f := fun (p : List Nat × Clause Nat) v => multiple (args p.2) v) (fst NS R)
    (multiple_poly.comp ((t.comp (fst (encPair NS R) N)).prod idx))
  exact cons' (corner_poly.comp t) rest

private theorem liftedBase_poly :
    ComputableInPolyTime (fun f => (QuadraticMoments.equations f).map liftEquation) C encSystem :=
  (map liftEquation_poly).comp QuadraticMoments.equations_poly

private theorem preparedRow_poly :
    ComputableInPolyTime (fun p : PreparedRow => consequences p.1.1 p.2)
      (encPair W R) encSystem := by
  have choose : ComputableInPolyTime (fun p : PreparedRow => p.1.1) (encPair W R) NS :=
    ComputableInPolyTime.fst' (enc₁ := NS) (enc₂ := C) (fst W R)
  have pick : ComputableInPolyTime (fun p : PreparedRow => (p.1.1,p.2)) (encPair W R) (encPair NS R) :=
    ComputableInPolyTime.prod (enc₁ := NS) (enc₂ := R) choose (snd W R)
  exact ComputableInPolyTime.comp (encIn := encPair W R) (encMid := encPair NS R) (encOut := encSystem)
    (f := fun p : List Nat × Clause Nat => consequences p.1 p.2)
    (g := fun p : PreparedRow => (p.1.1,p.2)) consequences_poly pick

private theorem preparedEquations_poly :
    ComputableInPolyTime (fun p : List Nat × CNF Nat => p.2.flatMap (consequences p.1)) W encSystem :=
  flatMapWithInput (f := fun p r => consequences p.1 r) (encIn := W) (encA := R) (encB := encEqn)
    (snd NS C) preparedRow_poly

private theorem extraEquations_poly :
    ComputableInPolyTime (fun f : CNF Nat => f.flatMap (consequences (CNF.distinctVars f))) C encSystem := by
  have distinct : ComputableInPolyTime CNF.distinctVars C NS := CNF.computableInPolyTime_distinctVars encNat
  exact preparedEquations_poly.comp (distinct.prod (id' (encIn := C)))

theorem equations_poly : ComputableInPolyTime equations C encSystem := by
  unfold equations
  exact listAppend' (encA := encEqn) liftedBase_poly extraEquations_poly

theorem refutes_poly : ComputableInPolyTime refutes C B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp equations_poly)

def attempt (f : CNF Nat) : Option Bool :=
  if SharedSelectors.widthCheck f && refutes (SharedSelectors.compile f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i yes
    have ⟨width,dead⟩ := Bool.and_eq_true_iff.mp yes
    have shape : ∀ r ∈ f, r.length ≤ 3 := by simpa [SharedSelectors.widthCheck,List.all_eq_true] using width
    have no : ¬ f.Satisfiable := fun model => refutes_sound (SharedSelectors.compile_width f) dead
      ((SharedSelectors.compile_exact f).mpr ⟨shape,model⟩)
    obtain rfl := Option.some.inj hit
    simp [no]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact (bool_and' width (refutes_poly.comp SharedSelectors.compile_poly)).ite (const (some false)) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => QuadraticMoments.JoinSample.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases early : attempt f with
  | none => exact QuadraticMoments.JoinSample.run_exact (by simpa [run,early] using hit)
  | some _ => exact attempt_exact (early.trans (by simpa [run,early] using hit))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly QuadraticMoments.JoinSample.run_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by cases h : attempt f <;> simp [run,h])

theorem retains_preceding {f : CNF Nat} {b : Bool} (prior : QuadraticMoments.JoinSample.run f = some b) :
    run f = some b := by
  cases early : attempt f with
  | none => simpa [run,early] using prior
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr ((attempt_exact early).trans (QuadraticMoments.JoinSample.run_exact prior).symm)
    simp [run,early,same]

end CanonicalResidual.NAE.CubicMoments
