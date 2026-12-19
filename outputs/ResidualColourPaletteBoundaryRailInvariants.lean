import ResidualColourPaletteBoundaryRailQuotient
import CslibFrontier.Logics.Propositional.CSP.Affine

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.RailInvariants

open Cslib.Logic Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open AnchorRigidity (phaseBits phase_twice ExactBinaryProjection)
open RailSemantics (railConsistent sourceAssignment liftSource lift_consistent lift_recovers)
open BoundaryStates (MajorityClosed majority)
open SAT (literalVertex)
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins candidates)
open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector (assign flatMap_output_eval)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso
  (binaryPart)

set_option maxRecDepth 6500
set_option maxHeartbeats 950000

def SelfDual {I : Type*} (op : (I → Bool) → Bool) : Prop :=
  ∀ a, op (fun i => !a i) = !op a

abbrev Models (f : CNF Nat) : Set (Nat → Bool) := {a | f.eval a = true}

def SignedRead (read : (Nat → Bool) → Nat → Bool) : Prop :=
  ∀ x, ∃ (y : Nat) (flip : Bool), ∀ a, read a x = if flip then !a y else a y

theorem signed_read_id : SignedRead id :=
  fun x => ⟨x,false,fun _ => rfl⟩

theorem signed_read_comp {u v : (Nat → Bool) → Nat → Bool} (left : SignedRead u) (right : SignedRead v) :
    SignedRead (u ∘ v) := by
  intro x
  obtain ⟨y,b,first⟩ := left x
  obtain ⟨z,c,second⟩ := right y
  refine ⟨z,b ^^ c,fun a => ?_⟩
  rw [Function.comp_apply, first, second]
  cases b <;> cases c <;> simp

theorem signed_read_comm {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op)
    {read : (Nat → Bool) → Nat → Bool} (signed : SignedRead read) (a : I → Nat → Bool) :
    read (fun x => op (fun i => a i x)) = fun x => op (fun i => read (a i) x) := by
  funext x
  obtain ⟨y,b,how⟩ := signed x
  simp only [how]
  cases b
  · rfl
  · exact (dual _).symm

private theorem complement_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem signed_assign (p : Pins) : SignedRead (fun a => assign p (a p.1) a) := by
  intro x
  by_cases first : x = p.1
  · exact ⟨p.1,false,fun _ => by simp [assign,first]⟩
  by_cases second : x = p.2
  · exact ⟨p.1,true,fun _ => by simp only [assign,ite_eq_right first,ite_eq_left second, ite_true]⟩
  · exact ⟨x,false,fun _ => by simp [assign, first, second]⟩

theorem step_pullback (f : CNF Nat) :
    ∃ restore, SignedRead restore ∧ (∀ a,(RailQuotient.step f).eval a = f.eval (restore a)) ∧
      (∀ a,f.eval a = true → restore a = a) := by
  cases picked : RailQuotient.pick f with
  | none => exact ⟨id,signed_read_id,fun a => by simp [RailQuotient.step,picked],fun _ _ => rfl⟩
  | some p =>
    have found : (candidates f).find? (RailQuotient.certified _) = some p := picked
    have cert := (RailQuotient.certified_iff f p).mp (List.find?_some found)
    have fixes (a : Nat → Bool) (model : f.eval a = true) : assign p (a p.1) a = a := by
      have binaryModel : (binaryPart f).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1
      have bit := complement_of_ne (cert.2 a binaryModel)
      funext x
      by_cases first : x = p.1
      · simp [assign, first]
      by_cases second : x = p.2
      · rw [assign, ite_eq_right first, ite_eq_left second, second, bit]
      · simp [assign, first, second]
    have eq (a : Nat → Bool) : (RailQuotient.step f).eval a = f.eval (assign p (a p.1) a) := by
      rw [RailQuotient.step, picked, Option.elim_some]
      exact flatMap_output_eval (f,p) p.1 (Nat.ne_of_lt cert.1) a
    exact ⟨_, signed_assign p, eq, fixes⟩

theorem run_pullback (f : CNF Nat) :
    ∃ restore, SignedRead restore ∧ (∀ a,(RailQuotient.run f).eval a = f.eval (restore a)) ∧
      (∀ a,f.eval a = true → restore a = a) := by
  unfold RailQuotient.run
  generalize f.distinctVars.length = n
  induction n with
  | zero => exact ⟨id,signed_read_id,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := RailQuotient.step^[n] f
    obtain ⟨old,oldRead,oldEval,oldFix⟩ := ih
    obtain ⟨recent,newRead,newEval,newFix⟩ := step_pullback g
    refine ⟨old ∘ recent,signed_read_comp oldRead newRead,fun a => (newEval a).trans (oldEval (recent a)),?_⟩
    intro a yes
    have still : g.eval a = true := (oldEval a).trans ((congrArg (fun a => f.eval a) (oldFix a yes)).trans yes)
    simp only [Function.comp_apply,newFix a still,oldFix a yes]

theorem step_invariant {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op) (f : CNF Nat) :
    IsPolymorphism op (Models (RailQuotient.step f)) ↔ IsPolymorphism op (Models f) := by
  obtain ⟨restore,signed,eq,fixes⟩ := step_pullback f
  constructor
  · intro closed a models
    have input (i : I) : (RailQuotient.step f).eval (a i) = true := by
      rw [eq, fixes _ (models i)]
      exact models i
    have yes : (RailQuotient.step f).eval (fun x => op (fun i => a i x)) = true := closed a input
    rw [eq, signed_read_comm dual signed, show (fun x => op (fun i => restore (a i) x)) =
      (fun x => op (fun i => a i x)) from funext fun x => congrArg op
        (funext fun i => congrFun (fixes _ (models i)) x)] at yes
    exact yes
  · intro closed a models
    have input (i : I) : f.eval (restore (a i)) = true := (eq (a i)).symm.trans (models i)
    change (RailQuotient.step f).eval (fun x => op (fun i => a i x)) = true
    rw [eq, signed_read_comm dual signed]
    exact closed (fun i => restore (a i)) input

theorem run_invariant {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op) (f : CNF Nat) :
    IsPolymorphism op (Models (RailQuotient.run f)) ↔ IsPolymorphism op (Models f) := by
  unfold RailQuotient.run
  generalize f.distinctVars.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_invariant dual _).trans ih

private def oppositeFixture : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)]]

private theorem opposite_fixture_exact (a : Nat → Bool) :
    oppositeFixture.eval a = true ↔ a 0 ≠ a 1 := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> simp [oppositeFixture,CNF.eval_cons,Clause.eval_cons,Literal.eval,h₀,h₁]

theorem universal_invariance_iff_selfDual {I : Type*} (op : (I → Bool) → Bool) :
    (∀ f,IsPolymorphism op (Models (RailQuotient.run f)) ↔ IsPolymorphism op (Models f)) ↔ SelfDual op := by
  refine ⟨?_, fun dual f => run_invariant dual f⟩
  intro h b
  have cleared : RailQuotient.run oppositeFixture = [] := by decide +kernel
  have closed := (h oppositeFixture).mp (show IsPolymorphism op (Models (RailQuotient.run oppositeFixture)) by
    rw [cleared]; intro a _; rfl)
  let a (i : I) (v : Nat) := if v = 0 then b i else !b i
  have model (i : I) : oppositeFixture.eval (a i) = true := (opposite_fixture_exact _).mpr (by
    cases h : b i <;> simp [a,h])
  have different := (opposite_fixture_exact _).mp (closed a model)
  have opposite : op b ≠ op (fun i => !b i) := by simpa [a] using different
  exact complement_of_ne opposite

private theorem phase_comm {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op)
    (flip : Bool) (a : I → Nat → Bool) (x : Nat) :
    phaseBits flip (fun y => op (fun i => a i y)) x = op (fun i => phaseBits flip (a i) x) := by
  cases flip
  · rfl
  · exact (dual _).symm

theorem observed_invariant {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op) {f s : CNF Nat}
    (width : ∀ c ∈ f,c.length ≤ 3) (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    IsPolymorphism op (Models s) ↔ IsPolymorphism op (Models f) := by
  classical
  obtain ⟨_, code, _, flip, _, image, _, _, reads⟩ :=
    AnchorRigidity.actual_padded_palette_semantics width hit
  let p := AnchorRigidity.pad f
  let phase (a : Nat → Bool) := phaseBits flip a ∘ code
  let decode (a : Nat → Bool) := sourceAssignment p (phase a)
  have refines (a : Nat → Bool) : s.eval a = true ↔ railConsistent p (phase a) ∧ f.eval (decode a) = true :=
    reads a
  have phaseF (a : I → Nat → Bool) (x : Nat) :
      phase (fun y => op (fun i => a i y)) x = op (fun i => phase (a i) x) := phase_comm dual flip a (code x)
  have decF (a : I → Nat → Bool) (x : Nat) :
      decode (fun y => op (fun i => a i y)) x = op (fun i => decode (a i) x) := by
    change (!(phase (fun y => op (fun i => a i y)) (literalVertex p (x,true)))) =
      op (fun i => !phase (a i) (literalVertex p (x,true)))
    rw [phaseF, dual]
  let encode (a : Nat → Bool) := phaseBits flip (liftSource p a ∘ Function.invFun code)
  have phaseEncode (a : Nat → Bool) : phase (encode a) = liftSource p a := by
    change phaseBits flip (phaseBits flip _) ∘ code = _
    rw [phase_twice]
    exact funext fun x => congrArg (liftSource p a) (Function.leftInverse_invFun image.injective x)
  have recovers (a : Nat → Bool) (x : Nat) (live : x ∈ p.vars) : decode (encode a) x = a x := by
    change sourceAssignment p (phase (encode a)) x = _
    rw [phaseEncode]
    exact lift_recovers a live
  have source_congr {a b : Nat → Bool} (eq : ∀ x ∈ p.vars,a x = b x) : f.eval a = f.eval b := by
    rw [← AnchorRigidity.pad_eval f a, ← AnchorRigidity.pad_eval f b]
    exact CNF.eval_congr eq
  constructor
  · intro closed a models
    have fits (i : I) : s.eval (encode (a i)) = true := (refines _).mpr
      ⟨by rw [phaseEncode]; exact lift_consistent p (a i), (source_congr (recovers (a i))).trans (models i)⟩
    have yes := (refines _).mp (closed (fun i => encode (a i)) fits)
    have same (x : Nat) (hx : x ∈ p.vars) :
        decode (fun y => op (fun i => encode (a i) y)) x = op (fun i => a i x) :=
      (decF _ x).trans (congrArg op (funext fun i => recovers (a i) x hx))
    exact (source_congr same).symm.trans yes.2
  · intro closed a models
    have fits (i : I) := (refines (a i)).mp (models i)
    change s.eval (fun x => op (fun i => a i x)) = true
    apply (refines _).mpr
    refine ⟨?_, (source_congr (fun x _ => decF a x)).trans (closed (fun i => decode (a i)) (fun i => (fits i).2))⟩
    intro x hx
    have opposite (i : I) : phase (a i) (literalVertex p (x,false)) =
        !phase (a i) (literalVertex p (x,true)) := complement_of_ne ((fits i).1 x hx)
    change phase (fun y => op (fun i => a i y)) (literalVertex p (x,true)) ≠
      phase (fun y => op (fun i => a i y)) (literalVertex p (x,false))
    rw [phaseF,phaseF,congrArg op (funext opposite),dual]
    cases op (fun i => phase (a i) (literalVertex p (x,true))) <;> decide

theorem observed_quotient_invariant {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op)
    {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    IsPolymorphism op (Models (RailQuotient.run s)) ↔ IsPolymorphism op (Models f) :=
  (run_invariant dual s).trans (observed_invariant dual width hit)

theorem observed_signed_maps {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    ∃ encode decode, SignedRead encode ∧ SignedRead decode ∧
      (∀ a,s.eval (encode a) = f.eval a) ∧
      (∀ a,s.eval a = true → f.eval (decode a) = true) ∧
      (∀ a x,x ∈ (AnchorRigidity.pad f).vars → decode (encode a) x = a x) := by
  classical
  obtain ⟨_,code,_,flip,_,image,_,_,read⟩ := AnchorRigidity.actual_padded_palette_semantics width hit
  let p := AnchorRigidity.pad f
  let encode (a : Nat → Bool) := phaseBits flip (liftSource p a ∘ Function.invFun code)
  let decode (a : Nat → Bool) := sourceAssignment p (phaseBits flip a ∘ code)
  have inputEncode (a : Nat → Bool) : phaseBits flip (encode a) ∘ code = liftSource p a := by
    change phaseBits flip (phaseBits flip _) ∘ code = _
    rw [phase_twice]
    exact funext fun x => congrArg (liftSource p a) (Function.leftInverse_invFun image.injective x)
  have recovers (a : Nat → Bool) (x : Nat) (live : x ∈ p.vars) : decode (encode a) x = a x := by
    change sourceAssignment p (phaseBits flip (encode a) ∘ code) x = _
    rw [inputEncode]
    exact lift_recovers a live
  refine ⟨encode,decode,?_,?_,?_,fun a ha => ((read a).mp ha).2,recovers⟩
  · intro x
    let z := Function.invFun code x
    let y := p.vars[z.unpair.2.unpair.1]?.getD 0
    let b := z.unpair.2.unpair.2 == 1
    refine ⟨y,flip ^^ b,fun a => ?_⟩
    cases flip
    · change (a y != b) = if false ^^ b then !a y else a y
      cases h : b <;> cases v : a y <;> simp_all
    · change (!(a y != b)) = if true ^^ b then !a y else a y
      cases h : b <;> cases v : a y <;> simp_all
  · intro x
    refine ⟨code (literalVertex p (x,true)),!flip,fun a => ?_⟩
    cases flip
    · rfl
    · change (!(!a (code (literalVertex p (x,true))))) = a (code (literalVertex p (x,true)))
      simp
  · intro a
    have sourceEq : f.eval (decode (encode a)) = f.eval a := by
      rw [← AnchorRigidity.pad_eval f (decode (encode a)), ← AnchorRigidity.pad_eval f a]
      exact CNF.eval_congr (recovers a)
    apply Bool.eq_iff_iff.mpr
    rw [read]
    change railConsistent p (phaseBits flip (encode a) ∘ code) ∧ f.eval (decode (encode a)) = true ↔ _
    rw [inputEncode,sourceEq]
    exact and_iff_right (lift_consistent p a)

def majorityOp (a : Fin 3 → Bool) : Bool := majority (a 0) (a 1) (a 2)

def parityOp (a : Fin 3 → Bool) : Bool := (a 0 ^^ a 1) ^^ a 2

theorem majority_dual : SelfDual majorityOp := by
  intro a
  exact (RailSemantics.majority_not (a 0) (a 1) (a 2)).symm

theorem parity_dual : SelfDual parityOp := by
  intro a
  unfold parityOp
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;> simp [h₀,h₁,h₂]

private theorem parity_op_eq : parityOp = Cslib.parity 3 := by
  funext a
  simp [parityOp,Cslib.parity,Cslib.parityOn_eq_sum,Fin.sum_univ_succ,Bool.add_eq_xor]

theorem majority_iff (f : CNF Nat) :
    IsPolymorphism majorityOp (Models f) ↔ MajorityClosed (fun a => f.eval a = true) := by
  constructor
  · intro h a b c ha hb hc
    have yes := h ![a,b,c] (by intro i; fin_cases i <;> assumption)
    exact yes
  · intro h a ha
    exact h (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)

theorem quotient_binary_iff {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    ExactBinaryProjection (RailQuotient.run s) ↔ MajorityClosed (fun a => f.eval a = true) :=
  (RailSemantics.binary_projection_iff_majority _).trans
    ((majority_iff _).symm.trans ((observed_quotient_invariant majority_dual width hit).trans (majority_iff _)))

def ExactAffineProjection (f : CNF Nat) : Prop :=
  ∃ es : AffineSystem Nat, ∃ names : List Nat, ∀ a,
    f.eval a = true ↔ ∃ b, es.Holds b ∧ GuardedCoreProjection.Agree names b a

theorem projected_parity (es : AffineSystem Nat) (names : List Nat) :
    IsPolymorphism parityOp {a | ∃ b, es.Holds b ∧ GuardedCoreProjection.Agree names b a} := by
  intro a ha
  choose w hw agree using ha
  have closed : IsPolymorphism parityOp {b | es.Holds b} := parity_op_eq.symm ▸ es.isPolymorphism_parity
  exact ⟨_,closed w hw,fun x hx => congrArg parityOp (funext fun i => agree i x hx)⟩

theorem affine_projection_iff (f : CNF Nat) :
    ExactAffineProjection f ↔ IsPolymorphism parityOp (Models f) := by
  classical
  constructor
  · rintro ⟨es, names, same⟩ a ha
    exact (same _).mpr (projected_parity es names a (fun i => (same (a i)).mp (ha i)))
  · intro closed
    let V := {x // x ∈ f.vars.toFinset}
    let lift (a : V → Bool) (x : Nat) := if hx : x ∈ f.vars.toFinset then a ⟨x,hx⟩ else false
    let R : Set (V → Bool) := {a | f.eval (lift a) = true}
    have preserves : IsPolymorphism parityOp R := by
      intro a ha
      have eq (x : Nat) (hx : x ∈ f.vars) :
          lift (fun y => parityOp (fun i => a i y)) x = parityOp (fun i => lift (a i) x) := by
        simp [lift,hx]
      exact (CNF.eval_congr eq).trans (closed (fun i => lift (a i)) ha)
    obtain ⟨es, describes⟩ := (isPolymorphism_parity_iff_exists_affineSystem R).mp (parity_op_eq ▸ preserves)
    let global : AffineSystem Nat := es.map fun e => ⟨e.vars.map Subtype.val, e.rhs⟩
    have exactRows (a : Nat → Bool) : f.eval a = true ↔ global.Holds a := by
      have holds : global.Holds a ↔ es.Holds (a ∘ Subtype.val) := by
        simp only [global,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,List.map_map]
      have restore (x : Nat) (hx : x ∈ f.vars) : lift (a ∘ Subtype.val) x = a x := by
        simp [lift,hx]
      have desc : f.eval (lift (a ∘ Subtype.val)) = true ↔ es.Holds (a ∘ Subtype.val) :=
        describes _
      exact ((CNF.eval_congr restore) ▸ desc).trans holds.symm
    refine ⟨global, f.vars, fun a => ⟨fun model => ⟨a,(exactRows a).mp model,fun _ _ => rfl⟩,?_⟩⟩
    rintro ⟨b,model,agree⟩
    exact (CNF.eval_congr agree).symm.trans ((exactRows b).mpr model)

theorem quotient_affine_iff {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    ExactAffineProjection (RailQuotient.run s) ↔ ExactAffineProjection f :=
  (affine_projection_iff _).trans ((observed_quotient_invariant parity_dual width hit).trans
    (affine_projection_iff f).symm)

end CanonicalResidual.ColourApexFold.PaletteBoundary.RailInvariants
