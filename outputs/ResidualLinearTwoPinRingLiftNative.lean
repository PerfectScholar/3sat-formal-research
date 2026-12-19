import ResidualLinearTwoPinRingLiftGeometry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.LinearTwoPinMinimum.RingLift

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime DistinctSupports
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 2200000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF

private theorem name_poly : ComputableInPolyTime (fun p : Nat × Nat => name p.1 p.2) (encPair N N) N :=
  binary_add' (binary_pair' (fst N N) (snd N N)) (const 2)

private theorem period_poly : ComputableInPolyTime period C U :=
  unary_mul' (const 2) (unary_add' (length_list R) (const 2))

private theorem guardedEdge_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Nat => guardedEdge p.1.1 p.1.2 p.2) (encPair (encPair U N) U) R := by
  let data := fst (encPair U N) U
  let i := snd (encPair U N) U
  let next := unary_succ.comp i
  let target := (beq next data.fst').ite (const 0 (encOut := U)) next
  let guard := unary_to_binary.comp (unary_mod' i (const 2))
  let first := name_poly.comp (data.snd'.prod (unary_to_binary.comp i))
  let last := name_poly.comp (data.snd'.prod (unary_to_binary.comp target))
  have output := cons' (guard.prod (const true (encOut := encBool)))
    (cons' (first.prod (const false (encOut := encBool)))
      (cons' (last.prod (const true (encOut := encBool))) (const ([] : Clause Nat) (encOut := R))))
  exact output.of_enc_eq (by
    rintro ⟨⟨n,v⟩,i⟩
    by_cases wraps : i+1 = n <;> simp [guardedEdge,edge,Ring.successor,wraps,Function.comp_apply])

private theorem guardedTrack_poly : ComputableInPolyTime
    (fun p : Nat × Nat => (List.range p.1).map (guardedEdge p.1 p.2)) (encPair U N) C := by
  exact mapWithInput (f := fun (p : Nat × Nat) i => guardedEdge p.1 p.2 i)
    (unary_range' (fst U N)) guardedEdge_poly

theorem guards_poly : ComputableInPolyTime guards C C := by
  let vars : ComputableInPolyTime CNF.distinctVars C (encList N) := CNF.computableInPolyTime_distinctVars N
  exact flatMapWithInput (f := fun (f : CNF Nat) v => (List.range (period f)).map (guardedEdge (period f) v))
    vars (guardedTrack_poly.comp ((period_poly.comp (fst C N)).prod (snd C N)))

private theorem payloadRow_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => payloadRow p.1 p.2) (encPair R U) R := by
  let data := fst (encPair R U) L
  let atom := snd (encPair R U) L
  let i := binary_mul' (const 2) (unary_to_binary.comp data.snd')
  let v := name_poly.comp (atom.fst'.prod i)
  exact mapWithInput (f := fun (p : Clause Nat × Nat) (l : Literal Nat) => (name l.1 (2*p.2),l.2))
    (fst R U) (v.prod atom.snd')

theorem payload_poly : ComputableInPolyTime payload C C :=
  (map payloadRow_poly).comp (zipIdx R)

theorem lift_poly : ComputableInPolyTime lift C C := listAppend' guards_poly payload_poly

theorem restrict_pins_poly : ComputableInPolyTime (fun f : CNF Nat => f.restrictList pins) C C :=
  FloodClosure.restrictList_poly.comp (id'.prod (const pins))

theorem cofactor_poly : ComputableInPolyTime cofactor C C :=
  (restrict_pins_poly.comp lift_poly).of_enc_eq (fun f => congrArg C (lift_pins f).symm)

abbrev GuardedInput := {g : CNF Nat // ∃ f, DistinctThree f ∧ g = lift f}

abbrev QuotientInput := {g : CNF Nat // ∃ f, DistinctThree f ∧ g = BinaryQuotient.prepare (cofactor f)}

def encGuarded : GuardedInput ↪ List Bool := (Function.Embedding.subtype _).trans C

def encQuotient : QuotientInput ↪ List Bool := (Function.Embedding.subtype _).trans C

def GuardedSAT : Set GuardedInput := {g | (g.val.restrictList pins).Satisfiable}

def QuotientSAT : Set QuotientInput := {g | g.val.Satisfiable}

theorem guarded_shape (g : GuardedInput) : HornPair.LinearThree g.1 ∧ g.1.Satisfiable ∧
    SevenDiagrams.hasUnit (g.1,pins) = false := by
  obtain ⟨f,shape,eq⟩ := g.2
  rw [eq]
  exact ⟨lift_linear shape,lift_sat f (fun r hr empty => by
    have h := (shape.1 r hr).1
    simp [empty] at h),no_unit shape⟩

theorem cofactor_width {f : CNF Nat} (shape : DistinctThree f) : ∀ r ∈ cofactor f, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with binary | ternary
  · rw [binary_width binary]
    decide
  · exact (payload_width shape ternary).le

private def frontend (f : CNF Nat) : GuardedInput :=
  ⟨lift (SupportBlindReduction.reduceThreeSAT f),_,SupportBlindReduction.reduceThreeSAT_shape f,rfl⟩

private theorem frontend_poly : ComputableInPolyTime frontend C encGuarded :=
  (lift_poly.comp SupportBlindReduction.reduceThreeSAT_poly).of_enc_eq (fun _ => rfl)

private theorem frontend_correct (f : CNF Nat) : f ∈ ThreeSAT ↔ frontend f ∈ GuardedSAT := by
  change f ∈ ThreeSAT ↔ ((lift (SupportBlindReduction.reduceThreeSAT f)).restrictList pins).Satisfiable
  rw [lift_pins,cofactor_sat]
  exact (SupportBlindReduction.reduceThreeSAT_correct f).trans
    (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f))

private theorem guarded_cnf_poly : ComputableInPolyTime (fun g : GuardedInput => g.1) encGuarded C := by
  obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id C C).exists_degree
  exact (code.restrict _).computableInPolyTime

private theorem quotient_cnf_poly : ComputableInPolyTime (fun g : QuotientInput => g.1) encQuotient C := by
  obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id C C).exists_degree
  exact (code.restrict _).computableInPolyTime

theorem guarded_complete : NPComplete encGuarded GuardedSAT := by
  have forward : PolyTimeReducible C encGuarded ThreeSAT GuardedSAT := ⟨frontend,frontend_poly,frontend_correct⟩
  have back : PolyTimeReducible encGuarded C GuardedSAT ThreeSAT := by
    refine ⟨fun g => g.1.restrictList pins,restrict_pins_poly.comp guarded_cnf_poly,?_⟩
    intro g
    obtain ⟨f,shape,eq⟩ := g.2
    change (g.1.restrictList pins).Satisfiable ↔
      (∀ r ∈ g.1.restrictList pins,r.length ≤ 3) ∧ (g.1.restrictList pins).Satisfiable
    rw [eq,lift_pins]
    exact (and_iff_right (cofactor_width shape)).symm
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans forward⟩

def after (g : GuardedInput) : QuotientInput :=
  ⟨BinaryQuotient.prepare (g.1.restrictList pins),by
    obtain ⟨f,shape,eq⟩ := g.2
    exact ⟨f,shape,by rw [eq,lift_pins]⟩⟩

theorem after_poly : ComputableInPolyTime after encGuarded encQuotient :=
  (BinaryQuotient.prepare_poly.comp (restrict_pins_poly.comp guarded_cnf_poly)).of_enc_eq (fun _ => rfl)

theorem guarded_reduces_quotient : PolyTimeReducible encGuarded encQuotient GuardedSAT QuotientSAT :=
  ⟨after,after_poly,fun g => (BinaryQuotient.prepare_sat (g.1.restrictList pins)).symm⟩

theorem quotient_complete : NPComplete encQuotient QuotientSAT := by
  have back : PolyTimeReducible encQuotient C QuotientSAT ThreeSAT := by
    refine ⟨Subtype.val,quotient_cnf_poly,?_⟩
    intro g
    obtain ⟨f,shape,eq⟩ := g.2
    change g.1.Satisfiable ↔ (∀ r ∈ g.1,r.length ≤ 3) ∧ g.1.Satisfiable
    rw [eq]
    exact (and_iff_right (BinaryQuotient.prepare_width (cofactor_width shape))).symm
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,
    guarded_complete.2.trans guarded_reduces_quotient⟩

theorem P_eq_NP_of_quotient_solver (solve : QuotientInput → Bool)
    (time : ComputableInPolyTime solve encQuotient encBool)
    (correct : ∀ g, solve g = true ↔ g.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ after ∘ frontend)
    (time.comp (after_poly.comp frontend_poly)) _ enc
  intro f
  exact (correct _).trans ((BinaryQuotient.prepare_sat _).trans (frontend_correct f).symm)

end CanonicalResidual.LinearTwoPinMinimum.RingLift
