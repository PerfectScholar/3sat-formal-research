import ResidualCompletePrimalBoundary
import ResidualDenseRecoveryNative
import ResidualTrailRestriction

namespace CanonicalResidual.DenseHub

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime DistinctSupports
open DenseCore (complete HasTwoRoots)
open TwoTerminal (localRows)

theorem certified_true {f : CNF Nat} {h : Nat} (blocked : Probe.scan 2 (f.restrict h false) = true)
    {a : Nat → Bool} (model : f.eval a = true) : a h = true := by
  cases bit : a h with
  | true => rfl
  | false =>
    have patch : Function.update a h false = a := by rw [← bit,Function.update_eq_self]
    have admits : (f.restrict h false).eval a = true := by rwa [CNF.eval_restrict,patch]
    exact (Probe.scan_sound blocked ⟨a,admits⟩).elim

theorem true_phase_sat {f : CNF Nat} {h : Nat} (blocked : Probe.scan 2 (f.restrict h false) = true) :
    (f.restrict h true).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨Function.update a h true,(CNF.eval_restrict f h true a).symm.trans yes⟩
  · rintro ⟨a,yes⟩
    refine ⟨a,?_⟩
    have patch : Function.update a h true = a := by rw [← certified_true blocked yes,Function.update_eq_self]
    rwa [CNF.eval_restrict,patch]

def pinIfCertified (f : CNF Nat) (h : Nat) : CNF Nat :=
  if Probe.scan 2 (f.restrict h false) then f.restrict h true else f

def prepare (f : CNF Nat) : CNF Nat := (DenseRecovery.locate f).elim f (pinIfCertified f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  cases h : DenseRecovery.locate f with
  | none => simp [prepare,h]
  | some v =>
    by_cases rejected : Probe.scan 2 (f.restrict v false) = true
    · simpa [prepare,h,pinIfCertified,rejected] using true_phase_sat rejected
    · simp [prepare,h,pinIfCertified,rejected]

theorem prepare_relabel {f : CNF Nat} (roots : HasTwoRoots f) (ρ : Nat → Nat)
    (injective : Function.Injective ρ) :
    prepare ((complete f).relabel ρ) = ((complete f).restrict 0 true).relabel ρ := by
  let g := (complete f).relabel ρ
  have view : DenseRecovery.Image g f ρ := ⟨fun r h => ⟨r,h,fun _ => Iff.rfl⟩,fun r h => ⟨r,h,fun _ => Iff.rfl⟩⟩
  have hub := DenseRecovery.locate_image injective view roots
  have blocked : Probe.scan 2 (g.restrict (ρ 0) false) = true := by
    rw [show g = (complete f).relabel ρ from rfl,TrailRestriction.restrict_relabel injective]
    exact Probe.trace_scan 2 _ ((hub_trace roots).relabel ρ injective)
  change prepare g = _
  rw [prepare,hub,Option.elim_some,pinIfCertified,ite_eq_left blocked]
  exact TrailRestriction.restrict_relabel injective _ _ _

theorem prepare_complete {f : CNF Nat} (roots : HasTwoRoots f) :
    prepare (complete f) = (complete f).restrict 0 true := by
  have lit : (Prod.map id id : Literal Nat → Literal Nat) = id := by
    funext l
    cases l
    rfl
  have row : (Clause.relabel id : Clause Nat → Clause Nat) = id := by
    funext r
    simp [Clause.relabel,lit]
  have identity (g : CNF Nat) : g.relabel id = g := by simp [CNF.relabel,row]
  simpa only [identity] using prepare_relabel roots id Function.injective_id

private abbrev C := encCNF
private abbrev N := encNat
private abbrev P := encPair C N

theorem pinIfCertified_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => pinIfCertified p.1 p.2) P C := by
  have branch (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.restrict p.2 b) P C :=
    TwoTerminal.restrict_poly.comp ((fst C N).prod ((snd C N).prod (const b)))
  exact ((Probe.scan_poly 2).comp (branch false)).ite (branch true) (fst C N)

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  optionElimWithInput (body := pinIfCertified) DenseRecovery.locate_poly id' pinIfCertified_poly

structure OnePortShape (f : CNF Nat) : Prop where
  exact : DistinctThree f
  primal : CompletePrimal f
  touches : localRows f (f.distinctVars.filter (· != 0)) = f
  port : (ThreePortEdges.boundary (localRows f (f.distinctVars.filter (· != 0)))
    (f.distinctVars.filter (· != 0))).toFinset = {0}
  refuted : Probe.scan 2 (f.restrict 0 false) = true

abbrev OnePortInput := {f : CNF Nat // OnePortShape f}

def encOnePort : OnePortInput ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def phaseSAT : Set OnePortInput := {q | (q.1.restrict 0 true).Satisfiable}

def certify (f : CNF Nat) : OnePortInput :=
  let g := SupportBlindReduction.reduceThreeSAT f
  let shape := SupportBlindReduction.reduceThreeSAT_shape f
  let roots := DenseCore.normalized_roots f
  ⟨complete g,DenseCore.complete_distinct shape,complete_primal roots,one_port_local shape,one_port_boundary roots,
    Probe.trace_scan 2 _ (hub_trace roots)⟩

theorem certify_poly : ComputableInPolyTime certify encCNF encOnePort :=
  (DenseCore.complete_poly.comp SupportBlindReduction.reduceThreeSAT_poly).of_enc_eq (fun _ => rfl)

theorem certify_exact (f : CNF Nat) : certify f ∈ phaseSAT ↔ f ∈ ThreeSAT :=
  (true_phase_sat (certify f).2.refuted).trans (DenseCore.reduce_correct f)

theorem one_port_phase_complete : NPComplete encOnePort phaseSAT := by
  have select : ComputableInPolyTime (fun q : OnePortInput => q.1) encOnePort C := by
    obtain ⟨_,_,code⟩ := (id' (encIn := C)).exists_degree
    exact (code.restrict _).computableInPolyTime
  let pin (q : OnePortInput) := q.1.restrict 0 true
  have pinPoly : ComputableInPolyTime pin encOnePort C :=
    TwoTerminal.restrict_poly.comp (select.prod (const (0,true)))
  have back : PolyTimeReducible encOnePort C phaseSAT ThreeSAT :=
    ⟨pin,pinPoly,fun q => by
      change (pin q).Satisfiable ↔ (∀ r ∈ pin q, r.length ≤ 3) ∧ (pin q).Satisfiable
      refine (and_iff_right (fun r hr => ?_)).symm
      obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
      exact (List.length_filter_le ..).trans (q.2.exact.1 s hs).1.le⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,
    ThreeSAT_npHard.trans ⟨certify,certify_poly,fun f => (certify_exact f).symm⟩⟩

theorem P_eq_NP_of_one_port_phase_solver (solve : OnePortInput → Bool)
    (native : ComputableInPolyTime solve encOnePort encBool)
    (correct : ∀ q, solve q = true ↔ q ∈ phaseSAT)
    {Input : Type} (enc : Input ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  one_port_phase_complete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨solve,native,fun q => (correct q).symm⟩) enc

end CanonicalResidual.DenseHub
