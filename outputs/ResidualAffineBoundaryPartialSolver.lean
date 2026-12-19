import ResidualAffineBoundaryPartialNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseLearning (pin pin_poly)
open AffineClauseVolume (cons_holds pin_holds Satisfiable)
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1200000

def literalSolve (p : Equations × Clause Nat) : Bool :=
  p.2.any fun l => XORSAT.solve (pin l :: p.1)

theorem literalSolve_exact (F : Equations) (r : Clause Nat) : literalSolve (F,r) = true ↔ Satisfiable (F,[r]) := by
  simp only [literalSolve,List.any_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,cons_holds]
  constructor
  · rintro ⟨l,used,a,lit,frame⟩
    have row := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,lit⟩
    exact ⟨a,frame,by simp [CNF.eval_cons,CNF.eval_nil,row]⟩
  · rintro ⟨a,frame,model⟩
    have row : r.eval a = true := by simpa [CNF.eval_cons,CNF.eval_nil] using model
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp row
    exact ⟨l,used,a,on,frame⟩

def finishOne (q : State) : Option Bool :=
  if q.2.length ≤ 1 then
    some (if q.2.isEmpty then XORSAT.solve q.1 else literalSolve (q.1,q.2.headD []))
  else none

theorem finishOne_exact {q : State} {b : Bool} (hit : finishOne q = some b) : b = true ↔ Satisfiable q := by
  rcases q with ⟨F,f⟩
  cases f with
  | nil =>
    have eq : XORSAT.solve F = b := by simpa [finishOne] using hit
    rw [← eq,XORSAT.solve_eq_true_iff]
    simp [XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
  | cons row tail =>
    cases tail with
    | nil =>
      have eq : literalSolve (F,row) = b := by simpa [finishOne] using hit
      exact eq ▸ literalSolve_exact F row
    | cons first rest => simp [finishOne] at hit

def afterCut (q : Input) : Option Bool := (trialCut (([],q.1),q.2)).bind finishOne

theorem afterCut_exact {q : Input} {b : Bool} (hit : afterCut q = some b) : b = true ↔ q.1.Satisfiable := by
  cases h : trialCut (([],q.1),q.2) with
  | none => simp [afterCut,h] at hit
  | some z =>
    have stop := finishOne_exact (by simpa [afterCut,h] using hit : finishOne z = some b)
    obtain ⟨shape,_⟩ := trialCut_spec h
    rw [stop,shape]
    constructor
    · rintro ⟨a,on⟩
      obtain ⟨c,rest,_⟩ := (trim_exact _ a).mp on
      obtain ⟨d,original,_⟩ := (onCut_exact _ _ c).mp rest
      exact ⟨d,original.2⟩
    · rintro ⟨a,on⟩
      have entry := (onCut_exact ([],q.1) q.2 a).mpr
        ⟨a,⟨by simp [AffineSystem.Holds],on⟩,fun _ _ => rfl⟩
      exact ⟨a,(trim_exact _ a).mpr ⟨a,entry,fun _ _ => rfl⟩⟩

def probe (f : CNF Nat) : Option Bool := (Automatic.candidates f).findSome? fun cut => afterCut (f,cut)

theorem probe_exact {f : CNF Nat} {b : Bool} (hit : probe f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨cut,_,yes⟩ := List.exists_of_findSome?_eq_some hit
  exact afterCut_exact yes

attribute [local irreducible] afterCut in
theorem probe_retains_cut {f : CNF Nat} {cut : List Nat} {b : Bool} (listed : cut ∈ Automatic.candidates f)
    (hit : afterCut (f,cut) = some b) : probe f = some b := by
  cases h : probe f with
  | none =>
    unfold probe at h
    have missed : afterCut (f,cut) = none := (List.findSome?_eq_none_iff.mp h) cut listed
    have impossible : (none : Option Bool) = some b := missed.symm.trans hit
    simp only [reduceCtorEq] at impossible
  | some answer =>
    have same : answer = b := Bool.eq_iff_iff.mpr
      ((probe_exact (f := f) h).trans (afterCut_exact (q := (f,cut)) hit).symm)
    rw [same]

def decideClosed (p : CNF Nat × State) : Option Bool :=
  (finishOne p.2).orElse fun _ => (probe p.1).orElse fun _ =>
    (Discovery.solve p.1).orElse fun _ => PairEnvelope.solve p.2

def solve (f : CNF Nat) : Option Bool := decideClosed (f,closure f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  unfold solve decideClosed at hit
  cases h : finishOne (closure f) with
  | some v => exact (finishOne_exact (by simpa [h] using hit : finishOne (closure f) = some b)).trans (closure_sat f)
  | none =>
    cases probeHit : probe f with
    | some v => exact probe_exact (by simpa [h,probeHit] using hit)
    | none =>
      cases old : Discovery.solve f with
      | some v => exact Discovery.solve_exact (by simpa [h,probeHit,old] using hit)
      | none => exact (PairEnvelope.solve_exact (by simpa [h,probeHit,old] using hit)).trans (closure_sat f)

theorem solve_retains_probe {f : CNF Nat} {b : Bool} (hit : probe f = some b) : solve f = some b := by
  cases h : solve f with
  | none => cases stop : finishOne (closure f) <;> simp [solve,decideClosed,stop,hit] at h
  | some result =>
    have same := Bool.eq_iff_iff.mpr ((solve_exact h).trans (probe_exact hit).symm)
    rw [same]

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev Q := encPair G C
private abbrev O := encOption B
private abbrev I := encPair C (encList encNat)

theorem literalSolve_poly : ComputableInPolyTime literalSolve (encPair G R) B := by
  let input := encPair G R
  let each := XORSAT.computableInPolyTime_solve.comp
    (cons' (pin_poly.comp (snd input L)) ((fst input L).fst'))
  exact anyWithInput (test := fun (p : Equations × Clause Nat) l => XORSAT.solve (pin l :: p.1)) (snd G R) each

theorem finishOne_poly : ComputableInPolyTime finishOne Q O := by
  let cnf := snd G C
  let small := unary_le' ((length_list R).comp cnf) (const (encOut := encUnary) 1)
  let empty := (listIsEmpty' R).comp cnf
  let base := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let head := listHeadDWithInput cnf (const (encOut := R) ([] : Clause Nat))
  let next := literalSolve_poly.comp ((fst G C).prod head)
  exact (small.ite ((optionSome B).comp (empty.ite base next)) (const none)).of_enc_eq
    (fun _ => by simp only [finishOne,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] trialCut finishOne in
theorem afterCut_poly : ComputableInPolyTime afterCut I O := by
  let prepare := ((const (encOut := G) ([] : Equations)).prod (fst C (encList encNat))).prod (snd C (encList encNat))
  let phase := trialCut_poly.comp prepare
  apply (optionElimWithInput (body := fun (_ : Input) z => finishOne z) phase (const none)
    (finishOne_poly.comp (snd I Q))).of_enc_eq
  intro q
  cases h : trialCut (([],q.1),q.2) <;> simp [afterCut,h]

theorem probe_poly : ComputableInPolyTime probe C O := findSome_poly Automatic.candidates_poly afterCut_poly

private theorem orElse_poly {T : Type} {enc : T ↪ List Bool} {first next : T → Option Bool}
    (a : ComputableInPolyTime first enc O) (b : ComputableInPolyTime next enc O) :
    ComputableInPolyTime (fun p => (first p).orElse fun _ => next p) enc O := by
  let stop := (optionSome B).comp (snd enc B)
  apply (optionElimWithInput (body := fun (_ : T) bit => some bit) a b stop).of_enc_eq
  intro x
  cases first x <;> simp

attribute [local irreducible] finishOne probe Discovery.solve PairEnvelope.solve in
theorem decideClosed_poly : ComputableInPolyTime decideClosed (encPair C Q) O := by
  let q := snd C Q
  let f := fst C Q
  let fallback := orElse_poly (Discovery.solve_poly.comp f) (PairEnvelope.solve_poly.comp q)
  let middle := orElse_poly (probe_poly.comp f) fallback
  exact orElse_poly (finishOne_poly.comp q) middle

theorem solve_poly : ComputableInPolyTime solve C O := decideClosed_poly.comp (id'.prod closure_poly)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial
