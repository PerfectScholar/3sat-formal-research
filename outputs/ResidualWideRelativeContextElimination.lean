import ResidualRelativePositiveBoundaryNative
import ResidualCappedBoundaryCompilerNative
import ResidualWideRelativeHellyEliminationNative

namespace CanonicalResidual.WideRelativeCompletion.ContextElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open SameScopeTrim (Names)
open Entry.Exterior (Batch Report Ready Model stamp collect collect_spec collect_poly)
open ReportElimination (separated extract packets outside finish decideRebased transport_exact
  signedExtract signedPackets)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private def eliminateUsing {α : Type} (route : Names → CNF Nat → Option (List α))
    (summarize : CNF Nat → List α → Report → Option (CNF Nat)) (batch : Batch) (r : Report) : Option Batch :=
  if separated batch r then
    (route r.1 batch.1).bind fun es =>
      (summarize (outside r.1 batch.1) es r).map (finish batch r)
  else none

def eliminate (batch : Batch) (r : Report) : Option Batch :=
  eliminateUsing extract (fun base es report => RelativePositiveBoundary.compile base (packets es report)) batch r

def eliminateCapped (rowCap : Nat) (batch : Batch) (r : Report) : Option Batch :=
  eliminateUsing signedExtract
    (fun base es report => CappedBoundaryCompiler.compile rowCap (base,signedPackets es report)) batch r

def tryReport (rankCap : Nat) (batch : Batch) (r : Report) : Option Bool :=
  (eliminate batch r).bind (decideRebased rankCap)

def tryCapped (rowCap rankCap : Nat) (batch : Batch) (r : Report) : Option Bool :=
  (eliminateCapped rowCap batch r).bind (decideRebased rankCap)

def scan (rankCap : Nat) (batch : Batch) : Option Bool :=
  batch.2.findSome? (tryReport rankCap batch)

def scanCapped (rowCap rankCap : Nat) (batch : Batch) : Option Bool :=
  batch.2.findSome? (tryCapped rowCap rankCap batch)

def decideAfterClosure (rankCap : Nat) (batch : Batch) : Option Bool :=
  (scan rankCap batch).orElse fun _ =>
    (scanCapped 16 rankCap batch).orElse fun _ => ReportElimination.decide rankCap batch

def decide (rankCap : Nat) (batch : Batch) : Option Bool :=
  (PairCompatibility.Helly.decide batch).orElse fun _ => decideAfterClosure rankCap batch

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide rankCap)

set_option maxHeartbeats 1800000

theorem eliminate_exact {batch out : Batch} {r : Report}
    (ready : Ready batch) (seen : r ∈ batch.2) (hit : eliminate batch r = some out) :
    Ready out ∧ ∀ (a : Nat → Bool),Model out a ↔
      ∃ b : Nat → Bool,Model batch b ∧ ∀ v ∉ r.1,b v = a v := by
  unfold eliminate eliminateUsing at hit
  split at hit
  · rename_i safe
    obtain ⟨es,ex,then_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨g,comp,eq⟩ := Option.map_eq_some_iff.mp then_
    subst out
    have thin : ProjectedPins.Binary (outside r.1 batch.1) := fun c used =>
      ready.1 c (List.mem_filter.mp used).1
    obtain ⟨width,_,exactOn⟩ := RelativePositiveBoundary.compile_exact thin comp
    exact ReportElimination.finish_exact ready seen safe ex width exactOn
  · contradiction

theorem eliminate_capped_exact {rowCap : Nat} {batch out : Batch} {r : Report}
    (ready : Ready batch) (seen : r ∈ batch.2) (hit : eliminateCapped rowCap batch r = some out) :
    Ready out ∧ ∀ (a : Nat → Bool),Model out a ↔
      ∃ b : Nat → Bool,Model batch b ∧ ∀ v ∉ r.1,b v = a v := by
  unfold eliminateCapped eliminateUsing at hit
  split at hit
  · rename_i safe
    obtain ⟨es,ex,then_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨g,comp,eq⟩ := Option.map_eq_some_iff.mp then_
    subst out
    have thin : ProjectedPins.Binary (outside r.1 batch.1) := fun c used =>
      ready.1 c (List.mem_filter.mp used).1
    obtain ⟨width,exactOn⟩ := CappedBoundaryCompiler.compile_exact thin comp
    apply ReportElimination.finish_with_projection ready seen safe width
    intro a
    rw [CNF.eval_append,Bool.and_eq_true]
    exact (and_congr_right (exactOn a)).trans (ReportElimination.projected_signed_exact ready seen ex a)
  · contradiction

theorem eliminate_binary_projection {batch out : Batch} {r : Report}
    (ready : Ready batch) (seen : r ∈ batch.2) (hit : eliminate batch r = some out) :
    ∃ f : CNF Nat, ProjectedPins.Binary f ∧ ∀ a,
      f.eval a = true ↔ ∃ w : Nat → Bool, batch.1.eval w = true ∧ stamp r.1 w ∈ r.2.2 ∧
        ∀ n ∉ r.1, w n = a n := by
  unfold eliminate eliminateUsing at hit
  split at hit
  · obtain ⟨es,routed,reply⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨g,done,_⟩ := Option.map_eq_some_iff.mp reply
    have thin : ProjectedPins.Binary (outside r.1 batch.1) :=
      fun c hc => ready.1 c (List.mem_filter.mp hc).1
    obtain ⟨width,_,relation⟩ := RelativePositiveBoundary.compile_exact thin done
    refine ⟨outside r.1 batch.1 ++ g,fun c hc => (List.mem_append.mp hc).elim (thin c) (width c),fun a => ?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact (and_congr_right (relation a)).trans (ReportElimination.projected_packets_exact ready seen routed a)
  · contradiction

theorem eliminate_capped_binary_projection {rowCap : Nat} {batch out : Batch} {r : Report}
    (ready : Ready batch) (seen : r ∈ batch.2) (hit : eliminateCapped rowCap batch r = some out) :
    ∃ f : CNF Nat, ProjectedPins.Binary f ∧ ∀ a,
      f.eval a = true ↔ ∃ w : Nat → Bool, batch.1.eval w = true ∧ stamp r.1 w ∈ r.2.2 ∧
        ∀ n ∉ r.1, w n = a n := by
  unfold eliminateCapped eliminateUsing at hit
  split at hit
  · obtain ⟨es,routed,reply⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨g,done,_⟩ := Option.map_eq_some_iff.mp reply
    have thin : ProjectedPins.Binary (outside r.1 batch.1) :=
      fun c hc => ready.1 c (List.mem_filter.mp hc).1
    obtain ⟨width,relation⟩ := CappedBoundaryCompiler.compile_exact thin done
    refine ⟨outside r.1 batch.1 ++ g,fun c hc => (List.mem_append.mp hc).elim (thin c) (width c),fun a => ?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact (and_congr_right (relation a)).trans (ReportElimination.projected_signed_exact ready seen routed a)
  · contradiction

theorem eliminate_capped_domain {rowCap : Nat} {batch : Batch} {r : Report}
    {es : List ReportElimination.SignedEdge} (ready : Ready batch)
    (safe : separated batch r = true) (ex : signedExtract r.1 batch.1 = some es)
    (small : r.2.2.length ≤ rowCap) :
    (eliminateCapped rowCap batch r).isSome = true ↔
      ∃ g : CNF Nat, ProjectedPins.Binary g ∧ ∀ a,(outside r.1 batch.1).eval a = true →
        (g.eval a = true ↔ CappedBoundaryCompiler.Holds (signedPackets es r) a) := by
  have thin : ProjectedPins.Binary (outside r.1 batch.1) := fun c used =>
    ready.1 c (List.mem_filter.mp used).1
  have bound : (signedPackets es r).length ≤ rowCap := by simpa [signedPackets] using small
  simpa only [eliminateCapped,eliminateUsing,safe,ite_true,ex,Option.bind,Option.isSome_map]
    using CappedBoundaryCompiler.compile_domain (q := (outside r.1 batch.1,signedPackets es r)) thin bound

theorem scan_exact {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : scan rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  obtain ⟨r,seen,reply⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨out,replaced,result⟩ := Option.bind_eq_some_iff.mp reply
  obtain ⟨next,projection⟩ := eliminate_exact ready seen replaced
  exact transport_exact next projection result

theorem scan_capped_exact {rowCap rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : scanCapped rowCap rankCap batch = some b) :
    b = true ↔ ∃ a,Model batch a := by
  obtain ⟨r,seen,reply⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨out,replaced,result⟩ := Option.bind_eq_some_iff.mp reply
  obtain ⟨next,projection⟩ := eliminate_capped_exact ready seen replaced
  exact transport_exact next projection result

theorem decide_after_closure_exact {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : decideAfterClosure rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  cases early : scan rankCap batch with
  | none =>
    cases later : scanCapped 16 rankCap batch with
    | none =>
      exact ReportElimination.decide_exact ready
        (by simpa only [decideAfterClosure,early,later,Option.orElse_none] using hit)
    | some r =>
      have eq : r = b := by
        simpa only [decideAfterClosure,early,later,Option.orElse_none,Option.orElse_some,Option.some.injEq] using hit
      subst r
      exact scan_capped_exact ready later
  | some r =>
    have eq : r = b := by simpa only [decideAfterClosure,early,Option.orElse_some,Option.some.injEq] using hit
    subst r
    exact scan_exact ready early

theorem decide_exact {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : decide rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  cases fast : PairCompatibility.Helly.decide batch with
  | none => exact decide_after_closure_exact ready (by simpa only [decide,fast,Option.orElse_none] using hit)
  | some r =>
    have eq : r = b := by simpa only [decide,fast,Option.orElse_some,Option.some.injEq] using hit
    subst r
    exact PairCompatibility.Helly.decide_exact ready fast

theorem decide_preserves_without_closure {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : decideAfterClosure rankCap batch = some b) :
    decide rankCap batch = some b := by
  cases fast : PairCompatibility.Helly.decide batch with
  | none => simpa only [decide,fast,Option.orElse_none] using hit
  | some r =>
    have eq := Bool.eq_iff_iff.mpr
      ((PairCompatibility.Helly.decide_exact ready fast).trans (decide_after_closure_exact ready hit).symm)
    simp only [decide,fast,Option.orElse_some,eq]

private theorem after_closure_preserves {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : ReportElimination.decide rankCap batch = some b) :
    decideAfterClosure rankCap batch = some b := by
  cases early : scan rankCap batch with
  | none =>
    cases later : scanCapped 16 rankCap batch with
    | none => simpa only [decideAfterClosure,early,later,Option.orElse_none] using hit
    | some r =>
      have eq := Bool.eq_iff_iff.mpr
        ((scan_capped_exact ready later).trans (ReportElimination.decide_exact ready hit).symm)
      simp only [decideAfterClosure,early,later,Option.orElse_none,Option.orElse_some,eq]
  | some r =>
    have eq := Bool.eq_iff_iff.mpr ((scan_exact ready early).trans (ReportElimination.decide_exact ready hit).symm)
    simp only [decideAfterClosure,early,Option.orElse_some,eq]

theorem decide_preserves {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch) (hit : ReportElimination.decide rankCap batch = some b) :
    decide rankCap batch = some b :=
  decide_preserves_without_closure ready (after_closure_preserves ready hit)

theorem decide_preserves_previous {rankCap : Nat} {batch : Batch} {b : Bool}
    (ready : Ready batch)
    (hit : (scan rankCap batch).orElse (fun _ => ReportElimination.decide rankCap batch) = some b) :
    decide rankCap batch = some b := by
  cases early : scan rankCap batch with
  | none => exact decide_preserves ready (by simpa only [early,Option.orElse_none] using hit)
  | some _ =>
    apply decide_preserves_without_closure ready
    simpa only [decideAfterClosure,early,Option.orElse_some] using hit

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,seen,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ready,models⟩ := collect_spec seen
  exact (decide_exact ready result).trans models

theorem preserves {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (before : ReportElimination.attempt rankCap phaseCap s = some b) :
    attempt rankCap phaseCap s = some b := by
  obtain ⟨batch,seen,result⟩ := Option.bind_eq_some_iff.mp before
  exact Option.bind_eq_some_iff.mpr ⟨batch,seen,decide_preserves (collect_spec seen).1 result⟩

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev Es := encList (encPair L N)
private abbrev SignedEs := encList (encPair L L)
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev T := encPair C Reps
private abbrev O := encOption T
private abbrev M := encPair XORSAT.encoding C
private abbrev Answer := encOption B

attribute [local irreducible] ComputableInPolyTime encPair encList finish outside in
private theorem eliminate_using_poly {α : Type} (A : α ↪ List Bool)
    (route : Names → CNF Nat → Option (List α)) (summarize : CNF Nat → List α → Report → Option (CNF Nat))
    (routeMachine : ComputableInPolyTime (fun q : Names × CNF Nat => route q.1 q.2)
      (encPair Ns C) (encOption (encList A)))
    (summaryMachine : ComputableInPolyTime (fun q : CNF Nat × List α × Report => summarize q.1 q.2.1 q.2.2)
      (encPair C (encPair (encList A) Rep)) (encOption C)) :
    ComputableInPolyTime (fun q : Batch × Report => eliminateUsing route summarize q.1 q.2) (encPair T Rep) O := by
  let esEnc := encList A
  let Q := encPair T Rep
  let X := encPair Q esEnc
  let base := (fst T Rep).fst'
  let reduce := routeMachine.comp ((snd T Rep).fst'.prod base)
  let out : ComputableInPolyTime (fun q : Batch × Report => outside q.2.1 q.1.1) Q C :=
    ReportElimination.outside_poly.comp ((snd T Rep).fst'.prod base)
  let data := (snd Q esEnc).prod (fst Q esEnc).snd'
  let assemble : ComputableInPolyTime (fun q : (Batch × Report) × List α =>
      summarize (outside q.1.2.1 q.1.1.1) q.2 q.1.2) X (encOption C) :=
    summaryMachine.comp ((out.comp (fst Q esEnc)).prod data)
  let received := (optionSome T).comp (ReportElimination.finish_poly.comp
    ((fst X C).fst'.prod (snd X C)))
  have withEdges : ComputableInPolyTime (fun q : (Batch × Report) × List α =>
      (summarize (outside q.1.2.1 q.1.1.1) q.2 q.1.2).map (finish q.1.1 q.1.2)) X O :=
    (optionElimWithInput (body := fun (q : (Batch × Report) × List α) g => some (finish q.1.1 q.1.2 g))
      assemble (const (encOut := O) none) received).of_enc_eq
      (fun q => by
        cases summarize (outside q.1.2.1 q.1.1.1) q.2 q.1.2 <;> rfl)
  let compile := optionElimWithInput (body := fun (q : Batch × Report) es =>
      (summarize (outside q.2.1 q.1.1) es q.2).map (finish q.1 q.2))
    reduce (const (encOut := O) none) withEdges
  exact (ReportElimination.separated_poly.ite compile (const (encOut := O) none)).of_enc_eq (fun q => by
    simp only [eliminateUsing,Function.comp_apply]
    cases separated q.1 q.2 <;> cases route q.2.1 q.1.1 <;> rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList RelativePositiveBoundary.compile packets in
theorem eliminate_poly : ComputableInPolyTime (fun q : Batch × Report => eliminate q.1 q.2)
    (encPair T Rep) O := by
  have summary : ComputableInPolyTime (fun q : CNF Nat × List ReportElimination.Edge × Report =>
      RelativePositiveBoundary.compile q.1 (packets q.2.1 q.2.2))
      (encPair C (encPair Es Rep)) (encOption C) :=
    RelativePositiveBoundary.compile_poly.comp ((fst C (encPair Es Rep)).prod
      (ReportElimination.packets_poly.comp (snd C (encPair Es Rep))))
  exact eliminate_using_poly (encPair L N) extract
    (fun base es report => RelativePositiveBoundary.compile base (packets es report))
    ReportElimination.extract_poly summary

attribute [local irreducible] ComputableInPolyTime encPair encList CappedBoundaryCompiler.compile signedPackets in
theorem eliminate_capped_poly (rowCap : Nat) :
    ComputableInPolyTime (fun q : Batch × Report => eliminateCapped rowCap q.1 q.2) (encPair T Rep) O := by
  have summary : ComputableInPolyTime (fun q : CNF Nat × List ReportElimination.SignedEdge × Report =>
      CappedBoundaryCompiler.compile rowCap (q.1,signedPackets q.2.1 q.2.2))
      (encPair C (encPair SignedEs Rep)) (encOption C) :=
    (CappedBoundaryCompiler.compile_poly rowCap).comp ((fst C (encPair SignedEs Rep)).prod
      (ReportElimination.signed_packets_poly.comp (snd C (encPair SignedEs Rep))))
  exact eliminate_using_poly (encPair L L) signedExtract
    (fun base es report => CappedBoundaryCompiler.compile rowCap (base,signedPackets es report))
    ReportElimination.signed_extract_poly summary

theorem try_report_poly (rankCap : Nat) :
    ComputableInPolyTime (fun q : Batch × Report => tryReport rankCap q.1 q.2) (encPair T Rep) Answer :=
  (optionElimWithInput (body := fun (_ : Batch × Report) out => decideRebased rankCap out)
    eliminate_poly (const (encOut := Answer) none)
    ((ReportElimination.decide_rebased_poly rankCap).comp (snd (encPair T Rep) T))).of_enc_eq
    (fun q => by unfold tryReport; cases eliminate q.1 q.2 <;> rfl)

theorem try_capped_poly (rowCap rankCap : Nat) :
    ComputableInPolyTime (fun q : Batch × Report => tryCapped rowCap rankCap q.1 q.2) (encPair T Rep) Answer :=
  (optionElimWithInput (body := fun (_ : Batch × Report) out => decideRebased rankCap out)
    (eliminate_capped_poly rowCap) (const (encOut := Answer) none)
    ((ReportElimination.decide_rebased_poly rankCap).comp (snd (encPair T Rep) T))).of_enc_eq
    (fun q => by unfold tryCapped; cases eliminateCapped rowCap q.1 q.2 <;> rfl)

theorem scan_poly (rankCap : Nat) : ComputableInPolyTime (scan rankCap) T Answer :=
  findSome_poly (snd C Reps) (try_report_poly rankCap)

theorem scan_capped_poly (rowCap rankCap : Nat) : ComputableInPolyTime (scanCapped rowCap rankCap) T Answer :=
  findSome_poly (snd C Reps) (try_capped_poly rowCap rankCap)

theorem decide_poly (rankCap : Nat) : ComputableInPolyTime (decide rankCap) T Answer :=
  BinaryTorsoPath.Mixed.orElse_poly PairCompatibility.Helly.decide_poly
    (BinaryTorsoPath.Mixed.orElse_poly (scan_poly rankCap)
      (BinaryTorsoPath.Mixed.orElse_poly (scan_capped_poly 16 rankCap) (ReportElimination.decide_poly rankCap)))

theorem attempt_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (attempt rankCap phaseCap) M Answer :=
  (optionElimWithInput (body := fun (_ : State) b => decide rankCap b)
    (collect_poly rankCap phaseCap) (const (encOut := Answer) none)
    ((decide_poly rankCap).comp (snd M T))).of_enc_eq
    (fun s => by unfold attempt; cases collect rankCap phaseCap s <;> rfl)

end CanonicalResidual.WideRelativeCompletion.ContextElimination
