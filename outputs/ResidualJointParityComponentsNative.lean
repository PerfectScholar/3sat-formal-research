import ResidualJointParityComponents

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn)
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev M := encPair G C
private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev J := encOption M

set_option maxHeartbeats 1500000

private theorem row_support_poly : ComputableInPolyTime rowSupport E R := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  let lit : ComputableInPolyTime (fun v : Nat => (v,true)) N L :=
    id'.prod (const (encOut := B) true)
  exact (map lit).comp vars

theorem scaffold_poly : ComputableInPolyTime scaffold M C :=
  listAppend' (snd G C) ((map row_support_poly).comp (fst G C))

theorem scopes_poly : ComputableInPolyTime scopes M Vs := regions_poly.comp scaffold_poly

theorem local_state_poly : ComputableInPolyTime (fun p : State × Scope => localState p.1 p.2)
    (encPair M V) M := by
  let X := encPair M V
  let old := fst M V
  let row := snd X E
  let names := encAffineEquation_vars_polyTime N row
  let context := fst (encPair X E) N
  let touches := anyWithInput (test := fun (p : (State × Scope) × Eqn) v => p.1.2.contains v)
    names (contains context.fst'.snd' (snd (encPair X E) N))
  let affine := filterWithInput (test := fun (p : State × Scope) e => e.vars.any p.2.contains)
    old.fst' touches
  let ordinary := localRows_poly.comp (old.snd'.prod (snd M V))
  exact affine.prod ordinary

private theorem inconsistent_poly : ComputableInPolyTime inconsistent M B := by
  let row := snd M E
  let empty := (listIsEmpty' N).comp (encAffineEquation_vars_polyTime N row)
  let rhs := encAffineEquation_rhs_polyTime N row
  let bad := anyWithInput (test := fun (_ : State) e => impossibleRow e) (fst G C)
    (bool_and' empty rhs)
  let dead := contains (snd G C) (const (encOut := R) [])
  exact bool_or' dead bad

private theorem merge_answers_poly : ComputableInPolyTime mergeAnswers Os O := by
  let lost := contains (id' (encIn := Os)) (const (encOut := O) (some false))
  let all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true)
    (id' (encIn := Os)) (beq (snd Os O) (const (encOut := O) (some true)))
  exact (lost.ite (const (some false)) (all.ite (const (some true)) (const none))).of_enc_eq (fun _ => rfl)

theorem run_poly {solve : State → Option Bool} (machine : ComputableInPolyTime solve M O) :
    ComputableInPolyTime (run solve) M O := by
  have outcomes : ComputableInPolyTime (fun s => (scopes s).map fun ns => solve (localState s ns)) M Os :=
    mapWithInput (f := fun s ns => solve (localState s ns)) scopes_poly (machine.comp local_state_poly)
  exact (inconsistent_poly.ite (const (some false)) (merge_answers_poly.comp outcomes)).of_enc_eq (fun _ => rfl)

def solveBlock (k : Nat) (s : State) : Option Bool :=
  (BinaryPackets.solvePreparedPackets k s).orElse fun _ => BinaryPackets.solveCompressed k s

private theorem prepared_exact {s : State} {k : Nat} {b : Bool}
    (hit : BinaryPackets.solvePreparedPackets k s = some b) : b = true ↔ Satisfiable s := by
  cases fast : BinaryPackets.solveSmall 6 s with
  | none => exact AffineRelativeBasis.solveBudget_exact (by simpa [BinaryPackets.solvePreparedPackets,fast] using hit)
  | some v =>
    have same : v = b := by simpa [BinaryPackets.solvePreparedPackets,fast] using hit
    subst b
    exact BinaryPackets.solve_small_exact fast

theorem solve_block_exact {s : State} {k : Nat} {b : Bool} (hit : solveBlock k s = some b) :
    b = true ↔ Satisfiable s := by
  cases direct : BinaryPackets.solvePreparedPackets k s with
  | none => exact BinaryPackets.solve_compressed_exact (by simpa [solveBlock,direct] using hit)
  | some v =>
    have same : v = b := by simpa [solveBlock,direct] using hit
    subst b
    exact prepared_exact direct

private theorem solve_block_poly (k : Nat) : ComputableInPolyTime (solveBlock k) M O := by
  have direct : ComputableInPolyTime (BinaryPackets.solvePreparedPackets k) M O :=
    BinaryTorsoPath.Mixed.orElse_poly (BinaryPackets.solve_small_poly 6) (AffineRelativeBasis.solveBudget_poly k)
  exact BinaryTorsoPath.Mixed.orElse_poly direct (BinaryPackets.solve_compressed_poly k)

private theorem prepared_total {s : State} {k : Nat} (rows : s.1.length ≤ k)
    (thin : ∀ r ∈ s.2,r.length ≤ 2) : (BinaryPackets.solvePreparedPackets k s).isSome = true := by
  have fallback := (AffineRelativeBasis.solveBudget_domain k s).mpr ⟨rows,thin⟩
  cases fast : BinaryPackets.solveSmall 6 s
  · simpa [BinaryPackets.solvePreparedPackets,fast] using fallback
  · simp [BinaryPackets.solvePreparedPackets,fast]

theorem solve_block_total {s : State} {k : Nat} (rows : s.1.length ≤ k) (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    (solveBlock k s).isSome = true := by
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp (prepared_total rows thin)
  simp [solveBlock,found]

theorem solve_block_total_of_reduced_bound {s : State} {k : Nat}
    (rows : (BinaryPackets.separate (AffineRelativeBasis.project s)).1.length ≤ k)
    (thin : ∀ r ∈ s.2,r.length ≤ 2) : (solveBlock k s).isSome = true := by
  let t := BinaryPackets.separate (AffineRelativeBasis.project s)
  have shape : ∀ r ∈ t.2, r.length ≤ 2 := by
    intro r used
    change r ∈ s.2 ++ PhaseJoin.AffineWidthTwo.asCNF _ at used
    rcases List.mem_append.mp used with original | added
    · exact thin r original
    · exact PhaseJoin.AffineWidthTwo.asCNF_width _ r added
  have fallback : (BinaryPackets.solveCompressed k s).isSome = true := prepared_total rows shape
  cases first : BinaryPackets.solvePreparedPackets k s with
  | none => simpa [solveBlock,first] using fallback
  | some b => simp [solveBlock,first]

def solveDirect (k : Nat) : State → Option Bool := run (solveBlock k)

theorem solve_direct_exact {s : State} {k : Nat} {b : Bool} (hit : solveDirect k s = some b) :
    b = true ↔ Satisfiable s :=
  run_exact (fun h => solve_block_exact h) hit

theorem solve_direct_poly (k : Nat) : ComputableInPolyTime (solveDirect k) M O :=
  run_poly (solve_block_poly k)

theorem solve_direct_total_of_local_bound {s : State} {k : Nat}
    (rows : ∀ ns ∈ scopes s, (localState s ns).1.length ≤ k)
    (thin : ∀ r ∈ s.2,r.length ≤ 2) : (solveDirect k s).isSome = true :=
  run_total (fun ns active => solve_block_total (rows ns active) (fun r used => thin r (TwoTerminal.mem_local.mp used).1))

theorem solve_direct_total_of_reduced_bound {s : State} {k : Nat}
    (rows : ∀ ns ∈ scopes s,
      (BinaryPackets.separate (AffineRelativeBasis.project (localState s ns))).1.length ≤ k)
    (thin : ∀ r ∈ s.2,r.length ≤ 2) : (solveDirect k s).isSome = true :=
  run_total (fun ns active =>
    solve_block_total_of_reduced_bound (rows ns active) (fun r used => thin r (TwoTerminal.mem_local.mp used).1))

def afterExposure (s : State) : Option Bool :=
  (solveDirect 2 s).orElse fun _ =>
    (BinaryPackets.compile s).bind fun p => solveDirect 2 (BatchRepair.expose p)

theorem after_exposure_exact {s : State} {b : Bool} (hit : afterExposure s = some b) :
    b = true ↔ Satisfiable s := by
  cases direct : solveDirect 2 s with
  | none =>
    have decided : (BinaryPackets.compile s).bind (fun p => solveDirect 2 (BatchRepair.expose p)) = some b := by
      simpa [afterExposure,direct] using hit
    obtain ⟨p,compiled,done⟩ := Option.bind_eq_some_iff.mp decided
    exact (solve_direct_exact done).trans ((BatchRepair.expose_sat p).trans (BinaryPackets.compile_exact compiled))
  | some value =>
    have same : value = b := by simpa [afterExposure,direct] using hit
    subst b
    exact solve_direct_exact direct

private theorem after_exposure_poly : ComputableInPolyTime afterExposure M O := by
  have projected := (solve_direct_poly 2).comp BatchRepair.expose_poly
  have fallback : ComputableInPolyTime
      (fun s => (BinaryPackets.compile s).bind (fun p => solveDirect 2 (BatchRepair.expose p))) M O :=
    (optionElimWithInput (body := fun (_ : State) p => solveDirect 2 (BatchRepair.expose p))
      BinaryPackets.compile_poly (const (encOut := O) none) (projected.comp (snd M M))).of_enc_eq
      (fun s => by cases BinaryPackets.compile s <;> rfl)
  exact BinaryTorsoPath.Mixed.orElse_poly (solve_direct_poly 2) fallback

def attempt (s : State) : Option Bool := afterExposure (BatchRepair.expose s)

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s :=
  (after_exposure_exact hit).trans (BatchRepair.expose_sat s)

theorem attempt_poly : ComputableInPolyTime attempt M O :=
  after_exposure_poly.comp BatchRepair.expose_poly

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
