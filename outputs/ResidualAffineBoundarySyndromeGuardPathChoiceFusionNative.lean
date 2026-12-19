import ResidualAffineBoundarySyndromeGuardPathChoiceFusion

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domain Domains)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
  (pinOK_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4700

private abbrev L := BatchBinary.encLit
private abbrev R := encBundle
private abbrev D := encDomain
private abbrev Ds := encDomains
private abbrev O := encOracle
private abbrev B := encBool
private abbrev C := encList R
private abbrev W := encPair O Ds
private abbrev P := encPair (encPair O R) D
private abbrev Q := encPair O (encPair D D)
private abbrev F := encPair Ds (encPair D D)
private abbrev G := encPair O F
private abbrev T := encPair D R
private abbrev Ts := encList T
private abbrev Answer := encOption B
private abbrev OD := encOption Ds

private theorem check_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => checkPins p.1 p.2) (encPair O R) B :=
  pinOK_poly

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem rest_poly :
    ComputableInPolyTime (fun p : Domains × Domain × Domain => rest p.1 p.2.1 p.2.2) F Ds := by
  let src := (fst F D).snd'
  let row := snd F D
  let test := bool_and' (bool_not.comp (beq row src.fst')) (bool_not.comp (beq row src.snd'))
  exact filterWithInput (test := fun (p : Domains × Domain × Domain) r => (r != p.2.1) && (r != p.2.2))
    (fst Ds (encPair D D)) test

attribute [local irreducible] ComputableInPolyTime encPair encList checkPins in
theorem joinWith_poly : ComputableInPolyTime
    (fun p : (Oracle × Clause Nat) × Domain => joinWith p.1.1 p.1.2 p.2) P D := by
  let src := fst P R
  let both := listAppend' src.fst'.snd' (snd P R)
  let domain := mapWithInput (f := fun (p : (Oracle × Clause Nat) × Domain) r => p.1.2 ++ r)
    (snd (encPair O R) D) both
  exact filterWithInput (test := fun (p : (Oracle × Clause Nat) × Domain) r => checkPins p.1.1 r)
    domain (check_poly.comp (src.fst'.fst'.prod (snd P R)))

attribute [local irreducible] ComputableInPolyTime encPair encList joinWith in
theorem pairs_poly : ComputableInPolyTime (fun p : Oracle × Domain × Domain => pairs p.1 p.2.1 p.2.2) Q D := by
  let src := fst Q R
  let supply := (src.fst'.prod (snd Q R)).prod src.snd'.snd'
  exact flatMapWithInput (f := fun (p : Oracle × Domain × Domain) r => joinWith p.1 r p.2.2)
    (snd O (encPair D D)).fst' (joinWith_poly.comp supply)

attribute [local irreducible] ComputableInPolyTime encPair encList checkPins in
theorem profile_poly :
    ComputableInPolyTime (fun p : Oracle × Domain × Clause Nat => profile p.1 p.2.1 p.2.2)
      (encPair O (encPair D R)) D := by
  let input := encPair O (encPair D R)
  let src := fst input R
  let query := src.fst'.prod (listAppend' src.snd'.snd' (snd input R))
  exact filterWithInput (test := fun (p : Oracle × Domain × Clause Nat) r => checkPins p.1 (p.2.2 ++ r))
    (snd O (encPair D R)).fst' (check_poly.comp query)

attribute [local irreducible] ComputableInPolyTime encPair encList profile in
theorem decorated_poly :
    ComputableInPolyTime (fun p : Oracle × Domain × Domain => decorated p.1 p.2.1 p.2.2) Q Ts := by
  let src := fst Q R
  let v := snd Q R
  let tag := profile_poly.comp (src.fst'.prod (src.snd'.fst'.prod v))
  exact mapWithInput (f := fun (p : Oracle × Domain × Domain) r => (profile p.1 p.2.1 r,r))
    (snd O (encPair D D)).snd' (tag.prod v)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem lookup_poly :
    ComputableInPolyTime (fun p : List Record × Domain => lookup p.1 p.2) (encPair Ts D) D := by
  let input := encPair Ts D
  let test := beq (snd input T).fst' (fst input T).snd'
  let search := findWithInput (test := fun (p : List Record × Domain) r => r.1 == p.2)
    (fst Ts D) test
  let acc := optionElimWithInput (body := fun (_ : List Record × Domain) r => [r.2]) search
    (const []) (cons' (snd input T).snd' (const []))
  apply acc.of_enc_eq
  intro p
  change D (lookup p.1 p.2) = D ((p.1.find? (fun r => r.1 == p.2)).elim [] (fun r => [r.2]))
  unfold lookup
  cases p.1.find? (fun r => r.1 == p.2) <;> rfl

attribute [local irreducible] ComputableInPolyTime encPair encList lookup in
theorem choose_poly : ComputableInPolyTime choose Ts D := by
  let keys := (AutarkyProfile.dedup_poly D).comp (map (fst D R))
  exact flatMapWithInput (f := fun (rs : List Record) key => lookup rs key) keys lookup_poly

attribute [local irreducible] ComputableInPolyTime encPair encList decorated pairs choose rest in
theorem fuse_poly : ComputableInPolyTime
    (fun p : Oracle × Domains × Domain × Domain => fuse p.1 p.2.1 p.2.2.1 p.2.2.2) G Ds := by
  let setup := ((fst O F).prod (snd O F).snd').prod (rest_poly.comp (snd O F))
  let data := fst Q Ds
  let shell := snd Q Ds
  let scope := (flatten R).comp shell
  let menu := pairs_poly.comp data
  let representatives := choose_poly.comp (decorated_poly.comp (data.fst'.prod (scope.prod menu)))
  exact (cons' representatives shell).comp setup

private theorem bytes_poly :
    ComputableInPolyTime (fun ds : Domains => (encDomains ds).length) Ds encUnary :=
  length_bits.comp (ComputableInPolyTime.of_eq (encOut := encBits) (fun _ => rfl))

attribute [local irreducible] ComputableInPolyTime encPair encList fuse in
theorem gate_poly : ComputableInPolyTime
    (fun p : Oracle × Domains × Domain × Domain => gate p.1 p.2.1 p.2.2.1 p.2.2.2) G OD := by
  let ready := ((snd O F).fst').prod fuse_poly
  let old := fst Ds Ds
  let new := snd Ds Ds
  let shrinks := unary_lt' ((length_list D).comp new) ((length_list D).comp old)
  let fits := unary_le' (bytes_poly.comp new) (bytes_poly.comp old)
  let guard := bool_and' shrinks fits
  apply ((guard.ite ((optionSome Ds).comp new) (const none)).comp ready).of_enc_eq
  intro p
  let out := fuse p.1 p.2.1 p.2.2.1 p.2.2.2
  change OD (if out.length < p.2.1.length ∧ (encDomains out).length ≤ (encDomains p.2.1).length
    then some out else none) = OD (if (decide (out.length < p.2.1.length) &&
      decide ((encDomains out).length ≤ (encDomains p.2.1).length)) = true then some out else none)
  simp only [Bool.and_eq_true,decide_eq_true_eq]

attribute [local irreducible] ComputableInPolyTime encPair encList gate in
theorem step_poly :
    ComputableInPolyTime (fun p : Oracle × Domains => step p.1 p.2) W OD := by
  let input := encPair W D
  let ctx := fst input D
  let args := ctx.fst'.fst'.prod (ctx.fst'.snd'.prod (ctx.snd'.prod (snd input D)))
  have scan : ComputableInPolyTime
      (fun p : (Oracle × Domains) × Domain => p.1.2.findSome? (gate p.1.1 p.1.2 p.2)) input OD :=
    findSome_poly (fst W D).snd' (gate_poly.comp args)
  exact findSome_poly (snd O Ds) scan

attribute [local irreducible] ComputableInPolyTime encPair encList step in
private theorem tick_poly : ComputableInPolyTime tick W W := by
  let built := optionElimWithInput (body := fun (p : State) out => (p.1,out)) step_poly id'
    ((fst W Ds).fst'.prod (snd W Ds))
  apply built.of_enc_eq
  intro p
  change W (tick p) = W ((step p.1 p.2).elim p (fun out => (p.1,out)))
  cases h : step p.1 p.2 <;> simp [tick,h]

private theorem tick_bits (p : State) : (W (tick p)).length ≤ (W p).length := by
  cases h : step p.1 p.2 with
  | none => simp [tick,h]
  | some out =>
    have fits : (Ds out).length ≤ (Ds p.2).length := (step_spec h).2.1
    simp only [tick,h,Option.getD_some,W,length_encPair]
    omega

private theorem iterate_bits (p : State) (n : Nat) : (W (tick^[n] p)).length ≤ (W p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_bits _).trans ih

theorem close_poly : ComputableInPolyTime (fun p : Oracle × Domains => close p.1 p.2) W Ds := by
  let count := unary_add' ((length_list D).comp (snd O Ds)) (const (encOut := encUnary) 1)
  let iter := iterate count (id' (encIn := W)) tick_poly PolyBounded.self
    (fun p n _ => iterate_bits p n)
  exact iter.snd'

theorem singletonMenus_poly : ComputableInPolyTime singletonMenus C Ds :=
  map (map (cons' (id' (encIn := L)) (const [])))

def finish (o : Oracle) (ds : Domains) : Option Bool :=
  PairCompatibility.decideDomains o (close o ds)

theorem finish_exact {o : Oracle} {ds : Domains} {b : Bool} (hit : finish o ds = some b) :
    b = true ↔ CompatibilityClosure.Feasible o ds :=
  (PairCompatibility.decide_domains_exact hit).trans (close_exact o ds)

theorem finish_poly : ComputableInPolyTime (fun p : Oracle × Domains => finish p.1 p.2) W Answer :=
  PairCompatibility.decide_domains_poly.comp ((fst O Ds).prod close_poly)

def attempt (f : CNF Nat) : Option Bool :=
  let o := build (OneMiddle.binaryPart f)
  finish o (singletonMenus (ChoiceDominance.close o (OneMiddle.widePart f)))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable := by
  have binary := OneMiddle.binaryPart_width f
  exact ((finish_exact hit).trans (singletonMenus_exact binary)).trans
    ((ChoiceDominance.close_exact binary).trans (exists_congr (OneMiddle.partition_exact f)))

attribute [local irreducible] ComputableInPolyTime encList encPair finish ChoiceDominance.close singletonMenus in
theorem attempt_poly : ComputableInPolyTime attempt C Answer := by
  have narrow : ComputableInPolyTime OneMiddle.narrow R B :=
    (unary_le' (length_list L) (const 2)).of_enc_eq (fun _ => by simp only [OneMiddle.narrow])
  have core : ComputableInPolyTime OneMiddle.binaryPart C C := filter narrow
  have wide : ComputableInPolyTime OneMiddle.widePart C C := filter (bool_not.comp narrow)
  have block : ComputableInPolyTime (fun f => (build (OneMiddle.binaryPart f),OneMiddle.widePart f))
      C (encPair O C) := (build_poly.comp core).prod wide
  have domains : ComputableInPolyTime (fun p : Oracle × CNF Nat => singletonMenus (ChoiceDominance.close p.1 p.2))
      (encPair O C) Ds := singletonMenus_poly.comp ChoiceDominance.close_poly
  have pilot : ComputableInPolyTime
      (fun p : Oracle × CNF Nat => finish p.1 (singletonMenus (ChoiceDominance.close p.1 p.2))) (encPair O C) Answer :=
    finish_poly.comp ((fst O C).prod domains)
  exact pilot.comp block

def solveCNF (width localCap cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt f).orElse fun _ => ChoiceDominance.solveCNF width localCap cap fallback f

theorem solveCNF_exact {width localCap cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF width localCap cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt f with
  | none => exact ChoiceDominance.solveCNF_exact (by simpa [solveCNF,h] using hit)
  | some a =>
    have eq : a = b := by simpa [solveCNF,h] using hit
    exact eq ▸ attempt_exact h

attribute [local irreducible] attempt ChoiceDominance.solveCNF in
theorem solveCNF_poly (width localCap cap fallback : Nat) :
    ComputableInPolyTime (solveCNF width localCap cap fallback) C Answer :=
  orElse_poly attempt_poly (ChoiceDominance.solveCNF_poly width localCap cap fallback)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion
