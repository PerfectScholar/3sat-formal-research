import ResidualPrivateLinkCoreRecovery

namespace CanonicalResidual.TwoTerminal.ThreeBoundaryPadding.Recovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem body_poly : ComputableInPolyTime body C C := by
  let marked := beq (binary_mod' (fst N B) (const 128)) (const 3)
  have test : ComputableInPolyTime isBody R B :=
    allWithInput id' (marked.comp (snd R L))
  have unname : ComputableInPolyTime (fun l : Literal Nat => (bodyName l.1,l.2)) L L :=
    (binary_div' (fst N B) (const 128)).prod (snd N B)
  exact (map (map unname)).comp (filter test)

end CanonicalResidual.TwoTerminal.ThreeBoundaryPadding.Recovery

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.Recovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000
set_option maxRecDepth 4200
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Query := encPair C N
private abbrev RowQuery := encPair C R

private theorem first_poly : ComputableInPolyTime firstName R N :=
  (headD (encA := L) (encL := R) (1,false)).fst'.of_enc_eq
    (fun r => by cases r <;> rfl)

private theorem second_poly : ComputableInPolyTime secondName R N := by
  have rest := ComputableInPolyTime.tail (encA := L) (encL := R)
  have name := (headD (encA := L) (encL := R) (0,false)).fst'.comp rest
  exact name.of_enc_eq (fun r => by cases r with
    | nil => rfl
    | cons l ls => cases ls <;> rfl)

private theorem copy_poly : ComputableInPolyTime copyName N B :=
  bool_and' (beq (binary_mod' id' (const 2)) (const 1))
    (beq (binary_mod' (binary_div' id' (const 2)) (const 14)) (const 1))

private theorem isCore_poly : ComputableInPolyTime isCore R B :=
  allWithInput id' ((copy_poly.comp (fst N B)).comp (snd R L))

private theorem marker_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => marker p.1 p.2)
    (encPair N R) B := by
  let a := first_poly.comp (snd N R)
  let b := second_poly.comp (snd N R)
  exact bool_and' (beq (binary_mod' a (const 2)) (const 0))
    (beq b (binary_add' (fst N R) (const 2)))

private theorem lookup_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => lookup p.1 p.2) Query N := by
  let args := (fst Query R).snd'.prod (snd Query R)
  let found := findWithInput (test := fun (p : CNF Nat × Nat) r => marker p.2 r)
    (fst C N) (marker_poly.comp args)
  let name := first_poly.comp (optionGetDWithInput found (const ([] : Clause Nat)))
  exact binary_div' name (const 2)

attribute [local irreducible] lookup in
private theorem readRow_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => readRow p.1 p.2)
    RowQuery R := by
  let l := snd RowQuery L
  let args := (fst RowQuery L).fst'.prod l.fst'
  exact mapWithInput (f := fun (p : CNF Nat × Clause Nat) (l : Literal Nat) => (lookup p.1 l.1,l.2))
    (snd C R) ((lookup_poly.comp args).prod l.snd')

attribute [local irreducible] isCore readRow in
theorem readEncoding_poly : ComputableInPolyTime readEncoding C C :=
  mapWithInput (f := fun (f : CNF Nat) r => readRow f r) (filter isCore_poly) readRow_poly

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.Recovery

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open PinSummary.ExteriorScope

set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

theorem readSource_poly : ComputableInPolyTime readSource C C :=
  LinearEncoding.Recovery.readEncoding_poly.comp TwoTerminal.ThreeBoundaryPadding.Recovery.body_poly

attribute [local irreducible] LinearEncoding.encode TwoTerminal.ThreeBoundaryPadding.pad
  AffineEmptyThreeEncoding.Recovery.sameRows in
theorem verify_poly (cap : Nat) : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => verify cap p.1 p.2)
    (encPair C C) B := by
  let g := snd C C
  let rebuilt := (TwoTerminal.ThreeBoundaryPadding.pad_poly cap).comp (LinearEncoding.encode_poly.comp g)
  exact bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp g)
    (AffineEmptyThreeEncoding.Recovery.sameRows_poly.comp ((fst C C).prod rebuilt))

attribute [local irreducible] readSource verify in
theorem recover_poly (cap : Nat) : ComputableInPolyTime (recover cap) C (encOption C) :=
  ((verify_poly cap).comp (id'.prod readSource_poly)).ite
    ((optionSome C).comp readSource_poly) (const none)

attribute [local irreducible] recover SharedBinaryProbeClosure.run in
theorem runRecovered_poly (cap : Nat) : ComputableInPolyTime (runRecovered cap) C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) g => SharedBinaryProbeClosure.run g)
    (recover_poly cap) (const (none : Option Bool)) (SharedBinaryProbeClosure.run_poly.comp (snd C C))
  exact result.of_enc_eq (fun f => by cases h : recover cap f <;> simp [runRecovered,h])

attribute [local irreducible] runRecovered Saturation.run in
theorem run_poly : ComputableInPolyTime run C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (runRecovered_poly 0) Saturation.run_poly ((optionSome B).comp (snd C B))
  exact result.of_enc_eq (fun f => by cases h : runRecovered 0 f <;> simp [run,h])

attribute [local irreducible] run sourceImage in
theorem P_eq_NP_of_image_coverage
    (covered : ∀ f : CNF Nat, ∃ b, run (sourceImage f) = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let verdict (f : CNF Nat) := (run (sourceImage f)).getD false
  have time : ComputableInPolyTime verdict C B :=
    optionGetDWithInput (run_poly.comp source_poly) (const false)
  have inP : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨verdict,time,?_⟩
    intro f
    obtain ⟨b,answer⟩ := covered f
    simpa only [verdict,answer,Option.getD_some] using ((run_exact answer).trans (source_correct f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered
