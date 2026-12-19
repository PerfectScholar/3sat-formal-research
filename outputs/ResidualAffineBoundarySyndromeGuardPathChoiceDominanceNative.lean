import ResidualAffineBoundarySyndromeGuardPathChoiceDominance

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly precedes_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (compatible)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev O := encOracle
private abbrev W := encPair O C
private abbrev P := encPair R L
private abbrev OC := encOption C
private abbrev OL := encOption L
private abbrev OP := encOption P
private abbrev Answer := encOption B

private theorem compatible_poly : ComputableInPolyTime
    (fun p : Oracle × Literal Nat × Literal Nat => compatible p.1 p.2.1 p.2.2)
      (encPair O (encPair L L)) B := by
  let args := snd O (encPair L L)
  let bit := args.snd'.snd'
  let dual := args.snd'.fst'.prod (bool_not.comp bit)
  exact bool_not.comp (precedes_poly.comp ((fst O (encPair L L)).prod (args.fst'.prod dual)))

attribute [local irreducible] ComputableInPolyTime encList encPair in
theorem watch_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => watch p.1 p.2) (encPair C R) R := by
  let ctx := fst (encPair C R) R
  let different := bool_not.comp (beq (snd (encPair C R) R) ctx.snd')
  exact (flatten L).comp (filterWithInput (test := fun (p : CNF Nat × Clause Nat) s => s != p.2)
    (fst C R) different)

private abbrev Offer := encPair (encPair O R) (encPair L L)
private abbrev Drop := encPair (encPair O (encPair R R)) L

attribute [local irreducible] ComputableInPolyTime encList encPair compatible in
theorem transfers_poly :
    ComputableInPolyTime
      (fun p : (Oracle × Clause Nat) × Literal Nat × Literal Nat => transfers p.1.1 p.1.2 p.2.1 p.2.2) Offer B := by
  let src := fst Offer L
  let pair := src.snd'
  let sample := snd Offer L
  let o := src.fst'.fst'
  let old := compatible_poly.comp (o.prod (pair.fst'.prod sample))
  let new := compatible_poly.comp (o.prod (pair.snd'.prod sample))
  let all := allWithInput (test := fun (p : (Oracle × Clause Nat) × Literal Nat × Literal Nat) l =>
    !compatible p.1.1 p.2.1 l || compatible p.1.1 p.2.2 l) (fst (encPair O R) (encPair L L)).snd'
    (bool_or' (bool_not.comp old) new)
  let context := fst (encPair O R) (encPair L L)
  let fresh := (snd (encPair O R) (encPair L L)).snd'
  exact bool_and' (compatible_poly.comp (context.fst'.prod (fresh.prod fresh))) all

attribute [local irreducible] ComputableInPolyTime encList encPair transfers in
theorem dropOK_poly :
    ComputableInPolyTime (fun p : (Oracle × Clause Nat × Clause Nat) × Literal Nat =>
      dropOK p.1.1 p.1.2.1 p.1.2.2 p.2) Drop B := by
  let ctx := fst Drop L
  let first := ctx.fst'
  let fresh := snd Drop L
  let prepare := (first.fst'.prod first.snd'.fst').prod (ctx.snd'.prod fresh)
  let test := bool_and' (bool_not.comp (beq fresh ctx.snd')) (transfers_poly.comp prepare)
  exact anyWithInput (test := fun (p : (Oracle × Clause Nat × Clause Nat) × Literal Nat) fresh =>
    (fresh != p.2) && transfers p.1.1 p.1.2.1 p.2 fresh)
    (fst (encPair O (encPair R R)) L).snd'.snd' test

attribute [local irreducible] ComputableInPolyTime encList encPair watch dropOK in
theorem candidate_poly :
    ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Clause Nat => candidate p.1.1 p.1.2 p.2)
      (encPair W R) OL := by
  let base := fst W R
  let row := snd W R
  let context := base.fst'.prod ((watch_poly.comp (base.snd'.prod row)).prod row)
  let input := encPair O (encPair R R)
  let choose := findWithInput (test := fun (p : Oracle × Clause Nat × Clause Nat) l =>
    dropOK p.1 p.2.1 p.2.2 l) (snd O (encPair R R)).snd' dropOK_poly
  exact choose.comp context

attribute [local irreducible] ComputableInPolyTime encList encPair candidate in
theorem deletion_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => deletion p.1 p.2) W OP := by
  let item := optionMapWithInput (f := fun (p : (Oracle × CNF Nat) × Clause Nat) l => (p.2,l))
    candidate_poly (((fst (encPair W R) L).snd').prod (snd (encPair W R) L))
  exact findSome_poly (snd O C) item

theorem erase_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => erase p.1 p.2) P R :=
  filterWithInput (test := fun (p : Clause Nat × Literal Nat) l => l != p.2) (fst R L)
    (bool_not.comp (beq (snd P L) (fst P L).snd'))

attribute [local irreducible] ComputableInPolyTime encList encPair erase in
private theorem replace_poly : ComputableInPolyTime
    (fun p : (Clause Nat × Literal Nat) × Clause Nat => replace p.1.1 p.1.2 p.2) (encPair P R) R :=
  (beq (snd P R) (fst P R).fst').ite (erase_poly.comp (fst P R)) (snd P R)

attribute [local irreducible] ComputableInPolyTime encList encPair replace deletion in
theorem step_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat => step p.1 p.2) W OC := by
  let ctx := fst (encPair W P) R
  let rows := mapWithInput (f := fun (p : (Oracle × CNF Nat) × (Clause Nat × Literal Nat)) s =>
    replace p.2.1 p.2.2 s) (fst W P).snd' (replace_poly.comp (ctx.snd'.prod (snd (encPair W P) R)))
  exact optionMapWithInput (f := fun (p : Oracle × CNF Nat) a => p.2.map (replace a.1 a.2)) deletion_poly rows

attribute [local irreducible] ComputableInPolyTime encList encPair step in
private theorem tick_poly : ComputableInPolyTime tick W W := by
  let choose := optionElimWithInput (body := fun (p : Work) out => (p.1,out)) step_poly id'
    ((fst W C).fst'.prod (snd W C))
  exact choose.of_enc_eq (fun p => by
    change W (tick p) = W ((step p.1 p.2).elim p (fun out => (p.1,out)))
    cases h : step p.1 p.2 <;> simp [tick,h])

private theorem tick_bits (p : Work) : (W (tick p)).length ≤ (W p).length := by
  cases h : step p.1 p.2 with
  | none => simp [tick,h]
  | some out =>
    obtain ⟨⟨row,old⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
    have shorter : (C (p.2.map (replace row old))).length ≤ (C p.2).length :=
      length_encList_map_le _ _ (fun s _ => length_encList_sublist L (replace_sublist row old s))
    simp only [tick,h,Option.getD_some,W,length_encPair]
    omega

private theorem iterate_bits (p : Work) (n : Nat) : (W (tick^[n] p)).length ≤ (W p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_bits _).trans ih

theorem close_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat => close p.1 p.2) W C := by
  let total := (length_list L).comp ((flatten L).comp (snd O C))
  let count := unary_add' total (const (encOut := encUnary) 1)
  let iter := iterate count (id' (encIn := W)) tick_poly PolyBounded.self
    (fun p n _ => iterate_bits p n)
  exact iter.snd'

attribute [local irreducible] ComputableInPolyTime encList encPair close ChoiceComponents.run in
theorem run_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => run cap p.1 p.2) W Answer :=
  (ChoiceComponents.run_poly cap).comp ((fst O C).prod close_poly)

def attempt (cap : Nat) (f : CNF Nat) : Option Bool :=
  run cap (build (OneMiddle.binaryPart f)) (OneMiddle.widePart f)

theorem attempt_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : attempt cap f = some b) :
    b = true ↔ f.Satisfiable :=
  (run_exact (OneMiddle.binaryPart_width f) found).trans
    (exists_congr (fun a => OneMiddle.partition_exact f a))

private theorem narrow_poly : ComputableInPolyTime OneMiddle.narrow R B :=
  (unary_le' (length_list L) (const 2)).of_enc_eq (fun _ => by simp only [OneMiddle.narrow])

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) C Answer := by
  let core := build_poly.comp (filter narrow_poly)
  exact (run_poly cap).comp (core.prod (filter (bool_not.comp narrow_poly)))

def solveCNF (width localCap cap fallback : Nat) (f : CNF Nat) : Option Bool :=
  (attempt cap f).orElse fun _ => ChoiceComponents.solveCNF width localCap cap fallback f

theorem solveCNF_exact {width localCap cap fallback : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF width localCap cap fallback f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt cap f with
  | none => exact ChoiceComponents.solveCNF_exact (by simpa only [solveCNF,h,Option.orElse_none] using found)
  | some a =>
    have eq : a = b := by simpa only [solveCNF,h,Option.orElse_some,Option.some.injEq] using found
    exact eq ▸ attempt_exact h

attribute [local irreducible] attempt ChoiceComponents.solveCNF in
theorem solveCNF_poly (width localCap cap fallback : Nat) :
    ComputableInPolyTime (solveCNF width localCap cap fallback) C Answer :=
  orElse_poly (attempt_poly cap) (ChoiceComponents.solveCNF_poly width localCap cap fallback)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance
