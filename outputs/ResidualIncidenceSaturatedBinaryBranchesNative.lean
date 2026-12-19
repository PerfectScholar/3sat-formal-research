import ResidualBinaryBankFactoringNative
import ResidualIncidenceSaturatedBinaryBranches
import ResidualIncidenceSaturatedRelativeRoundsNative

namespace CanonicalResidual.BinaryBankHull.Factoring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev C := encCNF
private abbrev N := encNat
private abbrev O := encOption C
private abbrev K := encPair N encBanks
private abbrev D := encPair N encOutput

theorem pack_poly : ComputableInPolyTime (fun p : Nat × Banks => pack p.1 p.2) K FourCube.encQuad := by
  let cubeAt (i : Nat) := IncidenceSaturated.cube_poly.comp
    ((fst N encBanks).prod (listGetDWithInput (snd N encBanks) (const i) ([] : CNF Nat)))
  exact (cubeAt 0).prod ((cubeAt 1).prod ((cubeAt 2).prod (cubeAt 3)))

theorem translate_poly : ComputableInPolyTime translate D O := by
  let view := snd N encOutput
  have input := view.fst'.prod (pack_poly.comp ((fst N encOutput).prod view.snd'))
  let h := (fst D C).snd'.fst'
  unfold translate
  exact optionMapWithInput (f := fun p g => p.2.1 ++ g)
    (FourCube.Relative.synth_poly.comp input) (listAppend' h (snd D C))

theorem compile_four_poly : ComputableInPolyTime compileFour K O := by
  let fs := snd N encBanks
  let picked := fst K encOutput
  have build := optionElimWithInput (body := fun p out => translate (p.1,out))
    (factor_poly.comp fs) (const none)
    (translate_poly.comp (picked.fst'.prod (snd K encOutput)))
  have matchPoly : ComputableInPolyTime (fun p : Nat × Banks => match factor p.2 with
      | none => none | some out => translate (p.1,out)) K O := by
    apply build.of_enc_eq
    intro p
    change O (match factor p.2 with | none => none | some out => translate (p.1,out)) =
      O ((factor p.2).elim none (fun out => translate (p.1,out)))
    cases factor p.2 <;> rfl
  unfold compileFour
  exact (beq ((length_list C).comp fs) (const 4)).ite matchPoly (const none)

end CanonicalResidual.BinaryBankHull.Factoring

namespace CanonicalResidual.IncidenceSaturated.BinaryBranches

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C
private abbrev Fs := BinaryBankHull.Factoring.encBanks

private theorem exterior_poly : ComputableInPolyTime Relative.exteriorBinary I C := by
  let r := BatchBinary.encRow
  have small : ComputableInPolyTime (fun p : Input × Clause Nat => decide (p.2.length ≤ 2))
      (encPair I r) B :=
    unary_le' ((length_list BatchBinary.encLit).comp (snd I r)) (const 2)
  unfold Relative.exteriorBinary
  exact filterWithInput (test := fun (_ : Input) (r : Clause Nat) => decide (r.length ≤ 2))
    retained_poly small

theorem banks_poly : ComputableInPolyTime banks I Fs := by
  let branch (x y : Bool) :=
    listAppend' (snd I C) ((frame_poly x y).comp (fst I C))
  have assemble : ComputableInPolyTime withExterior (encPair I C) Fs :=
    cons' (branch false false) (cons' (branch false true)
      (cons' (branch true false) (cons' (branch true true) (const []))))
  exact assemble.comp (id'.prod exterior_poly)

theorem compile_poly : ComputableInPolyTime compile I O := by
  let selected := snd C (encPair N N)
  have different := ComputableInPolyTime.bne selected.fst' selected.snd'
  have combined := BinaryBankHull.Factoring.compile_four_poly.comp (selected.fst'.prod banks_poly)
  unfold compile
  exact different.ite (optionMapWithInput (f := finish) combined finish_poly) (const none)

abbrev ScanInput := CNF Nat × List Nat

def scanSecond (d : ScanInput) (x : Nat) : Option (CNF Nat) :=
  d.2.findSome? fun y => compile (d.1,x,y)

def scan (d : ScanInput) : Option (CNF Nat) := d.2.findSome? (scanSecond d)

def reduce (f : CNF Nat) : Option (CNF Nat) := scan (f,f.distinctVars)

theorem reduce_pair {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ x y, x ∈ f.distinctVars ∧ y ∈ f.distinctVars ∧ compile (f,x,y) = some g := by
  unfold reduce scan at hit
  obtain ⟨before,x,after,hx,picked,_⟩ := List.findSome?_eq_some_iff.mp hit
  unfold scanSecond at picked
  obtain ⟨earlier,y,later,hy,found,_⟩ := List.findSome?_eq_some_iff.mp picked
  have xLive : x ∈ f.distinctVars := by
    change x ∈ (f,f.distinctVars).2
    rw [hx]
    simp
  have yLive : y ∈ f.distinctVars := by
    change y ∈ (f,f.distinctVars).2
    rw [hy]
    simp
  exact ⟨x,y,xLive,yLive,found⟩

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,found⟩ := reduce_pair hit
  exact compile_sat found

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g)
    (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,_,_,_,found⟩ := reduce_pair hit
  exact compile_width found width

private abbrev S := encPair C Ns

private theorem scan_second_poly : ComputableInPolyTime
    (fun p : ScanInput × Nat => scanSecond p.1 p.2) (encPair S N) O := by
  let d := fst S N
  let base := fst (encPair S N) N
  have build := compile_poly.comp (base.fst'.fst'.prod (base.snd'.prod (snd (encPair S N) N)))
  unfold scanSecond
  exact findSome_poly (offer := fun (q : ScanInput × Nat) y => compile (q.1.1,q.2,y)) d.snd' build

theorem reduce_poly : ComputableInPolyTime reduce C O := by
  have run : ComputableInPolyTime scan S O := by
    unfold scan
    exact findSome_poly (offer := scanSecond) (snd C Ns) scan_second_poly
  exact run.comp (id'.prod (CNF.computableInPolyTime_distinctVars N))

def sourceStep (f : CNF Nat) : CNF Nat :=
  let g := Relative.Rounds.sourceSweep f
  (reduce g).getD g

theorem source_step_three (f : CNF Nat) : sourceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have old := Relative.Rounds.source_sweep_width f
  cases hit : reduce (Relative.Rounds.sourceSweep f)
  · rw [sourceStep,hit,Option.getD_none]
    exact (and_iff_right old).trans (Relative.Rounds.source_sweep_sat f)
  · rename_i g
    have width := reduce_width hit old
    rw [sourceStep,hit,Option.getD_some]
    exact (and_iff_right width).trans ((reduce_sat hit).trans (Relative.Rounds.source_sweep_sat f))

attribute [local irreducible] reduce Relative.Rounds.sourceSweep in
theorem source_step_poly : ComputableInPolyTime sourceStep C C := by
  unfold sourceStep
  have run : ComputableInPolyTime (fun g : CNF Nat => (reduce g).getD g) C C :=
    optionGetDWithInput reduce_poly (id' (encIn := C))
  exact run.comp Relative.Rounds.source_sweep_poly

end CanonicalResidual.IncidenceSaturated.BinaryBranches
