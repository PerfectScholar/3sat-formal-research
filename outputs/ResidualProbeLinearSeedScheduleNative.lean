import ResidualProbeLinearSeedSchedule
import ResidualBinaryTorsoCenterSubsumingNative

namespace CanonicalResidual.Probe.SupportClosure.LinearSeeds

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open HornPair (Arc adjacency neighbors)
open CanonicalResidual.BinaryTorsoPath

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev T := encPair N N
private abbrev Arcs := encList T
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Bank := encList Ns
private abbrev Setup := encPair Arcs R

set_option maxHeartbeats 800000

private theorem neighbors_poly : ComputableInPolyTime (fun p : List Arc × Nat => neighbors p.1 p.2) (encPair Arcs N) Ns := by
  let ctx := fst (encPair Arcs N) T
  let arc := snd (encPair Arcs N) T
  have keep := filterWithInput (test := fun (p : List Arc × Nat) e => e.1 == p.2) (fst Arcs N)
    (beq arc.fst' ctx.snd')
  exact (AutarkyProfile.dedup_poly N).comp ((map (snd N N)).comp keep)

theorem nearby_poly : ComputableInPolyTime (fun p : List Arc × Clause Nat => nearby p.1 p.2) Setup Ns := by
  have names := (map (fst N B)).comp (snd Arcs R)
  have around := neighbors_poly.comp ((fst Setup N).fst'.prod (snd Setup N))
  exact flatMapWithInput (f := fun (p : List Arc × Clause Nat) v => neighbors p.1 v) names around

private theorem triples_poly :
    ComputableInPolyTime (fun p : Names × Names => p.1.flatMap fun u => p.1.flatMap fun v => p.2.map fun w => [u,v,w])
      (encPair Ns Ns) Bank := by
  let D := encPair Ns Ns
  let U := encPair D N
  let V := encPair U N
  let before := fst V N
  let name := snd V N
  let emit := cons' before.fst'.snd' (cons' before.snd' (cons' name (const [])))
  have third : ComputableInPolyTime (fun p : ((Names × Names) × Nat) × Nat =>
      p.1.1.2.map fun w => [p.1.2,p.2,w]) V Bank :=
    mapWithInput (f := fun (p : ((Names × Names) × Nat) × Nat) w => [p.1.2,p.2,w]) (fst U N).fst'.snd' emit
  have second : ComputableInPolyTime (fun p : (Names × Names) × Nat => p.1.1.flatMap fun v => p.1.2.map fun w => [p.2,v,w])
      U Bank :=
    flatMapWithInput (f := fun (p : (Names × Names) × Nat) v => p.1.2.map fun w => [p.2,v,w]) (fst D N).fst' third
  exact flatMapWithInput (f := fun (p : Names × Names) u => p.1.flatMap fun v => p.2.map fun w => [u,v,w]) (fst Ns Ns) second

theorem fromRow_poly : ComputableInPolyTime (fun p : List Arc × Clause Nat => fromRow p.1 p.2) Setup Bank :=
  triples_poly.comp (((map (fst N B)).comp (snd Arcs R)).prod nearby_poly)

attribute [local irreducible] fromRow HornPair.adjacency ComputableInPolyTime in
theorem raw_poly : ComputableInPolyTime raw C Bank := by
  let D := encPair Arcs C
  have mix := fromRow_poly.comp ((fst D R).fst'.prod (snd D R))
  have plan : ComputableInPolyTime (fun d : List Arc × CNF Nat => d.2.flatMap (fromRow d.1)) D Bank :=
    flatMapWithInput (f := fun (d : List Arc × CNF Nat) r => fromRow d.1 r) (snd Arcs C) mix
  have pack : ComputableInPolyTime (fun f : CNF Nat => (HornPair.adjacency f,f)) C D :=
    HornPair.adjacency_poly.prod (id' (encIn := C))
  exact plan.comp pack

theorem canonical_poly : ComputableInPolyTime canonical Ns Ns := by
  let item := fst (encPair Ns N) N
  exact insertionSortWithInput (r := fun (_ : Names) u v => u ≤ v) id'
    (binary_le.comp (item.snd'.prod (snd (encPair Ns N) N)))

theorem schedule_poly : ComputableInPolyTime schedule C Bank := by
  have count := (length_list N).comp (AutarkyProfile.dedup_poly N)
  have three : ComputableInPolyTime (fun s : Names => s.dedup.length == 3) Ns B :=
    (decide_eq' count (const 3)).of_enc_eq (fun s => congrArg B (by
      rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
      rfl))
  exact (AutarkyProfile.dedup_poly Ns).comp (map canonical_poly |>.comp ((filter three).comp raw_poly))

theorem assignments_poly : ComputableInPolyTime assignments Ns C := by
  let V := encPair B (encPair B B)
  let ctx := fst Ns V
  let bits := snd Ns V
  let options : List (Bool × Bool × Bool) :=
    [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c => (a,b,c)
  let name (i : Nat) := listGetDWithInput ctx (const i) (0 : Nat)
  let row := cons' ((name 0).prod bits.fst')
    (cons' ((name 1).prod bits.snd'.fst') (cons' ((name 2).prod bits.snd'.snd') (const [])))
  exact (mapWithInput (f := fun (s : Names) (b : Bool × Bool × Bool) =>
    [(s.getD 0 0,b.1),(s.getD 1 0,b.2.1),(s.getD 2 0,b.2.2)]) (const options (encOut := encList V)) row).of_enc_eq
    (fun _ => rfl)

theorem learn_poly : ComputableInPolyTime learn C C := by
  have run := learned_poly.comp (id'.prod (assignments_poly.comp (snd C Ns)))
  exact (AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun f s => learned (f,s) (assignments s)) schedule_poly run)

theorem fresh_poly : ComputableInPolyTime fresh C C := by
  let q := encPair C R
  let data := fst q R
  let test := snd q R
  let r := encPair R R
  have sub : ComputableInPolyTime WidthThreeProjection.subsumes r B :=
    allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l) (fst R R)
      (contains (fst r L).snd' (snd r L))
  have known := anyWithInput (test := fun (p : CNF Nat × Clause Nat) c => WidthThreeProjection.subsumes (c,p.2))
    (fst C R) (sub.comp (test.prod data.snd'))
  exact filterWithInput (test := fun (f : CNF Nat) c => !f.any (fun r => WidthThreeProjection.subsumes (r,c)))
    learn_poly (bool_not.comp known)

theorem strengthen_poly : ComputableInPolyTime strengthen C C := listAppend' id' fresh_poly

open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation in
def solve (f : CNF Nat) : Option Bool :=
  (Subsuming.solve (strengthen f)).orElse (fun _ => Subsuming.solve f)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  exact Mixed.orElse_poly (TwoCut.CenterSelector.Saturation.Subsuming.solve_poly.comp strengthen_poly)
    TwoCut.CenterSelector.Saturation.Subsuming.solve_poly

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable := by
  apply Mixed.orElse_sound _ (fun _ => TwoCut.CenterSelector.Saturation.Subsuming.solve_exact) h
  intro a fired
  exact (TwoCut.CenterSelector.Saturation.Subsuming.solve_exact fired).trans (by simp only [CNF.Satisfiable,strengthens_exact])

end CanonicalResidual.Probe.SupportClosure.LinearSeeds
