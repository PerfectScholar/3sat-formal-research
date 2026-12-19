import ResidualAffineParityInterface

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (Eqn Equations encEqn)
open TwoTerminal (localRows_poly)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions regions_poly)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev E := encEqn
private abbrev B := encBool
private abbrev O := encOption B
private abbrev N := encNat
private abbrev V := encList N
private abbrev R := BatchBinary.encRow
private abbrev J := encOption G
private abbrev Js := encList J
private abbrev Gs := encList G

set_option maxHeartbeats 1300000

theorem local_core_poly :
    ComputableInPolyTime (fun p : Equations × Support => localCore p.1 p.2) (encPair G V) G := by
  let X := encPair (encPair G V) E
  let e := snd (encPair G V) E
  let names := encAffineEquation_vars_polyTime N e
  let env := fst X N
  let ask := contains env.fst'.snd' (snd X N)
  let test := allWithInput (test := fun (p : (Equations × Support) × Eqn) v => p.1.2.contains v)
    names ask
  exact filterWithInput (test := fun (p : Equations × Support) (e : Eqn) => e.vars.all p.2.contains)
    (fst G V) test

private theorem fragment_poly :
    ComputableInPolyTime (fun p : Support × Eqn => fragment p.1 p.2) (encPair V E) E := by
  let X := encPair V E
  let e := snd V E
  let inside := filterWithInput (test := fun (p : Support × Eqn) v => p.1.contains v)
    (encAffineEquation_vars_polyTime N e) (contains (fst X N).fst' (snd X N))
  exact encAffineEquation_mk_polyTime N inside (const false)

private theorem directions_poly : ComputableInPolyTime directions G G :=
  map (encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N (id' (encIn := E)))
    (const false))

theorem interface_for_poly :
    ComputableInPolyTime (fun p : (Equations × Support) × Equations => interfaceFor p.1.1 p.1.2 p.2)
      (encPair (encPair G V) G) G := by
  let X := encPair G V
  have changed : ComputableInPolyTime (fun p : (Equations × Support) × Eqn => fragment p.1.2 p.2)
      (encPair X E) E := fragment_poly.comp ((fst X E).snd'.prod (snd X E))
  have fragments : ComputableInPolyTime (fun p : Equations × Support => p.1.map (fragment p.2)) X G :=
    mapWithInput (f := fun (p : Equations × Support) e => fragment p.2 e) (fst G V) changed
  have input : ComputableInPolyTime (fun p : (Equations × Support) × Equations =>
      (directions p.2,p.1.1.map (fragment p.1.2))) (encPair X G) (encPair G G) :=
    (directions_poly.comp (snd X G)).prod (fragments.comp (fst X G))
  exact (AffineRelativeBasis.select_poly.comp input).of_enc_eq (fun _ => rfl)

theorem interface_poly :
    ComputableInPolyTime (fun p : Equations × Support => interface p.1 p.2) (encPair G V) G := by
  have inputs : ComputableInPolyTime (fun p : Equations × Support => (p,localCore p.1 p.2))
      (encPair G V) (encPair (encPair G V) G) := id'.prod local_core_poly
  exact (interface_for_poly.comp inputs).of_enc_eq (fun _ => rfl)

theorem local_solve_poly : ComputableInPolyTime localSolve M O := by
  let result := (optionSome B).comp (snd M B)
  exact (optionElimWithInput (body := fun (_ : State) b => some b) (AffineRelativeBasis.solveRank_poly 2)
    BatchRepair.attempt_poly result).of_enc_eq (fun s => by cases h : AffineRelativeBasis.solveRank 2 s <;>
      simp [localSolve,h])

private theorem at_bit_poly : ComputableInPolyTime (fun p : Eqn × Bool => atBit p.1 p.2) (encPair E B) E :=
  encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N (fst E B)) (snd E B)

private theorem admit_poly :
    ComputableInPolyTime (fun p : Eqn × Bool × Bool => admit p.1 p.2.1 p.2.2) (encPair E (encPair B B)) G := by
  let e := fst E (encPair B B)
  let flags := snd E (encPair B B)
  let row (b : Bool) := cons' (at_bit_poly.comp (e.prod (const b))) (const [])
  let one := flags.snd'.ite (const []) (row false)
  let two := flags.snd'.ite (row true) (const [impossible])
  exact (flags.fst'.ite one two).of_enc_eq (fun _ => rfl)

private theorem run_pin_poly (b : Bool) :
    ComputableInPolyTime (fun p : State × Eqn => localSolve (atBit p.2 b :: p.1.1,p.1.2)) (encPair M E) O := by
  let s := fst M E
  let step := at_bit_poly.comp ((snd M E).prod (const b))
  exact local_solve_poly.comp ((cons' step s.fst').prod s.snd')

private theorem checks_one_poly :
    ComputableInPolyTime (fun p : State × Eqn =>
      (localSolve (atBit p.2 false :: p.1.1,p.1.2)).bind fun l =>
        (localSolve (atBit p.2 true :: p.1.1,p.1.2)).map (admit p.2 l)) (encPair M E) J := by
  let X := encPair M E
  let Y := encPair X B
  let test₁ := (run_pin_poly true).comp (fst X B)
  let ctx := fst Y B
  let second := admit_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.prod (snd Y B)))
  let map₁ := optionMapWithInput (f := fun (p : (State × Eqn) × Bool) b => admit p.1.2 p.2 b) test₁ second
  exact (optionElimWithInput (body := fun (p : State × Eqn) l =>
    (localSolve (atBit p.2 true :: p.1.1,p.1.2)).map (admit p.2 l)) (run_pin_poly false)
    (const (encOut := J) none) map₁).of_enc_eq (fun p => by
      cases localSolve (atBit p.2 false :: p.1.1,p.1.2) <;> rfl)

theorem checks_poly :
    ComputableInPolyTime (fun p : State × Equations => checks p.1 p.2) (encPair M G) J := by
  let zero := local_solve_poly.comp (fst M G)
  let lit := (snd (encPair M G) B).ite (const (encOut := G) []) (const [impossible])
  let check₀ := optionMapWithInput (f := fun (_ : State × Equations) flag => if flag then [] else [impossible]) zero lit
  let empty := (listIsEmpty' E).comp (snd M G)
  let one := beq ((length_list E).comp (snd M G)) (const 1)
  let head := (headD (encA := E) (encL := encList E) impossible).comp (snd M G)
  let check₁ := checks_one_poly.comp ((fst M G).prod head)
  exact (empty.ite check₀ (one.ite check₁ (const none))).of_enc_eq
    (fun p => by
      obtain ⟨s,basis⟩ := p
      rcases basis with _ | ⟨e,_ | ⟨d,rest⟩⟩ <;> rfl)

theorem packet_poly : ComputableInPolyTime (fun p : State × Support => packet p.1 p.2) (encPair M V) J := by
  let src := fst M V
  let args := src.fst'.prod (snd M V)
  let cut := localRows_poly.comp (src.snd'.prod (snd M V))
  let local_ := (local_core_poly.comp args).prod cut
  exact checks_poly.comp (local_.prod (interface_poly.comp args))

theorem reports_poly : ComputableInPolyTime reports M Js :=
  mapWithInput (f := packet) (regions_poly.comp (snd G C)) packet_poly

private theorem assemble_poly : ComputableInPolyTime (fun p : Equations × List (Option Equations) =>
    assemble p.1 p.2) (encPair G Js) G := by
  let one : ComputableInPolyTime (fun p : Option Equations => p.toList) J Gs := by
    have single := cons' (snd J G) (const (encOut := Gs) [])
    exact (optionElimWithInput (body := fun (_ : Option Equations) x => [x])
      (id' (encIn := J)) (const (encOut := Gs) []) single).of_enc_eq (fun o => by cases o <;> rfl)
  have kept : ComputableInPolyTime (fun ps : List (Option Equations) => ps.filterMap id) Js Gs :=
    (flatMapWithInput (f := fun (_ : List (Option Equations)) (x : Option Equations) => x.toList)
      id' (one.comp (snd Js J))).of_enc_eq (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  have flat : ComputableInPolyTime (fun xs : List Equations => xs.flatten) Gs G :=
    (flatMapWithInput (f := fun (_ : List Equations) (x : Equations) => x) id' (snd Gs G)).of_enc_eq
      (fun _ => by simp only [List.flatMap_id']; rfl)
  exact listAppend' (fst G Js) (flat.comp (kept.comp (snd G Js)))

theorem finish_poly : ComputableInPolyTime (fun p : Equations × List (Option Equations) => finish p.1 p.2)
    (encPair G Js) J := by
  let ready := allWithInput (test := fun (_ : Equations × List (Option Equations)) r => r.isSome)
    (snd G Js) (optionIsSome (snd (encPair G Js) J))
  exact (ready.ite ((optionSome G).comp assemble_poly) (const none)).of_enc_eq (fun _ => rfl)

theorem compile_for_poly {offer : State → Support → Option Equations}
    (emit : ComputableInPolyTime (fun p : State × Support => offer p.1 p.2) (encPair M V) J) :
    ComputableInPolyTime (fun s => compileFor s (offer s)) M J := by
  have replies : ComputableInPolyTime (fun s => (regions s.2).map (offer s)) M Js :=
    mapWithInput (f := offer) (regions_poly.comp (snd G C)) emit
  let blocked := contains (snd G C) (const (encOut := R) [])
  exact (blocked.ite (const (some [impossible])) (finish_poly.comp ((fst G C).prod replies))).of_enc_eq
    (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile M J :=
  (compile_for_poly (offer := packet) packet_poly).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt M O :=
  optionMapWithInput (f := fun (_ : State) e => XORSAT.solve e) (compile_poly.comp BatchRepair.expose_poly)
    (XORSAT.computableInPolyTime_solve.comp (snd M G))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface
