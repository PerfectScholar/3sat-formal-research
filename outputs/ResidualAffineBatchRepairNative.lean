import ResidualAffineBatchRepair

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (Equations)
open TwoTerminal (localRows_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev U := encOption V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev M := encPair G C
private abbrev P := encPair V V

set_option maxHeartbeats 1300000

theorem expose_poly : ComputableInPolyTime expose M M := by
  let hidden := AffineAbsorption.hidden_poly.comp ((id' (encIn := M)).prod (const (encOut := V) []))
  let affine := PhaseJoin.AffineRows.project_poly.comp ((fst G C).prod hidden)
  exact affine.prod (snd G C)

private theorem single_poly : ComputableInPolyTime (fun p : State => BlockRepair.select p.1 p.2) M U :=
  findWithInput (test := fun (p : State) ns => BlockRepair.ready p.1 p.2 ns)
    (BlockRepair.candidates_poly.comp (snd G C)) BlockRepair.ready_poly

theorem response_poly : ComputableInPolyTime (fun p : State => response p.1 p.2) M U := by
  let s := snd M P
  let two := optionMapWithInput (f := fun (_ : State) p => p.1 ++ p.2) TwoDirections.select_poly
    (listAppend' s.fst' s.snd')
  let answer := (optionSome V).comp (snd M V)
  exact (optionElimWithInput (body := fun (_ : State) ns => some ns) single_poly two answer).of_enc_eq
    (fun p => by cases h : BlockRepair.select p.1 p.2 <;> simp [response,h])

theorem regional_poly : ComputableInPolyTime (fun p : State × Support => regional p.1 p.2) (encPair M V) U := by
  let X := encPair M V
  let src := fst M V
  let scope := snd M V
  let selected := response_poly.comp (src.fst'.prod (localRows_poly.comp (src.snd'.prod scope)))
  let check := allWithInput (test := fun (p : State × Support × Support) v => p.2.1.contains v)
    (snd M (encPair V V)).snd' (contains (fst (encPair M (encPair V V)) N).snd'.fst'
      (snd (encPair M (encPair V V)) N))
  let raw := fst X V
  let t := snd X V
  let check' := check.comp (raw.fst'.prod (raw.snd'.prod t))
  let accept := check'.ite ((optionSome V).comp t) (const (encOut := U) none)
  let decision := optionElimWithInput (body := fun (p : State × Support) modes =>
    if modes.all p.2.contains then some modes else none) selected (const none) accept
  exact decision.of_enc_eq (fun p => by
    simp only [regional,Function.comp_apply]
    cases response p.1.1 (TwoTerminal.localRows p.1.2 p.2) <;> rfl)

theorem bank_poly : ComputableInPolyTime bank M Vs := by
  let scopes := regions_poly.comp (snd G C)
  let toList : ComputableInPolyTime (fun o : Option Support => o.toList) U Vs := by
    have single := cons' (snd U V) (const (encOut := Vs) [])
    exact (optionElimWithInput (body := fun (_ : Option Support) x => [x])
      (id' (encIn := U)) (const (encOut := Vs) []) single).of_enc_eq (fun o => by cases o <;> rfl)
  let code := flatMapWithInput (f := fun (s : State) ns => (regional s ns).toList) scopes
    (toList.comp regional_poly)
  exact code.of_enc_eq (fun s => by rw [bank,List.filterMap_eq_flatMap_toList]; rfl)

private theorem flatten_poly : ComputableInPolyTime (fun xs : List Support => xs.flatten) Vs V := by
  exact (flatMapWithInput (f := fun (_ : List Support) (ns : Support) => ns)
    (id' (encIn := Vs)) (snd Vs V)).of_enc_eq (fun _ => by simp only [List.flatMap_id'])

private theorem outside_poly :
    ComputableInPolyTime (fun p : Support × CNF Nat => BlockRepair.outside p.1 p.2) (encPair V C) C := by
  let X := encPair V C
  let u := fst X R
  let v := snd X R
  let check : ComputableInPolyTime (fun p : Support × Clause Nat => BlockRepair.touched p.1 p.2)
      (encPair V R) B :=
    anyWithInput (test := fun (p : Support × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
      (snd V R) (contains (fst (encPair V R) L).fst' (snd (encPair V R) L).fst')
  exact filterWithInput (test := fun (p : Support × CNF Nat) r => !(BlockRepair.touched p.1 r))
    (snd V C) (bool_not.comp (check.comp (u.fst'.prod v)))

attribute [local irreducible] bank BlockRepair.outside

theorem step_poly : ComputableInPolyTime (fun s : State => step s.1 s.2) M C := by
  exact (outside_poly.comp ((flatten_poly.comp bank_poly).prod (snd G C))).of_enc_eq
    (fun _ => by rw [step]; rfl)

theorem close_poly : ComputableInPolyTime close M C := by
  let f := snd G C
  let budget := (length_list R).comp f
  exact (iterateWith_spec (step := step) (fst G C) budget f step_poly
    (fun s _ out => out.Sublist s.2)
    (fun _ => List.Sublist.refl _)
    (fun s _ out _ included => (step_sublist s.1 out).trans included)
    f.polyBounded_length (fun _ _ _ _ sub => length_encList_sublist R sub)).1

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared M O :=
  JointHull.decide_prepared_poly.comp ((fst G C).prod close_poly)

theorem direct_poly : ComputableInPolyTime direct M O := solve_prepared_poly.comp expose_poly

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd G C)
  let fromPairs := solve_prepared_poly.comp (expose_poly.comp BlockRepair.after_pairs_poly)
  let whenMissing := width.ite fromPairs (const (encOut := O) none)
  let someResult := (optionSome B).comp (snd M B)
  exact (optionElimWithInput (body := fun (_ : State) b => some b) direct_poly whenMissing someResult).of_enc_eq
    (fun s => by cases h : direct s <;> simp only [attempt,h,Option.orElse_none,Option.orElse_some,
      Option.elim_none,Option.elim_some,Function.comp_apply]; rfl)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
