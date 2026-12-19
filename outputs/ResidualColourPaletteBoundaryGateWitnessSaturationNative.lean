import ResidualColourPaletteBoundaryGateWitnessSaturationSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows build_poly)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encRows
private abbrev O := encOracle
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev OC := encPair O C
private abbrev Q := encPair OC C
private abbrev St := encPair C B
private abbrev Frames := encPair C Zs
private abbrev Fr := encPair Frames O
private abbrev F := encPair C (encPair O C)
private abbrev ScopeCode := encPair D C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B

private theorem contains_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.contains p.2) (encPair C R) B := by
  let q := encPair C R
  have test := beq (fst q R).snd' (snd q R)
  apply (anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => p.2 == r)
    (fst C R) test).of_enc_eq
  intro p
  rw [List.any_beq]

theorem fresh_poly : ComputableInPolyTime fresh Q C := by
  let q := fst OC C
  let known := listAppend' q.snd' (snd OC C)
  let context := q.fst'.prod known
  let env := fst Q R
  have check := contains_poly.comp (env.fst'.snd'.prod (snd Q R))
  have keep := filterWithInput
    (test := fun (p : Query × CNF Nat) (r : Clause Nat) => !p.1.2.contains r)
    (snd OC C) (bool_not.comp check)
  exact keep.comp ((id'.prod Generated.learn_poly).comp context)

theorem tick_poly : ComputableInPolyTime (fun q : Query × State => tick q.1 q.2) (encPair OC St) St := by
  let input := encPair OC St
  let current := snd OC St
  let learned := fresh_poly.comp ((fst OC St).prod current.fst')
  let saved := snd input C
  let prior := (fst input C).snd'.fst'
  have changeState := (listAppend' prior saved).prod ((listIsEmpty' R).comp saved)
  exact current.snd'.ite current (changeState.comp (id'.prod learned))

theorem fuel_poly : ComputableInPolyTime fuel C U := by
  let amount := (length_list L).comp (flatten L)
  let square := unary_mul' (id' (encIn := U)) id'
  let cube := unary_mul' square id'
  exact (unary_add' (unary_add' (unary_add' (const 1) id') square) cube).comp amount

private theorem words_poly (k : Nat) :
    ComputableInPolyTime (fun ls => words ls k) R C := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let base := encPair R C
    let input := encPair base L
    let q := fst input R
    have prepend := cons' q.snd' (snd input R)
    have extend := mapWithInput
      (f := fun (p : (Clause Nat × CNF Nat) × Lit) (r : Clause Nat) => p.2 :: r)
      (fst base L).snd' prepend
    have all := flatMapWithInput
      (f := fun (p : Clause Nat × CNF Nat) (l : Lit) => p.2.map (l :: ·))
      (fst R C) extend
    exact all.comp (id'.prod ih)

private theorem pool_poly : ComputableInPolyTime pool R C :=
  listAppend' (listAppend' (listAppend' (words_poly 0) (words_poly 1)) (words_poly 2)) (words_poly 3)

private theorem subperm_bits {rs poolRows : CNF Nat} (sub : rs.Subperm poolRows) :
    (C rs).length ≤ (C poolRows).length := by
  obtain ⟨permuted,order,smaller⟩ := List.subperm_iff.mp sub
  have unchanged : (C permuted).length = (C poolRows).length := by
    change (encList R permuted).length = (encList R poolRows).length
    rw [length_encList,length_encList]
    exact (order.map _).sum_eq
  exact (length_encList_sublist R smaller).trans_eq unchanged

private theorem state_bits (q : Query) (i : Nat) :
    (St ((tick q)^[i] ([],false))).length ≤ 2*(C (pool q.2.flatten)).length+2 := by
  let state : State := (tick q)^[i] ([],false)
  have bounded : Bounded q state.1 := (tick_rounds q i).1.symm ▸ rounds_bounded q i
  have rows : (C state.1).length ≤ (C (pool q.2.flatten)).length :=
    subperm_bits (bounded.1.subperm bounded.2)
  have one : (B state.2).length = 1 := by cases state.2 <;> rfl
  change (St state).length ≤ _
  rw [St,length_encPair,one]
  omega

attribute [local irreducible] tick

theorem close_poly : ComputableInPolyTime close OC C := by
  let boundPool := pool_poly.comp ((flatten L).comp (snd O C))
  have bound := ((PolyBounded.const 2).mul boundPool.polyBounded_length).add (PolyBounded.const 2)
  have loop := iterateWith (step := tick) (id' (encIn := OC)) (fuel_poly.comp (snd O C))
    (const ([],false)) tick_poly bound (fun q i _ => state_bits q i)
  exact (fst C B).comp loop

theorem closedCatalog_poly : ComputableInPolyTime closedCatalog OC C :=
  listAppend' (snd O C) close_poly

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have row : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  exact ((map row).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

attribute [local irreducible] closedCatalog Latent.reduce Latent.active

theorem selectRows_poly : ComputableInPolyTime selectRows Fr F := by
  let raw := fst Frames O
  let o := snd Frames O
  let original := (map Semantic.demand_poly).comp raw.snd'
  let extended := index_poly.comp (closedCatalog_poly.comp (o.prod original))
  let kept := Latent.active_poly.comp (o.prod raw.snd')
  let selected := (map (fst R N)).comp (Latent.reduce_poly.comp (o.prod (extended.prod kept)))
  exact raw.fst'.prod (o.prod selected)

theorem prepare_poly : ComputableInPolyTime prepare ScopeCode F :=
  selectRows_poly.comp ((id'.prod (build_poly.comp (fst C Zs))).comp Latent.openFrame_poly)

private theorem combined : ComputableInPolyTime (fun q : Prepared => q.1 ++ q.2.2) F C :=
  listAppend' (fst C (encPair O C)) (snd C (encPair O C)).snd'

theorem foldedScope_poly : ComputableInPolyTime foldedScope ScopeCode C :=
  combined.comp prepare_poly

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  Semantic.solveWith_poly.comp prepare_poly

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem foldPrepared_poly : ComputableInPolyTime foldPrepared Raw C :=
  (fst B (encPair ScopeCode R)).ite (const ([[]] : CNF Nat)) (foldedScope_poly.comp scope_poly)

theorem foldCNF_poly : ComputableInPolyTime foldCNF C C :=
  foldPrepared_poly.comp WitnessSplit.prepare_poly

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly.comp WitnessSplit.prepare_poly) Generated.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation