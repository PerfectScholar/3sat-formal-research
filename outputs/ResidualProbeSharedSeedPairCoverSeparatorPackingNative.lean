import ResidualProbeSharedSeedPairCoverSeparatorPackingReplay

/-! One growing packet list replaces the branching search in the native model. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverSeparator (Plan cacheAt)
open TwinQuotient (WeightedQuery)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev G := encPair Es Ns
private abbrev Rows := encList Ns
private abbrev Q := encPair G U
private abbrev S := encPair G Rows
private abbrev W := encPair (encPair Es Es) N
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))

set_option maxHeartbeats 1100000

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Nat)) Rows Ns := by
  simpa only [List.flatMap_id'] using
    (flatMapWithInput (f := fun (_ : Cuts) row => row) (id' (encIn := Rows)) (snd Rows Ns))

theorem addPacket_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Cuts => addPacket cap p.1.1 p.1.2 p.2) S Rows := by
  let context := fst G Rows
  let current := snd G Rows
  let previous := flatten_poly.comp current
  let active := alive_poly.comp (context.snd'.prod previous)
  have probe := (obstruction_poly cap).comp (context.fst'.prod active)
  exact optionElimWithInput (body := fun (p : (Edges × List Nat) × Cuts) hit => hit :: p.2)
    probe current (cons' (snd S Ns) (fst S Ns).snd')

private def step (cap : Nat) (p : (Edges × List Nat) × Cuts) :
    (Edges × List Nat) × Cuts := (p.1,addPacket cap p.1.1 p.1.2 p.2)

private theorem step_poly (cap : Nat) : ComputableInPolyTime (step cap) S S :=
  (fst G Rows).prod (addPacket_poly cap)

private theorem step_iterate (cap i : Nat) (q : Edges × List Nat) :
    (step cap)^[i] (q,[]) = (q,collect i cap q.1 q.2) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih,collect_step]; rfl

private def bitCap (cap : Nat) (q : Query) : Nat :=
  2*(G q.1).length+1 + q.2*(2*((cap+1)*(2*(Ns q.1.2).length+1))+1)

theorem state_bound (cap : Nat) {q : Query} {i : Nat} (limit : i ≤ q.2) :
    (S ((step cap)^[i] (q.1,[]))).length ≤ bitCap cap q := by
  rw [step_iterate]
  let pieces := collect i cap q.1.1 q.1.2
  have pack := collect_pack i cap q.1.1 q.1.2
  have each (hit : List Nat) (there : hit ∈ pieces) :
      (Ns hit).length ≤ (cap+1)*(2*(Ns q.1.2).length+1) := by
    obtain ⟨sub,inside,info⟩ := pack.mem_witness there
    have bound := length_encList_le N hit
      (fun x hx => length_le_encList_of_mem N (inside (info.inside hx)))
    simpa only [info.exactSize] using bound
  have rows := length_encList_le Ns pieces each
  have count := (collect_count i cap q.1.1 q.1.2).trans limit
  have fit := rows.trans (Nat.mul_le_mul_right _ count)
  change (encPair G Rows (q.1,pieces)).length ≤ bitCap cap q
  rw [length_encPair]
  exact Nat.add_le_add_left fit _

private theorem bitCap_polyBounded (cap : Nat) :
    PolyBounded (fun q => (Q q).length) (bitCap cap) := by
  have context : PolyBounded (fun q : Query => (Q q).length) (fun q => (G q.1).length) :=
    (fst G U).polyBounded_length
  have names : PolyBounded (fun q : Query => (Q q).length) (fun q => (Ns q.1.2).length) :=
    (fst G U).snd'.polyBounded_length
  have width : PolyBounded (fun q : Query => (Q q).length) Prod.snd := by
    simpa only [encUnary_apply,List.length_replicate] using (snd G U).polyBounded_length
  have vertex := ((PolyBounded.const 2).mul names).add (.const 1)
  have part := (PolyBounded.const (cap+1)).mul vertex
  exact (((PolyBounded.const 2).mul context).add (.const 1)).add
    (width.mul (((PolyBounded.const 2).mul part).add (.const 1)))

theorem collect_poly (cap : Nat) :
    ComputableInPolyTime (fun q : Query => collect q.2 cap q.1.1 q.1.2) Q Rows := by
  have initial : ComputableInPolyTime (fun q : Query => (q.1,([] : Cuts))) Q S :=
    (fst G U).prod (const ([] : Cuts))
  have exec := ComputableInPolyTime.iterate (snd G U) initial (step_poly cap)
    (bitCap_polyBounded cap) (fun _ _ limit => state_bound cap limit)
  exact ((snd G Rows).comp exec).of_enc_eq (fun q => by rw [Function.comp_apply,step_iterate])

attribute [local irreducible] collect CoverSeparator.screen

theorem greedyCut_poly (cap : Nat) :
    ComputableInPolyTime (fun q : Query => greedyCut q.2 cap q.1.1 q.1.2) Q (encOption Ns) := by
  have select : ComputableInPolyTime (fun q : Query => (q.1,(collect q.2 cap q.1.1 q.1.2).flatten))
      Q (encPair G Ns) := (fst G U).prod (flatten_poly.comp (collect_poly cap))
  have ready : ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat =>
      if CoverSeparator.screen cap p.1.1 p.1.2 p.2 then some p.2 else none) (encPair G Ns) (encOption Ns) :=
    (CoverSeparator.screen_poly cap).ite ((optionSome Ns).comp (snd G Ns)) (const none)
  exact (ready.comp select).of_enc_eq (fun _ => rfl)

private theorem names_poly : ComputableInPolyTime (fun q : WeightedQuery => vertices q.1.1) W Ns :=
  vertices_poly.comp (fst (encPair Es Es) N).fst'

private theorem size_poly : ComputableInPolyTime (fun q : WeightedQuery => (vertices q.1.1).length) W U :=
  (length_list N).comp names_poly

theorem rounds_poly : ComputableInPolyTime rounds W U := widthAt_poly.comp size_poly

theorem budget_poly (cap : Nat) : ComputableInPolyTime (budget cap) W U :=
  (unary_pow (cap+1)).comp (unary_add' size_poly (const 1))

attribute [local irreducible] greedyCut rounds budget

theorem build_poly (cap : Nat) : ComputableInPolyTime (build cap) W (encOption P) := by
  have graph := (fst (encPair Es Es) N).fst'
  have pick := (greedyCut_poly cap).comp ((graph.prod names_poly).prod rounds_poly)
  let q := fst W Ns
  let cut := snd W Ns
  have factors := (CoverSeparator.cacheAt_poly cap).comp ((q.prod (names_poly.comp q)).prod cut)
  exact optionElimWithInput (body := fun (q : WeightedQuery) cut => cacheAt cap q (vertices q.1.1) cut)
    pick (const none) factors

theorem replayPacked_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × Plan => replayPacked cap p.1 p.2)
      (encPair W P) N := by
  let q := fst W P
  have offers := guardedPrices_poly.comp (((budget_poly cap).comp q).prod id')
  have all := (AutarkyProfile.dedup_poly N).comp (names_poly.comp q)
  have fallback := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod all)
  exact CoverPlateau.minFold_poly.comp (offers.prod fallback)

attribute [local irreducible] replayPacked build

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) W (encOption B) :=
  optionMapWithInput (f := fun (q : WeightedQuery) (p : Plan) =>
    decide (replayPacked cap q p ≤ q.2)) (build_poly cap) (binary_le' (replayPacked_poly cap) (fst W P).snd')

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing
