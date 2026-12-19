import ResidualProbeSharedSeedPairCoverSeparatorBranch

/-! The bounded branching search has a uniform bit bound under the power guard. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverSeparator (screen)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev G := encPair Es Ns
private abbrev CutsEnc := encList Ns
private abbrev Q := encPair G U
private abbrev S := encPair G CutsEnc

set_option maxHeartbeats 1100000

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2)
      (encPair Es E) B := by
  let rows := fst Es E
  let pair := snd Es E
  exact bool_or' (contains rows pair) (contains rows (pair.snd'.prod pair.fst'))

theorem chooseNeighbor_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => chooseNeighbor p.1 p.2) G (encOption N) := by
  let ctx := encPair G N
  let q := fst ctx N
  let y := snd ctx N
  have adjacentTo := adjacent_poly.comp (q.fst'.fst'.prod (q.snd'.prod y))
  have has := anyWithInput (test := fun (p : (Edges × List Nat) × Nat) y => adjacent p.1.1 p.2 y)
    (fst G N).snd' adjacentTo
  have vacant := bool_not.comp (contains (fst G N).snd' (snd G N))
  exact findWithInput (test := fun (p : Edges × List Nat) x => !p.2.contains x && p.2.any (adjacent p.1 x))
    (vertices_poly.comp (fst Es Ns)) (bool_and' vacant has)

private theorem extend_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => extend p.1 p.2) G Ns :=
  optionElimWithInput (body := fun (p : Edges × List Nat) x => x :: p.2)
    chooseNeighbor_poly (snd Es Ns) (cons' (snd G N) (fst G N).snd')

theorem packet_poly (cap : Nat) : ComputableInPolyTime (packet cap) Es Ns := by
  induction cap with
  | zero =>
    exact (listTakeWithInput vertices_poly (const (encOut := U) 1)).of_enc_eq (fun _ => rfl)
  | succ cap ih =>
    exact (extend_poly.comp (id'.prod ih)).of_enc_eq
      (fun g => by simp [packet,iterate_succ_apply',Function.comp_apply])

theorem largeBlock_poly (cap : Nat) : ComputableInPolyTime (largeBlock cap) Es (encOption Es) := by
  let b := snd Es Es
  have count := (length_list N).comp (vertices_poly.comp b)
  exact findWithInput (test := fun (_ : Edges) block => decide (cap < (vertices block).length))
    Components.split_poly (unary_lt' (const cap) count)

theorem obstruction_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Edges × List Nat => obstruction cap p.1 p.2) G (encOption Ns) := by
  cases cap with
  | zero =>
    have first := (ComputableInPolyTime.head? N).comp (snd Es Ns)
    exact optionMapWithInput (f := fun (_ : Edges × List Nat) x => [x])
      first (cons' (snd G N) (const []))
  | succ c =>
    have component := (largeBlock_poly (c+1)).comp CoverPlateau.inner_poly
    exact optionMapWithInput (f := fun (_ : Edges × List Nat) block => packet (c+1) block)
      component ((packet_poly (c+1)).comp (snd G Es))

theorem alive_poly : ComputableInPolyTime (fun p : List Nat × List Nat => alive p.1 p.2)
    (encPair Ns Ns) Ns :=
  (AutarkyProfile.dedup_poly N).comp CoverSeparator.remaining_poly

attribute [local irreducible] obstruction alive

theorem children_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat => children cap p.1.1 p.1.2 p.2)
      (encPair G Ns) CutsEnc := by
  let i := encPair G Ns
  let q := fst G Ns
  let names := alive_poly.comp (q.snd'.prod (snd G Ns))
  have cause := (obstruction_poly cap).comp (q.fst'.prod names)
  have done := cons' (snd G Ns) (const ([] : Cuts))
  let ctx := fst (encPair i Ns) N
  let x := snd (encPair i Ns) N
  have branch := mapWithInput (f := fun (p : ((Edges × List Nat) × List Nat) × List Nat) x =>
    x :: p.1.2) (snd i Ns) (cons' x ctx.fst'.snd')
  exact optionElimWithInput (body := fun (p : (Edges × List Nat) × List Nat) xs =>
    xs.map (· :: p.2)) cause done branch

private def transition (cap : Nat) (p : (Edges × List Nat) × Cuts) :
    (Edges × List Nat) × Cuts := (p.1,layer cap p.1.1 p.1.2 p.2)

private theorem transition_poly (cap : Nat) : ComputableInPolyTime (transition cap) S S := by
  have current := flatMapWithInput
    (f := fun (p : (Edges × List Nat) × Cuts) cut => children cap p.1.1 p.1.2 cut) (snd G CutsEnc)
    ((children_poly cap).comp ((fst S Ns).fst'.prod (snd S Ns)))
  exact (fst G CutsEnc).prod current

private theorem transition_iterate (cap i : Nat) (g : Edges) (region : List Nat) :
    (transition cap)^[i] ((g,region),[[]]) = ((g,region),paths i cap g region) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih]
    simp [transition,paths,iterate_succ_apply']

theorem permitted_poly : ComputableInPolyTime permitted Q B := by
  have width := snd G U
  have size := (length_list N).comp (fst G U).snd'
  have bound := unary_to_binary.comp (unary_add' size (const 1))
  exact binary_le' (binary_two_pow.comp width) bound

theorem safeWidth_poly : ComputableInPolyTime safeWidth Q U :=
  permitted_poly.ite (snd G U) (const 0)

theorem small_front {p : Query} {i : Nat} (cap : Nat) (limit : i ≤ safeWidth p) :
    (paths i cap p.1.1 p.1.2).length ≤ (p.1.2.length+1)^(cap+1) := by
  have guard := (Nat.pow_le_pow_right (by decide : 0 < 2) limit).trans (safeWidth_pow p)
  calc
    _ ≤ (cap+1)^i := paths_bound ..
    _ ≤ (2^(cap+1))^i := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = (2^i)^(cap+1) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left guard _

private def bitCap (cap : Nat) (p : Query) : Nat :=
  2*(G p.1).length+1 + (p.1.2.length+1)^(cap+1)*(2*(p.2*(2*(Ns p.1.2).length+1))+1)

theorem state_bound (cap : Nat) (p : Query) (i : Nat) (limit : i ≤ safeWidth p) :
    (S ((transition cap)^[i] (p.1,[[]]))).length ≤ bitCap cap p := by
  have eq : (transition cap)^[i] (p.1,[[]]) = (p.1,paths i cap p.1.1 p.1.2) := by
    exact transition_iterate ..
  rw [eq]
  have each {cut : List Nat} (h : cut ∈ paths i cap p.1.1 p.1.2) :
      (Ns cut).length ≤ p.2*(2*(Ns p.1.2).length+1) := by
    have info := paths_legal h
    have size := info.bounded.trans (limit.trans (safeWidth_le p))
    have bound := length_encList_le N cut
      (fun x hx => length_le_encList_of_mem N (info.inside hx))
    exact bound.trans (Nat.mul_le_mul_right _ size)
  have words := length_encList_le Ns (paths i cap p.1.1 p.1.2) (fun _ h => each h)
  have fit : (CutsEnc (paths i cap p.1.1 p.1.2)).length ≤
      (p.1.2.length+1)^(cap+1)*(2*(p.2*(2*(Ns p.1.2).length+1))+1) :=
    words.trans (Nat.mul_le_mul_right _ (small_front cap limit))
  change (encPair G CutsEnc (p.1,paths i cap p.1.1 p.1.2)).length ≤ bitCap cap p
  rw [length_encPair]
  exact Nat.add_le_add_left fit _

private theorem bitCap_polyBounded (cap : Nat) :
    PolyBounded (fun p => (Q p).length) (bitCap cap) := by
  have ctx : PolyBounded (fun p : Query => (Q p).length) (fun p => (G p.1).length) :=
    (fst G U).polyBounded_length
  have names : PolyBounded (fun p : Query => (Q p).length) (fun p => (Ns p.1.2).length) :=
    (fst G U).snd'.polyBounded_length
  have length : PolyBounded (fun p : Query => (Q p).length) (fun p => p.1.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list N).comp (fst G U).snd').polyBounded_length
  have width : PolyBounded (fun p : Query => (Q p).length) Prod.snd := by
    simpa only [encUnary_apply,List.length_replicate] using (snd G U).polyBounded_length
  have count := (length.add (.const 1)).pow (cap+1)
  have row := ((PolyBounded.const 2).mul names).add (.const 1)
  have field := ((PolyBounded.const 2).mul (width.mul row)).add (.const 1)
  exact (((PolyBounded.const 2).mul ctx).add (.const 1)).add (count.mul field)

private theorem safePaths_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query => paths (safeWidth p) cap p.1.1 p.1.2) Q CutsEnc := by
  have initial : ComputableInPolyTime (fun p : Query => (p.1,[[]])) Q S :=
    (fst G U).prod (const ([[]] : Cuts))
  have run := ComputableInPolyTime.iterate safeWidth_poly initial (transition_poly cap)
    (bitCap_polyBounded cap) (state_bound cap)
  exact ((snd G CutsEnc).comp run).of_enc_eq (fun p => by rw [Function.comp_apply,transition_iterate])

theorem boundedFind_poly (cap : Nat) : ComputableInPolyTime (boundedFind cap) Q (encOption Ns) := by
  let q := fst Q Ns
  let candidate := snd Q Ns
  have good := (CoverSeparator.screen_poly cap).comp (q.fst'.prod candidate)
  have locate := findWithInput (test := fun (p : Query) cut => screen cap p.1.1 p.1.2 cut)
    (safePaths_poly cap) good
  exact permitted_poly.ite locate (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness
