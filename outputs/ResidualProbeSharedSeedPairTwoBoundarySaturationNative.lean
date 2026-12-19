import ResidualProbeSharedSeedPairTwoBoundarySaturation
import ResidualProbeSharedSeedPairTwoBoundaryNative

/-! Charge shared discovery, each rewrite, and the complete saturation in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Leaves.Closure (State)
open Leaves.Closure.Joint

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev P := encPair Es U
private abbrev O := encOption P
private abbrev S := encPair P B
private abbrev C := encPair E N
private abbrev En := encPair C Ns
private abbrev Catalog := encList En
private abbrev PairingEnc := encPair En En
private abbrev Pe := encPair Es PairingEnc
private abbrev Q := encPair Es N

set_option maxHeartbeats 500000

theorem catalog_poly : ComputableInPolyTime catalog Es Catalog := by
  let cand := snd Es C
  have tagged : ComputableInPolyTime (fun p : Edges × Candidate => (p.2,region p.1 p.2))
      (encPair Es C) En := cand.prod region_poly
  exact mapWithInput (f := fun (g : Edges) q => (q,region g q)) candidates_poly tagged

theorem pairs_poly : ComputableInPolyTime pairs Es (encList PairingEnc) := by
  let root := encPair Catalog En
  let current := fst root En
  let item := snd root En
  let whole := fst Catalog En
  have group := mapWithInput (f := fun (q : List Entry × Entry) b => (q.2,b)) whole
    (current.snd'.prod item)
  have all := flatMapWithInput (f := fun (xs : List Entry) a => xs.map (a, ·))
    (id' (encIn := Catalog)) group
  exact all.comp catalog_poly

theorem aligned_poly : ComputableInPolyTime (fun p : Candidate × Candidate => aligned p.1 p.2)
    (encPair C C) B := by
  let a := fst C C
  let b := snd C C
  let u := a.fst'.fst'
  let v := a.snd'
  let x := b.fst'.fst'
  let y := b.snd'
  exact bool_or' (bool_and' (beq u x) (beq v y)) (bool_and' (beq u y) (beq v x))

theorem merge_probe_poly : ComputableInPolyTime
    (fun p : Edges × Pairing => mergeProbe p.1 p.2) Pe O := by
  let p := snd Es PairingEnc
  let g := fst Es PairingEnc
  let a := p.fst'
  let b := p.snd'
  let check := aligned_poly.comp (a.fst'.prod b.fst')
  let both := (listAppend N).comp (a.snd'.prod b.snd')
  let xs := (AutarkyProfile.dedup_poly N).comp both
  let u := a.fst'.fst'.fst'
  let v := a.fst'.snd'
  let offer := offer_poly.comp ((g.prod (u.prod v)).prod xs)
  exact (check.ite offer (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] pairs mergeProbe

theorem merge_pick_poly : ComputableInPolyTime mergePick Es (encOption PairingEnc) :=
  findWithInput (test := fun (g : Edges) q => (mergeProbe g q).isSome) pairs_poly
    (optionIsSome merge_probe_poly)

theorem merged_poly : ComputableInPolyTime merged Es O :=
  optionElimWithInput (body := mergeProbe) merge_pick_poly (const none) merge_probe_poly

theorem simplify_poly : ComputableInPolyTime simplify Es O := by
  let keep := (optionSome P).comp (snd Es P)
  have later := optionElimWithInput (body := fun (_ : Edges) q => some q)
    merged_poly Pendant.simplify_poly keep
  have all := optionElimWithInput (body := fun (_ : Edges) q => some q)
    extra_poly later keep
  exact all.of_enc_eq (fun g => by cases h : extra g <;> cases j : merged g <;> simp [simplify,h,j])

private theorem name_bits {g : Edges} {v : Nat} (present : v ∈ vertices g) :
    (N v).length ≤ (Es g).length := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp present
  have bits := length_le_encList_of_mem E he
  change (encPair N N e).length ≤ (Es g).length at bits
  rw [length_encPair] at bits
  rcases side with h | h <;> rw [h] <;> omega

theorem state_bits (g : Edges) (i : Nat) (limit : i ≤ (vertices g).length+1) :
    (S ((Neighborhood.step simplify)^[i] ((g,0),false))).length ≤
      4*((g.length+2*((vertices g).length+1))*(6*(Es g).length+3))+2*(vertices g).length+4 := by
  let s : State := (Neighborhood.step simplify)^[i] ((g,0),false)
  obtain ⟨count,labels,charge⟩ := run_resources ((g,0),false) i
  have names : vertices s.1.1 ⊆ vertices g := labels
  have rows : s.1.1.length ≤ g.length+2*((vertices g).length+1) := by
    change s.1.1.length ≤ g.length+2*i at count
    omega
  have limited (e : Nat × Nat) (he : e ∈ s.1.1) : (E e).length ≤ 3*(Es g).length+1 := by
    have left := name_bits (names (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
    have right := name_bits (names (vertices_iff.mpr ⟨e,he,.inr rfl⟩))
    change (encPair N N e).length ≤ _
    rw [length_encPair]
    omega
  have words := length_encList_le E s.1.1 limited
  have cap : (Es s.1.1).length ≤ (g.length+2*((vertices g).length+1))*(6*(Es g).length+3) := by
    have upper := Nat.mul_le_mul_right (2*(3*(Es g).length+1)+1) rows
    have eq : 2*(3*(Es g).length+1)+1 = 6*(Es g).length+3 := by omega
    rw [eq] at words upper
    exact words.trans upper
  change (vertices s.1.1).length+s.1.2 ≤ (vertices g).length+0 at charge
  change (S s).length ≤ _
  simp only [S,P,length_encPair,encUnary_apply,encBool_apply,List.length_replicate,List.length_singleton]
  omega

theorem close_poly : ComputableInPolyTime close Es P := by
  let nodes := (length_list N).comp vertices_poly
  have times : ComputableInPolyTime (fun g : Edges => (vertices g).length+1) Es U := unary_add' nodes (const 1)
  have start : ComputableInPolyTime (fun g : Edges => ((g,0),false)) Es S :=
    (id'.prod (const 0)).prod (const false)
  have rows : PolyBounded (fun g => (Es g).length) (fun g => g.length) := by
    simpa only [encUnary_apply,List.length_replicate] using (length_list E).polyBounded_length
  have vs : PolyBounded (fun g => (Es g).length) (fun g => (vertices g).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using nodes.polyBounded_length
  have rowLimit := rows.add ((PolyBounded.const 2).mul (vs.add (.const 1)))
  have cells := rowLimit.mul (((PolyBounded.const 6).mul PolyBounded.self).add (.const 3))
  have cap : PolyBounded (fun g => (Es g).length)
      (fun g => 4*((g.length+2*((vertices g).length+1))*(6*(Es g).length+3))+2*(vertices g).length+4) :=
    (((PolyBounded.const 4).mul cells).add ((PolyBounded.const 2).mul vs)).add (.const 4)
  exact (fst P B).comp (ComputableInPolyTime.iterate times start (Neighborhood.step_poly simplify_poly)
    cap state_bits)

theorem compact_poly : ComputableInPolyTime compact Q (encOption Q) :=
  apply_packet_poly.comp (id'.prod (close_poly.comp (fst Es N)))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Saturation
