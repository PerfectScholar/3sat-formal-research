import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturation
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev P := encList R
private abbrev Rep := encPair Ns (encPair P P)
private abbrev Reps := encList Rep
private abbrev E := encPair C Reps
private abbrev S := encPair B E
private abbrev M := encPair XORSAT.encoding C
private abbrev J := encPair N L
private abbrev O := encOption B
private abbrev OE := encOption E

set_option maxHeartbeats 1750000

private theorem substitution_size {p : Link} (order : p.2.1 ≤ p.1) (v : Nat) :
    (N (substitution p v).1).length ≤ (N v).length := by
  have le : (substitution p v).1 ≤ v := by
    by_cases h : v = p.1
    · simpa [substitution,h] using order
    · simp [substitution,h]
  simpa only [N,encNat_apply,← Nat.size_eq_bits_len] using Nat.size_le_size le

private theorem renamed_row_size {p : Link} (order : p.2.1 ≤ p.1) (r : Pins) :
    (R (r.map (SignedPropagationSubstitution.rename (substitution p)))).length ≤ (R r).length := by
  apply length_encList_map_le L L
  intro l _
  have sizes := substitution_size order l.1
  simpa only [L,SignedPropagationSubstitution.rename,length_encPair,encBool_apply,
    List.length_singleton] using Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 sizes) 1) 1

private theorem compare_mapped_reports (rs : List Report) {left right : Report → Report}
    (each : ∀ r, (Rep (left r)).length ≤ (Rep (right r)).length) :
    (Reps (rs.map left)).length ≤ (Reps (rs.map right)).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hr := each r
    simp only [Reps,List.map_cons,encList_cons,List.length_append,length_frame] at *
    omega

theorem merge_envelope_size (b : Batch) {p : Link} (order : p.2.1 ≤ p.1) :
    Closure.bits (Closure.storageEnvelope (merge b p)) ≤ Closure.bits (Closure.storageEnvelope b) := by
  have base : (C (merge b p).1).length ≤ (C b.1).length :=
    (length_encList_sublist R List.filter_sublist).trans
      (length_encList_map_le R R (fun r _ => renamed_row_size order r))
  have report (r : Report) :
      (Rep (Closure.envelope (transform b.1 p r))).length ≤ (Rep (Closure.envelope r)).length := by
    let viable := r.2.1.filter (ProjectedPins.viable (restricted b.1 p))
    have ports : (Ns (transform b.1 p r).1).length ≤ (Ns r.1).length :=
      length_encList_map_le N N (fun v _ => substitution_size order v)
    have kept : (P (viable.map (List.map (SignedPropagationSubstitution.rename (substitution p))))).length ≤
        (P r.2.1).length :=
      (length_encList_map_le R R (fun r _ => renamed_row_size order r)).trans
        (length_encList_sublist R List.filter_sublist)
    change (P (transform b.1 p r).2.1).length ≤ (P r.2.1).length at kept
    simp only [Rep,Closure.envelope,length_encPair]
    omega
  have tables : (Reps ((b.2.map (transform b.1 p)).map Closure.envelope)).length ≤
      (Reps (b.2.map Closure.envelope)).length := by
    simpa only [List.map_map,Function.comp_def] using compare_mapped_reports b.2 report
  simp only [Closure.bits,Closure.storageEnvelope,length_encPair] at *
  change (2 * (C (merge b p).1).length + 1 +
    (Reps ((b.2.map (transform b.1 p)).map Closure.envelope)).length ≤
    2 * (C b.1).length + 1 + (Reps (b.2.map Closure.envelope)).length)
  omega

theorem merge_below_envelope (b : Batch) (p : Link) :
    Closure.bits (merge b p) ≤ Closure.bits (Closure.storageEnvelope (merge b p)) := by
  have report (r : Report) :
      (Rep (transform b.1 p r)).length ≤ (Rep (Closure.envelope (transform b.1 p r))).length := by
    have yes : (P (transform b.1 p r).2.2).length ≤ (P (transform b.1 p r).2.1).length :=
      length_encList_sublist R (List.filter_sublist.map
        (List.map (SignedPropagationSubstitution.rename (substitution p))))
    simp only [Rep,Closure.envelope,length_encPair]
    omega
  have tables : (Reps (b.2.map (transform b.1 p))).length ≤
      (Reps ((b.2.map (transform b.1 p)).map Closure.envelope)).length := by
    simpa only [List.map_map,Function.comp_def] using compare_mapped_reports b.2 report
  change (E ((merge b p).1,b.2.map (transform b.1 p))).length ≤
    (E ((merge b p).1,(b.2.map (transform b.1 p)).map Closure.envelope)).length
  simp only [E,length_encPair]
  omega

private theorem next_bounded {limit : Nat} {b a : Batch} (hb : Closure.Bounded limit b)
    (hd : Closure.bits Closure.dead ≤ limit) (h : next b = some a) : Closure.Bounded limit a := by
  by_cases quiet : learn b = []
  · obtain ⟨p,picked,rfl⟩ := Option.map_eq_some_iff.mp ((next_empty quiet).symm.trans h)
    have envelope := (merge_envelope_size b (picked_order picked).le).trans hb.2
    exact ⟨(merge_below_envelope b p).trans envelope,envelope⟩
  have eq := Option.some.inj ((next_compact quiet).symm.trans h)
  exact eq ▸ Closure.compact_bounded hb hd

theorem iteration_bits (b : Batch) (n : Nat) :
    (S (tick^[n] (false,b))).length ≤ 3 + Closure.budget b := by
  have hd : Closure.bits Closure.dead ≤ Closure.budget b := by unfold Closure.budget; omega
  have trace (i : Nat) : Closure.Bounded (Closure.budget b) (tick^[i] (false,b)).2 := by
    induction i with
    | zero =>
      change Closure.Bounded (Closure.budget b) b
      unfold Closure.Bounded Closure.budget
      omega
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      by_cases done : (tick^[i] (false,b)).1 = true
      · simpa [tick,done] using ih
      · cases h : next (tick^[i] (false,b)).2 with
        | none => simpa [tick,done,h] using ih
        | some a => simpa [tick,done,h] using next_bounded ih hd h
  simpa only [S,length_encPair,encBool_apply,List.length_singleton,Closure.bits] using
    Nat.add_le_add_left (trace n).1 3

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem next_poly : ComputableInPolyTime next E OE := by
  have chooseAlias : ComputableInPolyTime (fun b : Batch => (Alias.find b).map (merge b)) E OE := by
    let yes := (optionSome E).comp Alias.merge_poly
    refine (optionElimWithInput (body := fun (b : Batch) p => some (merge b p))
      Alias.find_poly (const none) yes).of_enc_eq ?_
    intro b
    cases Alias.find b <;> rfl
  let b := fst E R
  let pins := snd E R
  let zero := (listIsEmpty' L).comp pins
  let clash := FloodClosure.collision_poly.comp pins
  let forPins := clash.ite (const (encOut := E) ([[]],[])) Consensus.restrict_poly
  let display := (optionSome E).comp forPins
  exact ((zero.ite (chooseAlias.comp b) display).comp ((id' (encIn := E)).prod Consensus.learn_poly)).of_enc_eq
    (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let b := snd B E
  let no := (const (encOut := B) true).prod b
  let yes := (const (encOut := B) false).prod (snd S E)
  have run : ComputableInPolyTime (fun s : State =>
      match next s.2 with | none => (true,s.2) | some a => (false,a)) S S := by
    refine (optionElimWithInput (body := fun (_ : State) a => (false,a))
      (next_poly.comp b) no yes).of_enc_eq ?_
    intro s
    cases h : next s.2 <;> simp [Function.comp_apply,h]
  exact ((fst B E).ite id' run).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close E E := by
  let distinct := (AutarkyProfile.dedup_poly N).comp Closure.names_poly
  let rounds := unary_add' ((length_list N).comp distinct) (const 1)
  let initial := (const (encIn := E) (encOut := B) false).prod (id' (encIn := E))
  let bound := (PolyBounded.const 3).add Closure.budget_poly
  exact (iterate rounds initial tick_poly bound (fun b n _ => iteration_bits b n)).snd'

theorem after_merge_poly (held width : Nat) : ComputableInPolyTime (afterMerge held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((Tables.decide_poly held width).comp close_poly)

theorem with_aliases_poly (held width : Nat) : ComputableInPolyTime (withAliases held width) E O := by
  let work := (after_merge_poly held width).comp Alias.merge_poly
  refine (optionElimWithInput (body := fun (b : Batch) p => afterMerge held width (merge b p))
    Alias.find_poly (const none) work).of_enc_eq ?_
  intro b
  unfold withAliases
  cases Alias.find b <;> rfl

theorem at_closure_poly (held width : Nat) : ComputableInPolyTime (atClosure held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width) (with_aliases_poly held width)

theorem after_poly (held width : Nat) : ComputableInPolyTime (afterFirst held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((at_closure_poly held width).comp Closure.close_poly)

theorem decide_poly (held width : Nat) : ComputableInPolyTime (decide held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((after_poly held width).comp Consensus.compact_poly)

theorem attempt_poly (k cap held width : Nat) : ComputableInPolyTime (attempt k cap held width) M O := by
  refine (optionElimWithInput (body := fun (_ : Mixed) b => decide held width b)
    (Tables.collect_poly k cap) (const none) ((decide_poly held width).comp (snd M E))).of_enc_eq ?_
  intro s
  unfold attempt
  cases collect k cap s <;> rfl

theorem solve_mixed_poly (k cap held width : Nat) : ComputableInPolyTime (solveMixed k cap held width) M O :=
  BinaryTorsoPath.Mixed.orElse_poly (AffineRelativeBasis.solveRank_poly k)
    (attempt_poly k cap held width)

theorem solve_cnf_poly (k cap held width : Nat) : ComputableInPolyTime (solveCNF k cap held width) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) s => solveMixed k cap held width s)
    Affine.compile_poly (const none) ((solve_mixed_poly k cap held width).comp (snd C M))).of_enc_eq ?_
  intro f
  unfold solveCNF
  cases Affine.compile f <;> rfl

theorem from_sat_poly (k phases held width cap oldCap : Nat) :
    ComputableInPolyTime (fromSAT k phases held width cap oldCap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly (Horn.from_sat_poly cap oldCap)
    (solve_cnf_poly k phases held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

