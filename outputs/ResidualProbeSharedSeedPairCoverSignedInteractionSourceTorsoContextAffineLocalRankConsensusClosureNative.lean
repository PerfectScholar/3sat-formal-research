import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusClosure
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder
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
private abbrev O := encOption B

set_option maxHeartbeats 1600000

def envelope (r : Report) : Report := (r.1,r.2.1,r.2.1)

def storageEnvelope (b : Batch) : Batch := (b.1,b.2.map envelope)

def bits (b : Batch) : Nat := (E b).length

def dead : Batch := ([[]],[])

private theorem trim_phases_size (f : CNF Nat) (fixed : List Nat) (r : Report) :
    (P (trimmed f fixed r).2.1).length ≤ (P r.2.1).length := by
  let alive := r.2.1.filter (ProjectedPins.viable f)
  have keepSize : (P (alive.map (keep fixed))).length ≤ (P alive).length :=
    length_encList_map_le _ _ (fun _ _ => length_encList_sublist L List.filter_sublist)
  exact keepSize.trans (length_encList_sublist R List.filter_sublist)

private theorem trim_envelope_size (f : CNF Nat) (fixed : List Nat) (r : Report) :
    (Rep (envelope (trimmed f fixed r))).length ≤ (Rep (envelope r)).length := by
  have namesSize : (Ns (trimmed f fixed r).1).length ≤ (Ns r.1).length :=
    length_encList_sublist N List.filter_sublist
  have phasesSize := trim_phases_size f fixed r
  simp only [Rep,envelope,length_encPair]
  omega

private theorem trimmed_below_envelope (f : CNF Nat) (fixed : List Nat) (r : Report) :
    (Rep (trimmed f fixed r)).length ≤ (Rep (envelope (trimmed f fixed r))).length := by
  have yes : (P (trimmed f fixed r).2.2).length ≤ (P (trimmed f fixed r).2.1).length :=
    length_encList_sublist R (List.filter_sublist.map (keep fixed))
  simp only [Rep,envelope,length_encPair]
  omega

private theorem restrict_envelope_size (batch : Batch) (pins : Pins) :
    bits (storageEnvelope (restrict batch pins)) ≤ bits (storageEnvelope batch) := by
  have base (f : CNF Nat) (ps : Pins) : (C (f.restrictList ps)).length ≤ (C f).length := by
    induction ps generalizing f with
    | nil => exact le_rfl
    | cons l ls ih => exact (ih _).trans (ForcedBatch.restrict_one_bits f l)
  have rows (rs : List Report) (ctx : CNF Nat) (fixed : List Nat) :
      (Reps ((rs.map (trimmed ctx fixed)).map envelope)).length ≤ (Reps (rs.map envelope)).length := by
    induction rs with
    | nil => exact le_rfl
    | cons r rs ih =>
      have hr := trim_envelope_size ctx fixed r
      simp only [List.map_cons,Reps,encList_cons,List.length_append,length_frame] at *
      omega
  have ext := base batch.1 pins
  have reports := rows batch.2 (condition batch.1 pins) (pins.map Prod.fst)
  simp only [bits,storageEnvelope,restrict,E,length_encPair]
  omega

private theorem restrict_below_envelope (batch : Batch) (pins : Pins) :
    bits (restrict batch pins) ≤ bits (storageEnvelope (restrict batch pins)) := by
  have rows (rs : List Report) (ctx : CNF Nat) (fixed : List Nat) :
      (Reps (rs.map (trimmed ctx fixed))).length ≤ (Reps ((rs.map (trimmed ctx fixed)).map envelope)).length := by
    induction rs with
    | nil => exact le_rfl
    | cons r rs ih =>
      have hr := trimmed_below_envelope ctx fixed r
      simp only [List.map_cons,Reps,encList_cons,List.length_append,length_frame] at *
      omega
  have reports := rows batch.2 (condition batch.1 pins) (pins.map Prod.fst)
  simp only [bits,storageEnvelope,restrict,E,length_encPair]
  omega

def budget (b : Batch) : Nat := bits b + bits (storageEnvelope b) + bits dead

def Bounded (limit : Nat) (b : Batch) : Prop :=
  bits b ≤ limit ∧ bits (storageEnvelope b) ≤ limit

theorem compact_bounded {limit : Nat} {b : Batch} (hb : Bounded limit b)
    (hd : bits dead ≤ limit) : Bounded limit (compact b) := by
  by_cases bad : FloodClosure.collision (learn b) = true
  · have eq : compact b = dead := by simp [compact,bad,dead]
    rw [eq]
    exact ⟨hd,hd⟩
  by_cases empty : (learn b).isEmpty = true
  · simpa [compact,bad,empty] using hb
  · have eq : compact b = restrict b (learn b) := by simp [compact,bad,empty]
    rw [eq]
    have bound := (restrict_envelope_size b (learn b)).trans hb.2
    exact ⟨(restrict_below_envelope b (learn b)).trans bound,bound⟩

theorem iteration_bits (batch : Batch) (n : Nat) :
    (S (tick^[n] (false,batch))).length ≤ 3 + budget batch := by
  have hd : bits dead ≤ budget batch := by unfold budget; omega
  have trace (i : Nat) : Bounded (budget batch) (tick^[i] (false,batch)).2 := by
    induction i with
    | zero =>
      change Bounded (budget batch) batch
      unfold Bounded budget
      omega
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      by_cases done : (tick^[i] (false,batch)).1 = true
      · simpa [tick,done] using ih
      · simpa [tick,done] using compact_bounded ih hd
  have payload := (trace n).1
  simpa only [S,length_encPair,encBool_apply,List.length_singleton,bits] using Nat.add_le_add_left payload 3

theorem budget_poly : PolyBounded (fun b => (E b).length) budget := by
  let data := snd Ns (encPair P P)
  have report : ComputableInPolyTime envelope Rep Rep :=
    (fst Ns (encPair P P)).prod (data.fst'.prod data.fst')
  have shape : ComputableInPolyTime storageEnvelope E E :=
    (fst C Reps).prod ((map report).comp (snd C Reps))
  exact (PolyBounded.self.add shape.polyBounded_length).add (.const (bits dead))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem names_poly : ComputableInPolyTime names E Ns := by
  have base : ComputableInPolyTime (fun p : Batch => p.1.flatten.map Prod.fst) E Ns :=
    (map (fst N B)).comp ((flatten L).comp (fst C Reps))
  have ports : ComputableInPolyTime (fun p : Batch => p.2.flatMap Prod.fst) E Ns :=
    (flatten N).comp ((map (fst Ns (encPair P P))).comp (snd C Reps))
  exact (listAppend' base ports).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let input := snd B E
  have next : ComputableInPolyTime (fun s : State => compact s.2) S E :=
    Consensus.compact_poly.comp input
  let prior := (fst S E).snd'
  let reduced := snd S E
  have changed : ComputableInPolyTime (fun p : State × Batch => (p.2 == p.1.2,p.2))
      (encPair S E) S := (reduced.beq prior).prod reduced
  have work : ComputableInPolyTime (fun s : State => (compact s.2 == s.2,compact s.2)) S S :=
    changed.comp (id'.prod next)
  exact ((fst B E).ite id' work).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close E E := by
  let count := unary_add' ((length_list N).comp names_poly) (const 1)
  let start := (const (encIn := E) (encOut := B) false).prod (id' (encIn := E))
  let bound := (PolyBounded.const 3).add budget_poly
  exact (iterate count start tick_poly bound (fun b n _ => iteration_bits b n)).snd'

theorem after_poly (held width : Nat) : ComputableInPolyTime (afterFirst held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((Tables.decide_poly held width).comp close_poly)

theorem decide_poly (held width : Nat) : ComputableInPolyTime (decide held width) E O :=
  BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((after_poly held width).comp Consensus.compact_poly)

theorem attempt_poly (k cap held width : Nat) : ComputableInPolyTime (attempt k cap held width) M O := by
  refine (optionElimWithInput (body := fun (_ : Mixed) batch => decide held width batch)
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

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Closure

