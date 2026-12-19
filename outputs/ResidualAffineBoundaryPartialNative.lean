import ResidualAffineBoundaryPartialSaturation

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair G C
private abbrev Net := Distributed.encNetwork
private abbrev Fs := encList C
private abbrev J := encPair G Net
private abbrev SR := encPair Q V
private abbrev O := encOption G
private abbrev RC := encPair C O
private abbrev Rs := encList RC

private theorem anchored_poly : ComputableInPolyTime (fun x : CNF Nat × List Nat => anchored x.2 x.1)
    (encPair C V) C := by
  let lit (b : Bool) := (id' (encIn := N)).prod (const (encOut := B) b)
  let taut : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) N R :=
    cons' (lit false) (cons' (lit true) (const ([] : Clause Nat)))
  exact listAppend' (fst C V) ((map taut).comp (snd C V))

theorem withFrameNames_poly : ComputableInPolyTime withFrameNames J Net := by
  let p := snd G Net
  let names := AffineRows.labels_poly.comp (fst G Net)
  exact (anchored_poly.comp (p.fst'.prod names)).prod p.snd'

theorem response_poly : ComputableInPolyTime (fun p : Distributed.Network × CNF Nat => response p.1 p.2)
    (encPair Net C) O :=
  summary_poly.comp ((snd Net C).prod Distributed.boundary_poly)

theorem answers_poly : ComputableInPolyTime answers Net Rs := by
  exact mapWithInput (f := fun (p : Distributed.Network) r => (r,response p r)) (snd C Fs)
    ((snd Net C).prod response_poly)

private theorem kept_poly : ComputableInPolyTime kept RC C :=
  (optionIsSome (snd C O)).ite (const ([] : CNF Nat)) (fst C O)

attribute [local irreducible] answers withFrameNames in
theorem collect_poly : ComputableInPolyTime collect J Q := by
  let packed := (id' (encIn := J)).prod (answers_poly.comp withFrameNames_poly)
  let K := encPair J Rs
  let p := fst J Rs
  let r := snd J Rs
  let rep := snd K RC
  let appended := flatMapWithInput (f := fun (_ : Job × List Report) t => t.2.getD []) r
    (optionGetDWithInput rep.snd' (const ([] : Equations)))
  let body := flatMapWithInput (f := fun (_ : Job × List Report) t => kept t) r (kept_poly.comp rep)
  exact ((listAppend' p.fst' appended).prod (listAppend' p.snd'.fst' body)).comp packed

theorem onCut_poly : ComputableInPolyTime (fun q : State × List Nat => onCut q.1 q.2) SR Q := by
  let input := fst Q V
  let components := Automatic.layout_poly.comp (input.snd'.prod (snd Q V))
  exact collect_poly.comp (input.fst'.prod components)

theorem hidden_poly : ComputableInPolyTime hidden Q V := by
  let labels := AffineRows.labels_poly.comp (fst G C)
  let vars := (CNF.computableInPolyTime_distinctVars N).comp ((fst Q N).snd')
  exact filterWithInput (test := fun (q : State) v => !q.2.distinctVars.contains v) labels
    (bool_not.comp (contains vars (snd Q N)))

theorem trim_poly : ComputableInPolyTime trim Q Q := by
  let project := AffineRows.project_poly.comp ((fst G C).prod hidden_poly)
  have top := Envelope.compressFrame_poly.comp project
  exact top.prod (snd G C)

attribute [local irreducible] onCut trim in
theorem trialCut_poly : ComputableInPolyTime trialCut SR (encOption Q) := by
  let stepArg := encPair SR Q
  let new := snd SR Q
  let before := (fst SR Q).fst'.snd'
  let less := unary_lt' ((length_list R).comp new.snd') ((length_list R).comp before)
  let take := (optionSome Q).comp (trim_poly.comp new)
  apply ((less.ite take (const none)).comp ((id' (encIn := SR)).prod onCut_poly)).of_enc_eq
  intro q
  simp only [trialCut,Function.comp_apply,decide_eq_true_eq]

theorem find_poly : ComputableInPolyTime find Q (encOption Q) :=
  findSome_poly (Automatic.candidates_poly.comp (snd G C)) trialCut_poly

theorem step_poly : ComputableInPolyTime step Q Q := optionGetDWithInput find_poly (id' (encIn := Q))

theorem trim_encoded {q : State} {ns : List Nat} (scope : Envelope.Scoped ns q) :
    (G (trim q).1).length ≤ Envelope.boardBudget ns := by
  rw [trim_board_eq]
  exact Envelope.compress_bounded (projected_scoped scope.1 _)

theorem rounds_bounded {q : State} {ns : List Nat} (scope : Envelope.Scoped ns q) (n : Nat) :
    Envelope.Scoped ns (rounds q n) ∧
      (G (rounds q n).1).length ≤ max (G q.1).length (Envelope.boardBudget ns) := by
  induction n with
  | zero => exact ⟨scope,Nat.le_max_left ..⟩
  | succ n ih =>
    rw [show rounds q (n+1) = step (rounds q n) from Function.iterate_succ_apply' step n q]
    refine ⟨step_scoped ih.1,?_⟩
    cases h : find (rounds q n) with
    | none => simpa [step,h] using ih.2
    | some out =>
      obtain ⟨cut,_,same,_⟩ := find_spec h
      simpa only [step,h,Option.getD_some,same] using
        (trim_encoded (onCut_scoped ih.1 cut)).trans (Nat.le_max_right ..)

def budget (f : CNF Nat) : Nat :=
  2 * ((G ([] : Equations)).length + Envelope.boardBudget f.distinctVars) + 1 +
    (C f).length * (2 * (C f).length + 1)

theorem rounds_encoded (f : CNF Nat) (k : Nat) : (Q (rounds ([],f) k)).length ≤ budget f := by
  have initialScope : Envelope.Scoped f.distinctVars ([],f) := Envelope.input_scoped ([],f)
  have bound := (rounds_bounded initialScope k).2
  have affine : (G (rounds ([],f) k).1).length ≤ (G ([] : Equations)).length + Envelope.boardBudget f.distinctVars :=
    bound.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  obtain ⟨bodySubset,bodyLength⟩ := rounds_body ([],f) k
  have body : (C (rounds ([],f) k).2).length ≤ (C f).length * (2 * (C f).length + 1) :=
    (length_encList_le R _ (fun _ mem => length_le_encList_of_mem R (bodySubset mem))).trans
      (Nat.mul_le_mul_right _ (bodyLength.trans (length_le_length_encList R f)))
  change (encPair G C (rounds ([],f) k)).length ≤ _
  rw [length_encPair]
  unfold budget
  omega

private theorem budget_poly : PolyBounded (fun f : CNF Nat => (C f).length) budget := by
  have frame := (envelopeBits_poly.comp (CNF.computableInPolyTime_distinctVars N)).polyBounded
  have cnf : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length * (2 * (C f).length + 1)) := by
    refine PolyBounded.of_polynomiallyBounded (fun f : CNF Nat => (C f).length) (bound := fun n => n * (2*n+1)) ?_
    fun_prop
  exact ((((PolyBounded.const 2).mul (((PolyBounded.const (G ([] : Equations)).length).add frame).add
    (.const (G Envelope.impossible).length))).add (.const 1)).add cnf)

theorem closure_poly : ComputableInPolyTime closure C Q := by
  let initial := (const (encOut := G) ([] : Equations)).prod (id' (encIn := C))
  exact iterate (length_list R) initial step_poly budget_poly (fun f k _ => rounds_encoded f k)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial
