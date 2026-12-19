import ResidualSignedPacketUniformBarrier
import ResidualLinearTwoPinRingLiftQuotient
import ResidualAnchoredExactChainNative

/-! The same obstruction survives the actual two-pin entry and its fresh singleton gate. -/
namespace CanonicalResidual.SignedPacket.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (UniformTernary)
open CanonicalResidual.SemanticSupport
open CanonicalResidual.LinearTwoPinMinimum
open SevenBinary (firstUnit)
open DistinctSupports (support)
open ProjectionWidth.RelativeBorder.ClauseRefutation (UniformInput UniformSAT encUniform uniformSAT_npComplete)

set_option maxHeartbeats 1000000

private theorem uniform_triple_rows {f : CNF Nat} (shape : UniformTernary f) : RingLift.TripleRows f := by
  intro r hr
  obtain ⟨width,names,_⟩ := shape r hr
  exact ⟨width,by rw [support,List.toFinset_card_of_nodup names,List.length_map,width]⟩

private theorem relabel_uniform {f : CNF Nat} (shape : UniformTernary f) {phi : Nat → Nat}
    (injective : ∀ u ∈ f.vars,∀ v ∈ f.vars,phi u = phi v → u = v) :
    UniformTernary ((f.relabel phi).dedup) := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨width,names,b,uniform⟩ := shape q hq
  have live : q.map Prod.fst ⊆ f.vars := by
    intro v seen
    obtain ⟨⟨name,sign⟩,used,rfl⟩ := List.mem_map.mp seen
    exact CNF.mem_vars.mpr ⟨q,hq,sign,used⟩
  refine ⟨by simpa [Clause.relabel] using width,?_,b,?_⟩
  · have mapNames : (q.relabel phi).map Prod.fst = (q.map Prod.fst).map phi := by
      simp [Clause.relabel,List.map_map,Function.comp_def]
    rw [mapNames]
    exact (List.nodup_map_iff_inj_on names).mpr (fun u hu v hv same => injective u (live hu) v (live hv) same)
  · intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact uniform x hx

theorem quotient_of_uniform_lift {f : CNF Nat} (shape : UniformTernary f) :
    UniformTernary (BinaryQuotient.prepare (RingLift.cofactor f)) := by
  have triple := uniform_triple_rows shape
  rw [RingLift.quotient_exact_of_rows triple]
  exact relabel_uniform shape (fun _ hu _ hv => RingLift.class_injective_of_rows triple hu hv)

attribute [local irreducible] RingLift.Singleton.input CNF.restrict in
theorem afterUnit_reads_cofactor (run : CNF Nat → Option Bool) (f : CNF Nat) :
    AnchoredChain.afterUnit run (RingLift.Singleton.input f,RingLift.pins) = run (RingLift.cofactor f) := by
  have first : firstUnit ((RingLift.Singleton.input f).restrictList RingLift.pins) =
      some [(RingLift.Singleton.fresh f,true)] := by
    rw [RingLift.Singleton.restrict_two]
    rfl
  change ((firstUnit ((RingLift.Singleton.input f).restrictList RingLift.pins)).elim none (fun r =>
    run (((RingLift.Singleton.input f).restrictList RingLift.pins).restrictList [r.headD (0,false)]))) = _
  rw [first,Option.elim_some]
  have combined :
      ((RingLift.Singleton.input f).restrictList RingLift.pins).restrictList
        [[(RingLift.Singleton.fresh f,true)].headD (0,false)] =
      (RingLift.Singleton.input f).restrictList (RingLift.Singleton.allPins f) := rfl
  rw [combined,RingLift.Singleton.restrict_all]

theorem uniform_lift_declines {f : CNF Nat} (shape : UniformTernary f) (nonempty : f ≠ []) :
    solvePinned (RingLift.Singleton.input f,RingLift.pins) = none := by
  unfold solvePinned
  rw [afterUnit_reads_cofactor]
  let g := BinaryQuotient.prepare (RingLift.cofactor f)
  have uniform := quotient_of_uniform_lift shape
  have gNonempty : g ≠ [] := by
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have present : r.relabel (RingLift.classRep f) ∈ g := by
      change _ ∈ BinaryQuotient.prepare (RingLift.cofactor f)
      rw [RingLift.quotient_exact_of_rows (uniform_triple_rows shape)]
      exact List.mem_dedup.mpr (List.mem_map_of_mem used)
    intro none
    simp [none] at present
  have setupEq : setup (RingLift.cofactor f) = g := uniform_sweep_fixed uniform
  have stopped : advance g = g := uniform_advance_fixed uniform
  have no : decideNarrow g = none := by
    cases found : decideNarrow g with
    | none => rfl
    | some b =>
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ gNonempty
      have small := decideNarrow_width found r hr
      have wide := (uniform r hr).1
      omega
  rwa [solve,finish,setupEq,Function.iterate_fixed stopped]

abbrev DeclinedPinnedInput :=
  {g : RingLift.Singleton.AnchoredInput // solvePinned (g.val,RingLift.pins) = none}

def encDeclinedPinned : DeclinedPinnedInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans RingLift.Singleton.encInput

def DeclinedPinnedSAT : Set DeclinedPinnedInput := {g | g.val ∈ RingLift.Singleton.PinnedSAT}

private def fallback : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def nonemptySource (f : CNF Nat) : CNF Nat := if f.isEmpty then fallback else f

private theorem nonemptySource_ne_nil (f : CNF Nat) : nonemptySource f ≠ [] := by
  cases f <;> simp [nonemptySource,fallback]

private theorem nonemptySource_uniform {f : CNF Nat} (shape : UniformTernary f) :
    UniformTernary (nonemptySource f) := by
  cases f with
  | nil =>
    intro r used
    have same : r = [(0,true),(1,true),(2,true)] := by simpa [nonemptySource,fallback] using used
    subst r
    refine ⟨rfl,by decide,true,?_⟩
    simp
  | cons r rs => exact shape

private theorem nonemptySource_sat (f : CNF Nat) : (nonemptySource f).Satisfiable ↔ f.Satisfiable := by
  cases f with
  | nil =>
    constructor
    · exact fun _ => ⟨fun _ => true,rfl⟩
    · exact fun _ => ⟨fun _ => true,rfl⟩
  | cons r rs => rfl

private theorem nonemptySource_poly : ComputableInPolyTime nonemptySource encCNF encCNF :=
  (listIsEmpty' BatchBinary.encRow).ite (const fallback) id'

private def toDeclinedPinned (f : UniformInput) : DeclinedPinnedInput :=
  let src := nonemptySource f.val
  let shape := nonemptySource_uniform f.property
  let anchored : RingLift.Singleton.AnchoredInput :=
    ⟨RingLift.Singleton.input src,src,uniform_triple_rows shape,rfl⟩
  ⟨anchored,uniform_lift_declines shape (nonemptySource_ne_nil _)⟩

private theorem forget_declined_poly :
    ComputableInPolyTime (fun g : DeclinedPinnedInput => g.val) encDeclinedPinned RingLift.Singleton.encInput := by
  obtain ⟨_,_,code⟩ := (id' : ComputableInPolyTime id RingLift.Singleton.encInput RingLift.Singleton.encInput).exists_degree
  exact (code.restrict _).computableInPolyTime

theorem declinedPinned_npComplete : NPComplete encDeclinedPinned DeclinedPinnedSAT := by
  have native : ComputableInPolyTime toDeclinedPinned encUniform encDeclinedPinned :=
    (RingLift.Singleton.input_poly.comp (nonemptySource_poly.comp uniform_value_poly)).of_enc_eq (fun _ => rfl)
  have forward : PolyTimeReducible encUniform encDeclinedPinned UniformSAT DeclinedPinnedSAT := by
    refine ⟨toDeclinedPinned,native,?_⟩
    intro f
    exact ((RingLift.Singleton.pinned_iff _).trans (nonemptySource_sat f.val)).symm
  have back : PolyTimeReducible encDeclinedPinned RingLift.Singleton.encInput DeclinedPinnedSAT
      RingLift.Singleton.PinnedSAT := ⟨Subtype.val,forget_declined_poly,fun _ => Iff.rfl⟩
  exact ⟨PolyTimeReducible.mem_NP back RingLift.Singleton.anchored_complete.1,
    uniformSAT_npComplete.2.trans forward⟩

theorem P_eq_NP_of_declined_pinned_solver (ask : DeclinedPinnedInput → Bool)
    (native : ComputableInPolyTime ask encDeclinedPinned encBool)
    (correct : ∀ g, ask g = true ↔ g ∈ DeclinedPinnedSAT)
    {A : Type} (encoding : A ↪ List Bool) : P encoding = NP encoding :=
  declinedPinned_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨ask,native,fun g => (correct g).symm⟩) encoding

end CanonicalResidual.SignedPacket.Closure
