import ResidualWidePairMatchingFrameScan
import ResidualWidePairCapacityBareScan
import ResidualWidePairIndexedClosureNative

/-! Detect the stalling sources before capacity inspection. On a certified
stall, continue at the existing post-singleton solver. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open DistinctSupports
open TwoWideBinaryClosure.Cached (Lit)
open IndexedProbing (report units hasModel tryBatch afterReport later)
open GuardImplicationTable (vertices vertices_mem)

set_option maxHeartbeats 2350000
attribute [local irreducible] ComputableInPolyTime

def sharedNames (r s : Clause Nat) : List Nat :=
  let names := s.map Prod.fst
  ((r.map Prod.fst).filter names.contains).dedup

def rowPairCheck (r s : Clause Nat) : Bool :=
  r == s || (decide ((sharedNames r s).length ≤ 1) || r.all fun l => s.contains l.negate)

def geometryCheck (f : CNF Nat) : Bool :=
  Bare.pureCheck f && f.all fun r => f.all (rowPairCheck r)

private theorem shared_length (r s : Clause Nat) : (sharedNames r s).length = (support r ∩ support s).card := by
  have same : (sharedNames r s).toFinset = support r ∩ support s := by
    ext v
    simp [sharedNames,support]
  rw [← same]
  exact (List.toFinset_card_of_nodup (show (sharedNames r s).Nodup from List.nodup_dedup _)).symm

private theorem same_width_support {f : CNF Nat} (pure : Bare.Pure f) {r : Clause Nat} (hr : r ∈ f) :
    (support r).card = 3 := by
  exact (by
    rw [support,List.toFinset_card_of_nodup (show (r.map Prod.fst).Nodup from pure.separated r hr),
      List.length_map,pure.width r hr])

theorem geometryCheck_exact (f : CNF Nat) : geometryCheck f = true ↔ LinearlyPlaced f := by
  constructor
  · intro hit
    obtain ⟨shape,search⟩ := Bool.and_eq_true_iff.mp hit
    have pure := (Bare.pureCheck_exact f).mp shape
    refine ⟨pure,fun r hr s hs different => ?_⟩
    have fact := List.all_eq_true.mp (List.all_eq_true.mp search r hr) s hs
    rcases Bool.or_eq_true_iff.mp fact with equal | fact
    · exact (different (beq_iff_eq.mp equal)).elim
    · rcases Bool.or_eq_true_iff.mp fact with narrow | opp
      · exact .inl (by rw [← shared_length r s]; exact of_decide_eq_true narrow)
      · have opposite (l : Lit) (used : l ∈ r) : l.negate ∈ s :=
          List.contains_iff_mem.mp (List.all_eq_true.mp opp l used)
        have within : support r ⊆ support s := by
          intro v named
          obtain ⟨l,hl,eq⟩ := support_mem.mp named
          exact support_mem.mpr ⟨l.negate,opposite l hl,eq⟩
        refine .inr ⟨Finset.eq_of_subset_of_card_le within (by
          rw [same_width_support pure hr,same_width_support pure hs]),?_⟩
        exact fun v b used => opposite (v,b) used
  · intro data
    refine Bool.and_eq_true_iff.mpr ⟨(Bare.pureCheck_exact f).mpr data.pure,
      List.all_eq_true.mpr (fun r hr => List.all_eq_true.mpr (fun s hs => ?_))⟩
    by_cases same : r = s
    · simp [rowPairCheck,same]
    · rcases data.overlap r hr s hs same with linear | ⟨_,opp⟩
      · have short : (sharedNames r s).length ≤ 1 := (shared_length r s).symm ▸ linear
        simp [rowPairCheck,short]
      · have flips : r.all (fun l => s.contains l.negate) = true := by
          refine List.all_eq_true.mpr ?_
          rintro ⟨v,b⟩ used
          exact List.contains_iff_mem.mpr (opp v b used)
        exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr flips)))

def stallsAtInput (f : CNF Nat) : Bool :=
  Bare.polarityWedge f && (vertices f).all fun l => cofactorObstruction (f,l.negate)

theorem stallsAtInput_exact {f : CNF Nat} (geometry : LinearlyPlaced f) :
    stallsAtInput f = true ↔ IndexedProbing.Closure.finish f = (true,none,f) := by
  rw [Bare.finish_unchanged_iff_cofactors geometry.pure]
  simp only [stallsAtInput,Bool.and_eq_true,Bare.polarityWedge_exact geometry.pure,
    List.all_eq_true,vertices_mem,cofactorObstruction_exact geometry]
  rfl

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if geometryCheck f && stallsAtInput f then later k cap f else IndexedProbing.Closure.decideCNF k cap f

theorem decideCNF_agrees (k cap : Nat) (f : CNF Nat) :
    decideCNF k cap f = IndexedProbing.Closure.decideCNF k cap f := by
  unfold decideCNF
  split
  · rename_i hit
    obtain ⟨layout,steady⟩ := Bool.and_eq_true_iff.mp hit
    have done := (stallsAtInput_exact ((geometryCheck_exact f).mp layout)).mp steady
    have first := (IndexedProbing.Closure.finish_stalls_iff f).mp done
    obtain ⟨noDirect,silent⟩ := (IndexedProbing.Closure.round_stalls_iff f).mp first
    obtain ⟨noModel,noPins⟩ := (IndexedProbing.Closure.no_singleton_verdict_iff f).mpr silent
    have empty : IndexedProbing.Closure.pins (report f) = [] := List.isEmpty_iff.mp noPins
    have noUnits : IndexedProbing.units (report f) = [] := List.map_eq_nil_iff.mp empty
    simp [IndexedProbing.Closure.decideCNF,done,IndexedProbing.decideCNF,noDirect,
      tryBatch,afterReport,noModel,noUnits]
  · rfl

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev OB := encOption encBool
private abbrev Names := encList encNat
private abbrev Q := encPair R R

private theorem flip_poly : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem sharedNames_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => sharedNames p.1 p.2) Q Names := by
  let names := ComputableInPolyTime.map (fst encNat encBool)
  let p := fst Q encNat
  let x := snd Q encNat
  let common := filterWithInput (test := fun (p : Clause Nat × Clause Nat) v =>
    (p.2.map Prod.fst).contains v) (names.comp (fst R R)) (contains (names.comp p.snd') x)
  exact (AutarkyProfile.dedup_poly encNat).comp common

private theorem rowPairCheck_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => rowPairCheck p.1 p.2) Q encBool := by
  let p := fst Q L
  let l := snd Q L
  have opposite := allWithInput (test := fun (p : Clause Nat × Clause Nat) (l : Lit) => p.2.contains l.negate)
    (fst R R) (contains p.snd' (flip_poly.comp l))
  exact bool_or' (beq (fst R R) (snd R R))
    (bool_or' (unary_le' ((length_list encNat).comp sharedNames_poly) (const 1)) opposite)

theorem geometryCheck_poly : ComputableInPolyTime geometryCheck C encBool := by
  let initial := encPair C R
  let p := fst initial R
  let s := snd initial R
  have each := allWithInput (test := fun (p : CNF Nat × Clause Nat) s => rowPairCheck p.2 s)
    (fst C R) (rowPairCheck_poly.comp (p.snd'.prod s))
  have outer := allWithInput (test := fun (f : CNF Nat) r => f.all (rowPairCheck r)) id' each
  exact bool_and' Bare.pureCheck_poly outer

theorem stallsAtInput_poly : ComputableInPolyTime stallsAtInput C encBool := by
  let key := snd C L
  have test := cofactorObstruction_poly.comp ((fst C L).prod (flip_poly.comp key))
  have scans := allWithInput (test := fun (f : CNF Nat) (l : Lit) => cofactorObstruction (f,l.negate))
    GuardImplicationTable.vertices_poly test
  exact bool_and' Bare.polarityWedge_poly scans

private theorem later_poly (k cap : Nat) : ComputableInPolyTime (later k cap) C OB := by
  let pass := (optionSome encBool).comp (snd C encBool)
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (ConditionalCapacity.Feedback.tryClosed_poly k cap) (ConditionalCapacity.Feedback.older_poly k cap) pass).of_enc_eq ?_
  intro f
  let x := ConditionalCapacity.Feedback.tryClosed k cap f
  let y := ConditionalCapacity.Feedback.older k cap f
  change OB (x.orElse fun _ => y) = OB (x.elim y some)
  cases x <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB :=
  (bool_and' geometryCheck_poly stallsAtInput_poly).ite
    (later_poly k cap) (IndexedProbing.Closure.decideCNF_poly k cap)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

