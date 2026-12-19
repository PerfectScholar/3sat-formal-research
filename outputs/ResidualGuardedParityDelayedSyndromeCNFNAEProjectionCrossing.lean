import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPairRun

/-! A cut can distinguish exponentially many suffix acceptance predicates. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

def crossedFactor {n : Nat} (i : Fin n) : PairFactor :=
  [(0,1),(2*i.val+2,2*i.val+3)]

def crossedPrefix (n : Nat) : List Nat :=
  (List.range n).map fun i => 2*i+2

abbrev crossedCut (n : Nat) : Finset Nat := finish ∅ (crossedPrefix n)

theorem crossedPrefix_nodup (n : Nat) : (crossedPrefix n).Nodup := by
  exact List.Nodup.map (fun _ _ eq => by omega) List.nodup_range

private theorem mem_crossedCut {n v : Nat} :
    v ∈ crossedCut n ↔ ∃ i < n, 2*i+2 = v := by
  simp [mem_finish,crossedPrefix]

private theorem left_mem {n : Nat} (i : Fin n) : 2*i.val+2 ∈ crossedCut n :=
  mem_crossedCut.mpr ⟨i.val,i.isLt,rfl⟩

private theorem right_off {n : Nat} (i : Fin n) : 2*i.val+3 ∉ crossedCut n := by
  intro on
  obtain ⟨j,_,same⟩ := mem_crossedCut.mp on
  omega

private theorem zero_off (n : Nat) : 0 ∉ crossedCut n := by
  intro on
  obtain ⟨j,_,same⟩ := mem_crossedCut.mp on
  omega

private theorem one_off (n : Nat) : 1 ∉ crossedCut n := by
  intro on
  obtain ⟨j,_,same⟩ := mem_crossedCut.mp on
  omega

def crossedBefore {n : Nat} (bits : Fin n → Bool) : Assignment :=
  fun v => if h : v/2-1 < n then bits ⟨v/2-1,h⟩ else false

def crossedProbe {n : Nat} (i : Fin n) : Assignment :=
  fun v => decide (v ≠ 2*i.val+3)

private theorem crossedBefore_read {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    crossedBefore bits (2*i.val+2) = bits i := by
  simp [crossedBefore,i.isLt]

theorem crossed_historyOK {n : Nat} (a : Assignment) :
    HistoryOK (crossedCut n) (@crossedFactor n) a := by
  intro i
  rw [show donePairs (crossedCut n) (crossedFactor i) = [] by
    simp [crossedFactor,donePairs,completePair,zero_off,right_off]]
  rfl

theorem crossed_probe_exact {n : Nat} (bits : Fin n → Bool) (probe : Fin n) :
    NetworkAccepts (@crossedFactor n) (stitch (crossedCut n) (crossedBefore bits) (crossedProbe probe)) ↔
      bits probe = true := by
  let a := stitch (crossedCut n) (crossedBefore bits) (crossedProbe probe)
  have low : a 0 = true := by simp [a,stitch,zero_off,crossedProbe]
  have high : a 1 = true := by simp [a,stitch,one_off,crossedProbe]
  have first (i : Fin n) : a (2*i.val+2) = bits i := by
    simp [a,stitch,left_mem,crossedBefore_read]
  have second (i : Fin n) : a (2*i.val+3) = decide (i ≠ probe) := by
    have same : 2*i.val+3 ≠ 2*probe.val+3 ↔ i ≠ probe := by
      constructor
      · exact fun apart equal => apart (congrArg (fun j : Fin n => 2*j.val+3) equal)
      · exact fun apart equal => apart (Fin.ext (by omega))
    simp [a,stitch,right_off,crossedProbe,same]
  have perFactor (i : Fin n) : factorAccepts (crossedFactor i) a = true ↔
      bits i = true ∨ i ≠ probe := by
    unfold crossedFactor factorAccepts
    simp only [List.map_cons,List.map_nil,readScope,low,high,first,second]
    by_cases same : i = probe <;> cases bits i <;> simp [hasConflict,demands,same]
  constructor
  · intro all
    exact ((perFactor probe).mp (all probe)).resolve_right (fun apart => apart rfl)
  · intro selected i
    apply (perFactor i).mpr
    by_cases same : i = probe
    · exact .inl (same.symm ▸ selected)
    · exact .inr same

theorem crossed_suffix_injective (n : Nat) :
    Function.Injective (fun bits : Fin n → Bool => fun z : Assignment =>
      NetworkAccepts (@crossedFactor n) (stitch (crossedCut n) (crossedBefore bits) z)) := by
  intro left right same
  funext i
  apply Bool.eq_iff_iff.mpr
  exact (crossed_probe_exact left i).symm.trans
    ((congrFun same (crossedProbe i)).to_iff.trans (crossed_probe_exact right i))

theorem crossed_summary_lower {n : Nat} {State : Type} [Fintype State] (summarize : (Fin n → Bool) → State)
    (preserves : ∀ left right, summarize left = summarize right → ∀ z : Assignment,
      NetworkAccepts (@crossedFactor n) (stitch (crossedCut n) (crossedBefore left) z) ↔
      NetworkAccepts (@crossedFactor n) (stitch (crossedCut n) (crossedBefore right) z)) :
    2^n ≤ Fintype.card State := by
  have injective : Function.Injective summarize := by
    intro left right same
    apply crossed_suffix_injective n
    funext z
    exact propext (preserves left right same z)
  simpa using Fintype.card_le_of_injective summarize injective

theorem crossed_table_lower {n : Nat} (indices : List (Fin n)) (all : ∀ i, i ∈ indices)
    (names : List Nat) (cover : CoversNames names (@crossedFactor n)) :
    2^n ≤ (runTable (pairMachine indices all names (@crossedFactor n) cover) ∅
      [cutState ∅ (@crossedFactor n) (fun _ => false)] (crossedPrefix n)).length := by
  classical
  let machine := pairMachine indices all names (@crossedFactor n) cover
  let seed := [cutState ∅ (@crossedFactor n) (fun _ => false)]
  let table := runTable machine ∅ seed (crossedPrefix n)
  have exactRun := runTable_exact (pairMachine_correct indices all names (@crossedFactor n) cover)
    (pairSeed_exact indices all names (@crossedFactor n) cover) (crossedPrefix_nodup n)
    (fun _ _ h => by simp at h)
  let state (bits : Fin n → Bool) := cutState (crossedCut n) (@crossedFactor n) (crossedBefore bits)
  have kept (bits : Fin n → Bool) : state bits ∈ table :=
    (exactRun _).mpr ⟨crossedBefore bits,crossed_historyOK _,rfl⟩
  let enter (bits : Fin n → Bool) : ↥table.toFinset :=
    ⟨state bits,List.mem_toFinset.mpr (kept bits)⟩
  have distinct : Function.Injective enter := by
    intro left right equal
    apply crossed_suffix_injective n
    funext z
    exact propext (cutState_same_extensions (crossed_historyOK _) (crossed_historyOK _)
      (congrArg Subtype.val equal) z)
  have lower := Nat.card_le_card_of_injective enter distinct
  have unique : table.Nodup :=
    runTable_nodup machine ∅ seed (crossedPrefix n)
      (List.nodup_cons.mpr ⟨fun used => List.not_mem_nil used,List.nodup_nil⟩)
  change 2^n ≤ table.length
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,List.toFinset_card_of_nodup unique] using lower

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.crossed_table_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.crossed_summary_lower
