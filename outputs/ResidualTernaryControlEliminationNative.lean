import ResidualTernaryControlElimination
import ResidualGuardSupportFoldingNative

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
abbrev encBlock := encPair F F
abbrev encBank := encList encBlock
abbrev encState := encPair F encBank

theorem summary_poly : ComputableInPolyTime (fun p : CNF Nat × Block => summary p.1 p.2)
    (encPair F encBlock) (encOption F) := by
  let f := fst F encBlock
  let b := snd F encBlock
  have build := cons' (listAppend' f b.fst') (cons' (listAppend' f b.snd') (const ([] : List (CNF Nat))))
  exact JointPhaseHull.checked_poly.comp build

theorem pick_poly : ComputableInPolyTime pick encState (encOption encBlock) := by
  have test : ComputableInPolyTime (fun p : State × Block => (summary p.1.1 p.2).isSome)
      (encPair encState encBlock) encBool :=
    optionIsSome (summary_poly.comp ((fst encState encBlock).fst'.prod (snd encState encBlock)))
  exact findWithInput (test := fun (s : State) (b : Block) => (summary s.1 b).isSome) (snd F encBank) test

private theorem discard_poly : ComputableInPolyTime (fun p : (State × Block) × CNF Nat => discard p.1.1 p.1.2 p.2)
    (encPair (encPair encState encBlock) F) encState := by
  let p := encPair encState encBlock
  let q := encPair p F
  let outer := fst q encBlock
  let row := snd q encBlock
  let blocks := (fst p F).fst'.snd'
  let retained := filterWithInput (test := fun (p : (State × Block) × CNF Nat) b => b != p.1.2)
    blocks (bne row outer.fst'.snd')
  exact (snd p F).prod retained

theorem applyBlock_poly : ComputableInPolyTime (fun p : State × Block => applyBlock p.1 p.2)
    (encPair encState encBlock) encState :=
  optionElimWithInput (body := fun (p : State × Block) f => discard p.1 p.2 f)
    (summary_poly.comp ((fst encState encBlock).fst'.prod (snd encState encBlock)))
    (fst encState encBlock) discard_poly

theorem step_poly : ComputableInPolyTime step encState encState :=
  optionElimWithInput (body := applyBlock) pick_poly id' applyBlock_poly

private theorem bank_labels_bits (bs : List Block) :
    (bs.flatMap blockLabels).length ≤ (encBank bs).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have left : b.1.flatten.length ≤ (F b.1).length := by
      simpa [List.length_flatten] using GuardSupport.Folding.slots_le_bytes b.1
    have right : b.2.flatten.length ≤ (F b.2).length := by
      simpa [List.length_flatten] using GuardSupport.Folding.slots_le_bytes b.2
    simp only [List.flatMap_cons,List.length_append,blockLabels,encBank,encList_cons,length_frame,
      length_encPair]
    change b.1.flatten.length + b.2.flatten.length + (bs.flatMap blockLabels).length ≤
      2*(2*(F b.1).length+1+(F b.2).length)+1+(encBank bs).length
    omega

private theorem labels_bits (s : State) : (labels s).length ≤ (encState s).length := by
  have first : s.1.flatten.length ≤ (F s.1).length := by
    simpa [List.length_flatten] using GuardSupport.Folding.slots_le_bytes s.1
  have last := bank_labels_bits s.2
  simp only [labels,List.length_append,encState,length_encPair]
  omega

private theorem literal_bits {s : State} {l : Literal Nat} (used : l ∈ labels s) :
    (L l).length ≤ (encState s).length := by
  have frame (f : CNF Nat) (hl : l ∈ f.flatten) : (L l).length ≤ (F f).length := by
    obtain ⟨r,hr,seen⟩ := List.mem_flatten.mp hl
    exact (length_le_encList_of_mem L seen).trans (length_le_encList_of_mem C hr)
  rcases List.mem_append.mp used with base | bank
  · exact (frame s.1 base).trans (length_le_encPair_left F encBank s)
  · obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp bank
    have bits : (L l).length ≤ (encBlock b).length := by
      rcases List.mem_append.mp h with left | right
      · exact (frame b.1 left).trans (length_le_encPair_left F F b)
      · exact (frame b.2 right).trans (length_le_encPair_right F F b)
    exact bits.trans ((length_le_encList_of_mem encBlock hb).trans (length_le_encPair_right F encBank s))

private theorem bank_sublist_bits {a b : List Block} (h : a.Sublist b) :
    (encBank a).length ≤ (encBank b).length := by
  induction h with
  | slnil => exact le_rfl
  | cons x h ih =>
    simp only [encBank] at ih
    simp only [encBank,encList_cons,List.length_append,length_frame]
    omega
  | cons_cons x h ih =>
    simp only [encBank] at ih
    simp only [encBank,encList_cons,List.length_append,length_frame]
    omega

private def storage (n : Nat) : Nat := 2*((n+(1+n+n^2))*(8*n+5)) + 1 + n

private theorem storage_poly : PolyBounded (fun s : State => (encState s).length)
    (fun s => storage (encState s).length) := by
  let n : PolyBounded (fun s : State => (encState s).length) (fun s => (encState s).length) := .self
  let rows := n.add (((PolyBounded.const 1).add n).add (n.mul n))
  let width := ((PolyBounded.const 8).mul n).add (.const 5)
  simpa only [storage,pow_two] using (((PolyBounded.const 2).mul (rows.mul width)).add (.const 1)).add n

set_option maxHeartbeats 1100000 in
theorem reach_storage {s t : State} (h : Reach s t) : (encState t).length ≤ storage (encState s).length := by
  let n := (encState s).length
  obtain ⟨alphabet,count,wide⟩ := reach_shape h
  have oldCount : s.1.length ≤ n :=
    (length_le_length_encList C s.1).trans (length_le_encPair_left F encBank s)
  have maxRows := count.trans (Nat.add_le_add oldCount
    (Nat.add_le_add (Nat.add_le_add_left (labels_bits s) 1) (Nat.pow_le_pow_left (labels_bits s) 2)))
  have row (r : Clause Nat) (hr : r ∈ t.1) : (C r).length ≤ 4*n+2 := by
    rcases wide r hr with old | short
    · have bits : (C r).length ≤ n := (length_le_encList_of_mem C old).trans (length_le_encPair_left F encBank s)
      exact bits.trans (by omega)
    · have names (l) (hl : l ∈ r) : (L l).length ≤ n :=
        literal_bits (alphabet (List.mem_append_left _ (List.mem_flatten.mpr ⟨r,hr,hl⟩)))
      have bits : (C r).length ≤ 2*(2*n+1) :=
        (length_encList_le L r names).trans (Nat.mul_le_mul_right (2*n+1) short)
      exact bits.trans (by omega)
  have raw := length_encList_le C t.1 row
  rw [show 2*(4*n+2)+1 = 8*n+5 by omega] at raw
  have frame := raw.trans (Nat.mul_le_mul_right (8*n+5) maxRows)
  have rest := (bank_sublist_bits (reach_sublist h)).trans (length_le_encPair_right F encBank s)
  change (encState t).length ≤ storage n
  rw [encState,length_encPair,storage]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 frame) 1) rest

theorem close_poly : ComputableInPolyTime close encState encState :=
  iterate ((length_list encBlock).comp (snd F encBank)) id' step_poly storage_poly
    (fun s n _ => reach_storage (rounds_reach s n))

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
