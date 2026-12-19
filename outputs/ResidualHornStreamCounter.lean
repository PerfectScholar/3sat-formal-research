import ResidualHornStream

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream.Counter

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private theorem counterLength {α : Type} (encA : α ↪ List Bool) (a : α) {i j : Nat}
    (le : i ≤ j) (old new : Bool) :
    (encPair (encPair encA encNat) encBool ((a,i),old)).length ≤
      (encPair (encPair encA encNat) encBool ((a,j),new)).length := by
  have h := length_encNat_mono le
  simp only [length_encPair,encBool_apply,List.length_singleton]
  omega

/-- Charge the counter length and polynomial work for each round, while
keeping only the original input, counter, and one accumulated decision bit. -/
theorem search_inO {α : Type} [Inhabited α] {encA : α ↪ List Bool} {count : α → Nat}
    {test : α × Nat → Bool} (countPoly : ComputableInPolyTime count encA encNat)
    (testPoly : ComputableInPolyTime test (encPair encA encNat) encBool) :
    ∃ d, ComputableInO (search count test) encA encBool
      (fun a => (count a+1)*((encA a).length+1)^d)
      (fun a => ((encA a).length+1)^d) := by
  let S := encPair (encPair encA encNat) encBool
  let P (a : α) := (encA a).length+1
  let B (a : α) := (S ((a,count a),false)).length
  let L (a : α) := (encNat (count a)).length
  have start : ComputableInPolyTime (initial (α := α)) encA S :=
    ((id' (encIn := encA)).prod (const (encOut := encNat) 0)).prod (const (encOut := encBool) false)
  have round : ComputableInPolyTime (step test) S S := by
    let data := fst (encPair encA encNat) encBool
    let flag := snd (encPair encA encNat) encBool
    let next := data.fst'.prod (binary_add' data.snd' (const 1))
    exact next.prod (bool_or' flag (testPoly.comp data))
  obtain ⟨dn,en,hn⟩ := countPoly.exists_degree
  obtain ⟨di,ei,hi⟩ := start.exists_degree
  obtain ⟨ds,es,hs⟩ := round.exists_degree
  have reached (a : α) (k : Nat) (hk : k ≤ count a) :
      (S ((step test)^[k] (initial a))).length ≤ B a := by
    rw [iterate_eq]
    exact counterLength encA a hk _ _
  have roundBound (a : α) (k : Nat) (hk : k ≤ count a) :
      ((S ((step test)^[k] (initial a))).length+1)^ds ≤ (B a+1)^ds :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (reached a k hk) 1) ds
  have it := ComputableInO.iterate hn.inO hi.inO hs.inO roundBound roundBound reached
  have done := ((ComputableInO.snd (encPair encA encNat) encBool).comp_linear it)
  have lengthL : PolyBounded (fun a => (encA a).length) L := countPoly.polyBounded_length
  have highState : ComputableInPolyTime (fun a => ((a,count a),false)) encA S :=
    ((id' (encIn := encA)).prod countPoly).prod (const (encOut := encBool) false)
  have lengthB : PolyBounded (fun a => (encA a).length) B := highState.polyBounded_length
  let H (a : α) := P a ^ dn + P a ^ di + (B a+1)^ds + B a + (L a+1)^2 + L a
  have lengthP : PolyBounded (fun a => (encA a).length) P := PolyBounded.self.add (.const 1)
  have lengthH : PolyBounded (fun a => (encA a).length) H :=
    (((((lengthP.pow dn).add (lengthP.pow di)).add ((lengthB.add (.const 1)).pow ds)).add
      lengthB).add ((lengthL.add (.const 1)).pow 2)).add lengthL
  obtain ⟨c,d,overhead⟩ := lengthH.exists_le
  refine ⟨d, (done.mono (c+1) (fun a => ?_) (fun a => ?_)).of_enc_eq (fun a => rfl)⟩
  · change P a ^ dn + P a ^ di + (count a+1)*((B a+1)^ds+B a+(L a+1)^2) ≤
      (c+1)*((count a+1)*P a ^ d+1)
    calc
      _ ≤ (count a+1) * H a := by
        have expand := Nat.le_mul_of_pos_left (P a ^ dn + P a ^ di) (Nat.succ_pos (count a))
        have sum := Nat.add_le_add_right expand ((count a+1)*((B a+1)^ds+B a+(L a+1)^2))
        rw [← Nat.mul_add] at sum
        exact sum.trans (Nat.mul_le_mul_left _ (by dsimp [H]; omega))
      _ ≤ (count a+1) * (c * P a ^ d) := Nat.mul_le_mul_left _ (overhead a)
      _ ≤ _ := by
        rw [Nat.mul_left_comm (count a+1)]
        exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · change P a ^ dn + P a ^ di + (B a+1)^ds + B a + L a ≤ (c+1)*(P a ^ d+1)
    exact (show _ ≤ H a from by dsimp [H]; omega).trans
      ((overhead a).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream.Counter
