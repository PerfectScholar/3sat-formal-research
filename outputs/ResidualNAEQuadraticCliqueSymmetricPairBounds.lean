import ResidualNAEQuadraticCliqueSymmetricPairModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open DensePairs.SoftLock.PairBand (endpoints)

def magnitude (x : Int) : Int := x.natAbs

def debits (es : List Coupling) (ps : List Key) : List (Key × Int) :=
  (pairs ps).flatMap (fun pq => [(pq.1,magnitude (bias es pq.1 pq.2)),
    (pq.2,magnitude (bias es pq.1 pq.2))])

def degree (ts : List (Key × Int)) (p : Key) : Int :=
  (ts.map (fun t => if t.1 == p then t.2 else 0)).sum

def loadCheck (es : List Coupling) (ps : List Key) : Bool :=
  let ts := debits es ps
  ps.all (fun p => decide (degree ts p ≤ -2*lock es p))

private theorem dominance (w x y : Int) :
    -(magnitude w*x^2 + magnitude w*y^2) ≤ 2*w*x*y := by
  unfold magnitude
  by_cases pos : 0 ≤ w
  · rw [Int.natAbs_of_nonneg pos]
    nlinarith only [mul_nonneg pos (sq_nonneg (x+y))]
  · have neg : w ≤ 0 := by omega
    rw [Int.ofNat_natAbs_of_nonpos neg]
    nlinarith only [mul_nonneg (neg_nonneg.mpr neg) (sq_nonneg (x-y))]

private theorem sum_mono_map (xs : List α) (f g : α → Int) (low : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.map_cons,List.sum_cons] using
      add_le_add (low p List.mem_cons_self) (ih (fun q h => low q (List.mem_cons_of_mem p h)))

private theorem one_debit {ps : List Key} (nd : ps.Nodup) (z : Key → Int) {p : Key}
    (seen : p ∈ ps) (c : Int) :
    (ps.map (fun q => (if p == q then c else 0)*z q)).sum = c*z p := by
  induction ps with
  | nil => simp at seen
  | cons q qs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp seen with head | old
    · subst q
      have zeros : qs.map (fun b => (if p == b then c else 0)*z b) =
          qs.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro v hv
        have diff : p ≠ v := by
          intro eq
          subst v
          exact fresh hv
        simp [diff]
      rw [List.map_cons,List.sum_cons,zeros]
      simp
    · have diff : p ≠ q := by
        intro eq
        subst q
        exact fresh old
      simpa [diff] using ih tail old

private theorem debit_sum {ps : List Key} (nd : ps.Nodup) (z : Key → Int)
    (ts : List (Key × Int)) (seen : ∀ t ∈ ts, t.1 ∈ ps) :
    (ts.map (fun t => t.2*z t.1)).sum = (ps.map (fun p => degree ts p * z p)).sum := by
  induction ts with
  | nil => simp [degree]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun u h => seen u (List.mem_cons_of_mem t h))]
    have rewrite : (ps.map (fun p => degree (t :: ts) p * z p)) =
        ps.map (fun p => (if t.1 == p then t.2 else 0)*z p + degree ts p*z p) := by
      apply List.map_congr_left
      intro p _
      change ((if t.1 == p then t.2 else 0) + degree ts p) * z p = _
      rw [add_mul]
    rw [rewrite,List.sum_map_add,one_debit nd z (seen t List.mem_cons_self)]

private theorem sum_neg (xs : List α) (f : α → Int) :
    (xs.map (fun x => -(f x))).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]

theorem defect_nonneg (es : List Coupling) {ps : List Key} (nd : (endpoints ps).Nodup)
    (a : Nat → Bool) (loads : loadCheck es ps = true) : 0 ≤ defectEnergy es ps a := by
  let ts := debits es ps
  let z := fun p => (difference a p)^2
  have seen (t : Key × Int) (h : t ∈ ts) : t.1 ∈ ps := by
    obtain ⟨pq,use,one⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp one with equal | last
    · subst t
      exact (pair_members use).1
    · have equal : t = (pq.2,magnitude (bias es pq.1 pq.2)) := by simpa using last
      subst t
      exact (pair_members use).2
  have cross : (ts.map (fun t => -(t.2*z t.1))).sum ≤
      ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2)).sum := by
    unfold ts debits
    rw [Recover.Articulation.sum_flat]
    apply sum_mono_map
    intro pq _
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← neg_add] using
      dominance (bias es pq.1 pq.2) (difference a pq.1) (difference a pq.2)
  have negative : (ts.map (fun t => -(t.2*z t.1))).sum = -(ts.map (fun t => t.2*z t.1)).sum :=
    sum_neg ts _
  have local_nonneg : 0 ≤ (ps.map (fun p => (-2*lock es p)*z p - degree ts p*z p)).sum := by
    have low : (ps.map (fun _ => (0 : Int))).sum ≤
        (ps.map (fun p => (-2*lock es p)*z p - degree ts p*z p)).sum := by
      apply sum_mono_map
      intro p hp
      have le : degree ts p ≤ -2*lock es p :=
        of_decide_eq_true (List.all_eq_true.mp loads p hp)
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr le) (sq_nonneg _)
    simpa using low
  have balance : (ps.map (fun p => (-2*lock es p)*z p - degree ts p*z p)).sum =
      (ps.map (fun p => (-2*lock es p)*z p)).sum - (ps.map (fun p => degree ts p*z p)).sum := by
    simp only [sub_eq_add_neg,List.sum_map_add,sum_neg]
  rw [negative,debit_sum (roster_nodup nd) z ts seen] at cross
  rw [balance] at local_nonneg
  unfold defectEnergy
  change 0 ≤ (ps.map (fun p => (-2*lock es p)*z p)).sum + _
  linarith only [cross,local_nonneg]

#print axioms defect_nonneg

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
