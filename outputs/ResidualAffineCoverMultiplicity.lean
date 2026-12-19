import ResidualAffineCoverLeafSolve

/-! Two moments of the number of affine denials that cover each assignment. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverMultiplicity

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped Classical
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials SAT support)
open AffineClauseVolume (Bits Covered extend worlds mem_worlds nonempty_worlds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open DenialRank (covered_append read_world)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

def tails (ds : List α) : List (α × List α) :=
  ds.zipIdx.map fun (d,i) => (d,ds.drop (i+1))

def pairs (ds : List α) : List (α × α) :=
  (tails ds).flatMap fun (d,rest) => rest.map (d,·)

@[simp] theorem pairs_cons (d : α) (ds : List α) :
    pairs (d::ds) = ds.map (d,·) ++ pairs ds := by
  have step : tails (d::ds) = (d,ds)::tails ds := by
    simp only [tails,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,
      List.drop_succ_cons,List.drop_zero]
    rfl
  simp [pairs,step]

private theorem pair_members {ps : List α} {de : α × α} (h : de ∈ pairs ps) :
    de.1 ∈ ps ∧ de.2 ∈ ps := by
  induction ps with
  | nil => contradiction
  | cons d ds ih =>
    rw [pairs_cons,List.mem_append] at h
    rcases h with first | rest
    · obtain ⟨e,used,rfl⟩ := List.mem_map.mp first
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ used⟩
    · exact ⟨List.mem_cons_of_mem _ (ih rest).1,List.mem_cons_of_mem _ (ih rest).2⟩

def tally (test : α → Bool) (ds : List α) : Nat :=
  (ds.map fun d => if test d then 1 else 0).sum

theorem tally_le (test : α → Bool) (ds : List α) : tally test ds ≤ ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases b : test d <;> simp [tally,b] at * <;> omega

theorem tally_zero (test : α → Bool) (ds : List α) :
    tally test ds = 0 ↔ ∀ d ∈ ds,test d = false := by
  induction ds with
  | nil => simp [tally]
  | cons d ds ih =>
    cases b : test d with
    | false => simpa [tally,b] using ih
    | true => simp [tally,b]

theorem tally_pair_square (test : α → Bool) (ds : List α) :
    2 * tally (fun p => test p.1 && test p.2) (pairs ds) + tally test ds = (tally test ds)^2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases b : test d
    · simp only [pairs_cons,tally,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        b,Bool.false_and,Bool.false_eq_true,ite_false,List.sum_map_zero,zero_add,List.map_cons,List.sum_cons] at *
      exact ih
    · simp only [pairs_cons,tally,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        b,Bool.true_and,ite_true,List.map_cons,List.sum_cons] at *
      nlinarith

private theorem sum_list_comm (ws : Finset β) (ds : List α) (f : α → β → Nat) :
    (∑ a ∈ ws,(ds.map fun d => f d a).sum) = (ds.map fun d => ∑ a ∈ ws,f d a).sum := by
  induction ds with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem one_sum {s : Finset Nat} {F D : Equations} :
    (∑ a ∈ worlds s F, (if D.Holds (extend s a) then 1 else 0 : Nat)) =
      (worlds s (D ++ F)).card := by
  classical
  have identify : (worlds s F).filter (fun a => D.Holds (extend s a)) = worlds s (D ++ F) := by
    ext a
    simp only [Finset.mem_filter,mem_worlds,holds_append,and_comm]
  rw [← identify,Finset.card_filter]

def precision (q : Query) : Nat := 2 * q.2.flatten.length

def single (q : Query) : Nat :=
  (q.2.map fun d => SmallCoverage.mass (precision q) (q.1,d)).sum

def double (q : Query) : Nat :=
  ((pairs q.2).map fun (d,e) => SmallCoverage.mass (precision q) (q.1,d ++ e)).sum

def scale (q : Query) : Nat := 2^(precision q)

private theorem scope (q : Query) :
    Covered (support q) q.1 ∧ ∀ d ∈ q.2,Covered (support q) d := by
  constructor
  · intro e he v hv
    simpa [support] using (XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ he,hv⟩ :
      v ∈ XORSAT.labels (q.2.flatten ++ q.1))
  · intro d hd e he v hv
    have joint := List.mem_append_left q.1 (List.mem_flatten.mpr ⟨d,hd,he⟩)
    simpa [support] using (XORSAT.mem_labels.mpr ⟨e,joint,hv⟩ :
      v ∈ XORSAT.labels (q.2.flatten ++ q.1))

private theorem length_le_flatten {ds : Denials} {d : Equations} (h : d ∈ ds) :
    d.length ≤ ds.flatten.length := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · simp
    · exact (ih rest).trans (by simp only [List.flatten_cons,List.length_append]; omega)

noncomputable def hits (a : Nat → Bool) (ds : Denials) : Nat := by
  classical exact tally (fun d => decide (d.Holds a)) ds

private noncomputable def hitsPair (a : Nat → Bool) (ds : Denials) : Nat := by
  classical exact tally (fun p : Equations × Equations => decide ((p.1 ++ p.2).Holds a)) (pairs ds)

theorem hits_zero (a : Nat → Bool) (ds : Denials) : hits a ds = 0 ↔ ∀ d ∈ ds, ¬ d.Holds a := by
  classical simp [hits,tally_zero]

private theorem hits_sq (a : Nat → Bool) (ds : Denials) :
    2 * hitsPair a ds + hits a ds = (hits a ds)^2 := by
  classical
  have test (p : Equations × Equations) :
      decide ((p.1 ++ p.2).Holds a) = (decide (p.1.Holds a) && decide (p.2.Holds a)) := by
    simp [holds_append]
  simpa only [hitsPair,hits,test] using tally_pair_square (fun d : Equations => decide (d.Holds a)) ds

theorem single_exact (q : Query) :
    single q * (worlds (support q) q.1).card =
      scale q * ∑ a ∈ worlds (support q) q.1,hits (extend (support q) a) q.2 := by
  classical
  unfold single scale
  simp only [hits,tally,decide_eq_true_eq]
  rw [sum_list_comm,← List.sum_map_mul_right,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro d hd
  rw [one_sum]
  have fits := length_le_flatten hd
  exact SmallCoverage.mass_exact (scope q).1 ((scope q).2 d hd) (by unfold precision; omega)

private theorem double_exact (q : Query) :
    double q * (worlds (support q) q.1).card =
      scale q * ∑ a ∈ worlds (support q) q.1,hitsPair (extend (support q) a) q.2 := by
  classical
  unfold double scale
  simp only [hitsPair,tally,decide_eq_true_eq]
  rw [sum_list_comm,← List.sum_map_mul_right,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro de used
  rw [one_sum]
  obtain ⟨hd,he⟩ := pair_members used
  have fd := length_le_flatten hd
  have fe := length_le_flatten he
  exact SmallCoverage.mass_exact (scope q).1 (covered_append ((scope q).2 _ hd) ((scope q).2 _ he))
    (by simp only [List.length_append,precision]; omega)

private theorem top_moment (m x : Nat) (pos : 1 ≤ x) (bound : x ≤ m) :
    x^2 + m ≤ (m+1) * x := by
  nlinarith [Nat.mul_le_mul_left (x-1) bound, Nat.sub_add_cancel pos]

private theorem bottom_moment (k x : Nat) :
    (2*k+1)*x ≤ x^2+k*(k+1) := by
  by_cases h : (x : Int) ≤ k
  · have p := mul_nonneg (sub_nonneg.mpr h) (show (0 : Int) ≤ k+1-x by omega)
    exact_mod_cast (show (2*(k : Int)+1)*x ≤ (x : Int)^2+k*(k+1) by nlinarith)
  · have a : (0 : Int) ≤ x-k := by omega
    have b : (0 : Int) ≤ x-k-1 := by omega
    have p := mul_nonneg a b
    exact_mod_cast (show (2*(k : Int)+1)*x ≤ (x : Int)^2+k*(k+1) by nlinarith)

private theorem pull_moments (q : Query) :
    ((∑ a ∈ worlds (support q) q.1,(hits (extend (support q) a) q.2)^2) * scale q) =
      (2 * double q + single q) * (worlds (support q) q.1).card := by
  classical
  simp only [← hits_sq,Finset.sum_add_distrib,← Finset.mul_sum,Nat.add_mul,Nat.mul_assoc]
  rw [mul_comm (∑ a ∈ worlds (support q) q.1,hitsPair (extend (support q) a) q.2),
    mul_comm (∑ a ∈ worlds (support q) q.1,hits (extend (support q) a) q.2),
    ← double_exact,← single_exact]

theorem top_cert (q : Query) (live : XORSAT.Satisfiable q.1)
    (strict : q.2.length * single q < 2 * double q + q.2.length * scale q) : SAT q := by
  classical
  by_contra absent
  let ws := worlds (support q) q.1
  let H := fun a => hits (extend (support q) a) q.2
  let m := q.2.length
  have positive : 0 < ws.card := Finset.card_pos.mpr ((nonempty_worlds (scope q).1).mpr live)
  have bound (a : Bits (support q)) (ha : a ∈ ws) : H a ^ 2 + m ≤ (m+1)*H a := by
    apply top_moment
    · by_contra! no
      exact absent ⟨_,mem_worlds.mp ha,(hits_zero ..).mp (show hits (extend (support q) a) q.2 = 0 from by change H a = 0; omega)⟩
    · exact tally_le _ _
  have whole := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum] at whole
  have measured := Nat.mul_le_mul_right (scale q) whole
  rw [Nat.add_mul] at measured
  have fst := single_exact q
  have sq := pull_moments q
  change single q * ws.card = scale q * (∑ a ∈ ws,H a) at fst
  change (∑ a ∈ ws,(H a)^2) * scale q = (2 * double q + single q) * ws.card at sq
  have lift : (2*double q + single q + m*scale q)*ws.card ≤ ((m+1)*single q)*ws.card := by
    calc
      _ = (∑ a ∈ ws,H a ^ 2)*scale q + ws.card*(m*scale q) := by rw [sq]; ring
      _ ≤ ((m+1)*(∑ a ∈ ws,H a))*scale q := by simpa only [Nat.mul_assoc] using measured
      _ = _ := by rw [Nat.mul_assoc,mul_comm (∑ a ∈ ws,H a),← fst,← Nat.mul_assoc]
  have down := Nat.le_of_mul_le_mul_right lift positive
  have reverse : 2*double q + m*scale q ≤ m*single q := by
    rw [Nat.add_mul,Nat.one_mul] at down
    omega
  exact (Nat.not_lt_of_ge reverse) strict

theorem bottom_cert (q : Query) {k : Nat} (pos : 0 < k)
    (equal : 2 * double q + k*(k+1)*scale q = 2*k*single q) : ¬ SAT q := by
  classical
  let ws := worlds (support q) q.1
  let H := fun a => hits (extend (support q) a) q.2
  let K := k*(k+1)
  rintro ⟨a,base,avoid⟩
  let bits : Bits (support q) := fun i => a i
  have on : bits ∈ ws := (read_world (scope q).1 a).mpr base
  have zero : H bits = 0 :=
    (hits_zero ..).mpr fun d hd h => avoid d hd ((read_world ((scope q).2 d hd) a).mp (mem_worlds.mpr h))
  have witness : (2*k+1)*H bits < H bits ^ 2 + K := by
    simp only [zero,Nat.mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,K]
    positivity
  have gap := Finset.sum_lt_sum (fun p _ => bottom_moment k (H p)) ⟨bits,on,witness⟩
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum] at gap
  have measured := Nat.mul_lt_mul_of_pos_right gap (show 0 < scale q by unfold scale; positivity)
  have fst := single_exact q
  have sq := pull_moments q
  change single q * ws.card = scale q * (∑ a ∈ ws,H a) at fst
  change (∑ p ∈ ws,H p ^ 2)*scale q = (2*double q+single q)*ws.card at sq
  have left : ((2*k+1)*(∑ p ∈ ws,H p))*scale q = ((2*k+1)*single q)*ws.card := by
    rw [Nat.mul_assoc,mul_comm (∑ p ∈ ws,H p),← fst,← Nat.mul_assoc]
  have right : ((∑ p ∈ ws,H p^2)+ws.card*K)*scale q =
      (2*double q+single q+K*scale q)*ws.card := by
    rw [Nat.add_mul,sq]
    ring
  rw [left,right] at measured
  have folded : (2*k+1)*single q = 2*double q+single q+K*scale q := by
    rw [Nat.add_mul,Nat.one_mul]
    change 2*k*single q+single q = 2*double q+single q+k*(k+1)*scale q
    omega
  rw [folded] at measured
  exact (Nat.lt_irrefl _) measured

def judge (p : Nat × (Nat × (Nat × Nat))) : Option Bool :=
  let m := p.1
  let unit := p.2.1
  let a := p.2.2.1
  let b := p.2.2.2
  let k := a / unit
  if m*a < 2*b + m*unit then some true
  else if 0 < k && 2*b + k*(k+1)*unit == 2*k*a then some false
  else none

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if q.2.isEmpty then some true else judge (q.2.length,scale q,single q,double q)
  else some false

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ SAT q := by
  unfold run at hit
  split at hit
  · rename_i live
    have sat := (XORSAT.solve_eq_true_iff _).mp live
    split at hit
    · rename_i empty
      cases b
      · contradiction
      · exact iff_of_true rfl (by
          obtain ⟨a,ha⟩ := sat
          exact ⟨a,ha,by simp [List.isEmpty_iff.mp empty]⟩)
    · unfold judge at hit
      dsimp only at hit
      split at hit
      · rename_i strict
        obtain rfl := (Option.some.inj hit).symm
        exact iff_of_true rfl (top_cert q sat strict)
      · split at hit
        · rename_i cert
          obtain rfl := (Option.some.inj hit).symm
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
          exact iff_of_false Bool.false_ne_true (bottom_cert q cert.1 cert.2)
        · contradiction
  · rename_i dead
    obtain rfl := (Option.some.inj hit).symm
    exact iff_of_false Bool.false_ne_true fun ⟨a,ha,_⟩ => dead ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)

#print axioms pairs_cons
#print axioms tally_le
#print axioms tally_zero
#print axioms tally_pair_square
#print axioms hits_zero
#print axioms single_exact
#print axioms top_cert
#print axioms bottom_cert
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineCoverMultiplicity
