import ResidualAlternatingCycleParity

namespace CanonicalResidual.AlternatingCycleParity

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance (Assignment Equations Edge Edges endpoints)
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram

set_option maxRecDepth 8800
set_option maxHeartbeats 2600000

def consecutive (s : Nat) : Nat → Edges
  | 0 => []
  | n+1 => (s,s+1) :: consecutive (s+2) n

def matching (n : Nat) (branch : Bool) : Edges :=
  if branch then match n with
    | 0 => []
    | k+1 => consecutive 2 k ++ [(1,2*(k+1))]
  else consecutive 1 n

def guardEq (guard : Bool) (e : Edge) : CNF Nat :=
  [[(0,guard),(e.1,false),(e.2,true)],[(0,guard),(e.2,false),(e.1,true)]]

def source (n : Nat) : CNF Nat :=
  (matching n false).flatMap (guardEq true) ++ (matching n true).flatMap (guardEq false)

def input (n : Nat) : Query := ([],source n)

def ringEquation (n : Nat) : AffineEquation Nat := ⟨List.range' 1 (2*n),false⟩

theorem consecutive_names (n start : Nat) :
    endpoints (consecutive start n) = List.range' start (2*n) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    change start :: (start+1) :: endpoints (consecutive (start+2) n) =
      List.range' start (2*n+2)
    rw [ih,List.range'_succ,List.range'_succ]

private theorem endpoint_append (left right : Edges) :
    endpoints (left ++ right) = endpoints left ++ endpoints right := by simp [endpoints]

theorem matching_names (n : Nat) (phase : Bool) :
    (endpoints (matching n phase)).Perm (List.range' 1 (2*n)) := by
  cases phase
  · exact List.Perm.of_eq (consecutive_names n 1)
  · cases n with
    | zero => exact .nil
    | succ n =>
      change (endpoints (consecutive 2 n ++ [(1,2*(n+1))])).Perm (List.range' 1 (2*(n+1)))
      rw [endpoint_append,consecutive_names]
      change (List.range' 2 (2*n) ++ [1,2*(n+1)]).Perm (List.range' 1 (2*(n+1)))
      refine List.perm_middle.trans (List.Perm.of_eq ?_)
      have names : List.range' 1 (2*n+2) = 1 :: (List.range' 2 (2*n) ++ [2*n+2]) := by
        rw [List.range'_succ,List.range'_1_concat]
        simp [Nat.add_comm]
      rw [show 2*(n+1) = 2*n+2 by omega,names]

private theorem consecutive_length (n s : Nat) : (consecutive s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [consecutive,ih]

private theorem matching_length (n : Nat) (phase : Bool) : (matching n phase).length = n := by
  cases phase
  · exact consecutive_length n 1
  · cases n <;> simp [matching,consecutive_length]

theorem source_length (n : Nat) : (source n).length = 4*n := by
  have count (es : Edges) (p : Bool) : (es.flatMap (guardEq p)).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [guardEq,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
      omega
  rw [source,List.length_append,count,count,matching_length,matching_length]
  omega

theorem terms_of_edge {n : Nat} {phase : Bool} {e : Edge} (used : e ∈ matching n phase) :
    (1 ≤ e.1 ∧ e.1 < 1+2*n) ∧ (1 ≤ e.2 ∧ e.2 < 1+2*n) := by
  have onOne : e.1 ∈ endpoints (matching n phase) :=
    List.mem_flatMap.mpr ⟨e,used,by simp⟩
  have onTwo : e.2 ∈ endpoints (matching n phase) :=
    List.mem_flatMap.mpr ⟨e,used,by simp⟩
  exact ⟨List.mem_range'_1.mp ((matching_names n phase).mem_iff.mp onOne),
    List.mem_range'_1.mp ((matching_names n phase).mem_iff.mp onTwo)⟩

private theorem adjacent_mem_consecutive {n s j : Nat} (h : j < n) :
    (s+2*j,s+2*j+1) ∈ consecutive s n := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact List.mem_cons.mpr (.inl rfl)
    | succ j =>
      have next := ih (s := s+2) (j := j) (by omega)
      apply List.mem_cons.mpr
      exact .inr (by simpa only [show s + 2 * (j + 1) = s+2+2*j by omega] using next)

theorem adjacent_on_ring {n i : Nat} (lo : 1 ≤ i) (hi : i+1 < 1+2*n) :
    ∃ phase : Bool,(i,i+1) ∈ matching n phase := by
  by_cases odd : i % 2 = 1
  · refine ⟨false,?_⟩
    have eq : 1+2*((i-1)/2) = i := by omega
    rw [← eq]
    exact adjacent_mem_consecutive (by omega)
  · have even : i % 2 = 0 := by omega
    have positive : 0 < n := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    refine ⟨true, List.mem_append_left _ ?_⟩
    have eq : 2+2*((i-2)/2) = i := by omega
    rw [← eq]
    exact adjacent_mem_consecutive (by omega)

theorem guardEq_exact (a : Assignment) (b : Bool) (e : Edge) :
    (guardEq b e).eval a = true ↔ a 0 = b ∨ a e.1 = a e.2 := by
  cases h : a 0 <;> cases b <;> cases hu : a e.1 <;> cases hv : a e.2 <;>
    simp [guardEq,CNF.eval_cons,Clause.eval_cons,Literal.eval,h,hu,hv]

theorem source_exact (n : Nat) (a : Assignment) :
    (source n).eval a = true ↔ ∀ e ∈ matching n (a 0),a e.1 = a e.2 := by
  rw [CNF.eval_eq_true_iff]
  cases pin : a 0 <;> constructor
  · intro model e he
    have one : (guardEq true e).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      model r (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hr⟩))
    exact ((guardEq_exact ..).mp one).resolve_left (by simp [pin])
  · intro model r hr
    rcases List.mem_append.mp hr with left | right
    · obtain ⟨e,he,used⟩ := List.mem_flatMap.mp left
      exact (CNF.eval_eq_true_iff ..).mp ((guardEq_exact ..).mpr (.inr (model e he))) r used
    · obtain ⟨e,_,used⟩ := List.mem_flatMap.mp right
      exact (CNF.eval_eq_true_iff ..).mp ((guardEq_exact ..).mpr (.inl pin)) r used
  · intro model e he
    have one : (guardEq false e).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      model r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hr⟩))
    exact ((guardEq_exact ..).mp one).resolve_left (by simp [pin])
  · intro model r hr
    rcases List.mem_append.mp hr with left | right
    · obtain ⟨e,_,used⟩ := List.mem_flatMap.mp left
      exact (CNF.eval_eq_true_iff ..).mp ((guardEq_exact ..).mpr (.inl pin)) r used
    · obtain ⟨e,he,used⟩ := List.mem_flatMap.mp right
      exact (CNF.eval_eq_true_iff ..).mp ((guardEq_exact ..).mpr (.inr (model e he))) r used

private theorem disjoint_edges {es : Edges}
    (nodup : (endpoints es).Nodup) {e d : Edge} (he : e ∈ es) (hd : d ∈ es) (diff : e ≠ d) :
    ∀ x ∈ [e.1,e.2],∀ y ∈ [d.1,d.2], x ≠ y := by
  have separate := (List.pairwise_flatMap.mp nodup).2
  clear nodup
  induction es with
  | nil => simp at he
  | cons head tail ih =>
    obtain ⟨front,later⟩ := List.pairwise_cons.mp separate
    rcases List.mem_cons.mp he with rfl | someE <;> rcases List.mem_cons.mp hd with rfl | someD
    · exact (diff rfl).elim
    · exact front d someD
    · exact fun x hx y hy => (front e someE y hy x hx).symm
    · exact ih someE someD later

private theorem edge_flip_constant {n : Nat} {b : Bool} {p : Edge} (used : p ∈ matching n b) :
    ∀ e ∈ matching n b,edgeBit p.1 p.2 e.1 = edgeBit p.1 p.2 e.2 := by
  intro e he
  by_cases same : e = p
  · subst e
    simp [edgeBit]
  · have nodup := (matching_names n b).nodup_iff.mpr List.nodup_range'
    have split := disjoint_edges nodup he used same
    have a := split e.1 (by simp) p.1 (by simp)
    have b := split e.1 (by simp) p.2 (by simp)
    have c := split e.2 (by simp) p.1 (by simp)
    have d := split e.2 (by simp) p.2 (by simp)
    rw [edgeBit,edgeBit,beq_false_of_ne a,beq_false_of_ne b,beq_false_of_ne c,beq_false_of_ne d]

private theorem zero_on_ring {n : Nat} {a : Assignment}
    (off : ∀ i,1 ≤ i → i < 1+2*n → a i = false) : (source n).eval a = true := by
  apply (source_exact ..).mpr
  intro e used
  obtain ⟨left,right⟩ := terms_of_edge used
  rw [off _ left.1 left.2,off _ right.1 right.2]

theorem even_entails_every_source_equation {n : Nat} {B : Equations}
    (sound : ∀ a : Assignment,(source n).eval a = true → B.Holds a)
    {a : Assignment} (even : intervalParity 1 (2*n) a = false) : B.Holds a := by
  have zeroGood : B.Holds zero := sound _ (zero_on_ring (fun _ _ _ => rfl))
  apply generated_by_adjacent zeroGood (2*n) 1 a ?_ ?_ even
  · apply sound
    apply zero_on_ring
    intro i low high
    exact ite_eq_left ⟨low,high⟩
  · intro i lo hi
    obtain ⟨p,edge⟩ := adjacent_on_ring lo hi
    have left := (terms_of_edge edge).1.1
    have right := (terms_of_edge edge).2.1
    let phase (v : Nat) : Bool := if v = 0 then p else edgeBit i (i+1) v
    have atGuard : phase 0 = p := by simp [phase]
    have active : (source n).eval phase = true := by
      apply (source_exact ..).mpr
      rw [atGuard]
      intro e used
      obtain ⟨l,r⟩ := terms_of_edge used
      have ended (t : Nat) (h : 1 ≤ t) : phase t = edgeBit i (i+1) t := by
        simp [phase,show t ≠ 0 by omega]
      rw [ended _ l.1,ended _ r.1]
      exact edge_flip_constant edge e used
    let onlyGuard (v : Nat) : Bool := if v = 0 then p else false
    have guardGood : (source n).eval onlyGuard = true := by
      apply zero_on_ring
      intro v low _
      simp [onlyGuard,show v ≠ 0 by omega]
    have both := Support.twist_holds (sound phase active) (sound onlyGuard guardGood) zeroGood
    have same : Support.twist phase onlyGuard zero = edgeBit i (i+1) := by
      funext v
      by_cases isGuard : v = 0
      · subst v
        have ine : 0 ≠ i := by omega
        cases p <;> simp [Support.twist,phase,onlyGuard,edgeBit,ine,Bool.add_eq_xor]
      · cases h : edgeBit i (i+1) v <;> simp [Support.twist,phase,onlyGuard,isGuard,h,Bool.add_eq_xor]
    exact same ▸ both

private theorem zero_from_edges {es : Edges} {a : Assignment}
    (equal : ∀ e ∈ es,a e.1 = a e.2) : ((endpoints es).map a).sum = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have tail := ih (fun z hz => equal z (List.mem_cons_of_mem _ hz))
    have front := equal e List.mem_cons_self
    change a e.1 + (a e.2 + ((endpoints es).map a).sum) = false
    rw [tail,front]
    cases a e.2 <;> simp [Bool.add_eq_xor]

theorem even_when_phase_equal {n : Nat} {b : Bool} {a : Assignment}
    (equal : ∀ e ∈ matching n b,a e.1 = a e.2) : intervalParity 1 (2*n) a = false := by
  rw [intervalParity,← ((matching_names n b).map a).sum_eq]
  exact zero_from_edges equal

theorem source_entails_even {n : Nat} {a : Assignment} (model : (source n).eval a = true) :
    intervalParity 1 (2*n) a = false :=
  even_when_phase_equal ((source_exact n a).mp model)

end CanonicalResidual.AlternatingCycleParity
