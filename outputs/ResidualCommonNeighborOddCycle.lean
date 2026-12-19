import ResidualCommonNeighborRotation

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 22500
set_option maxHeartbeats 14000000

abbrev Tag := Nat × Bool

def demand (n : Nat) (t : Tag) : Clause Nat :=
  [(t.1,t.2),((t.1+1)%n,t.2)]

def sourceRow (n : Nat) (t : Tag) : Clause Nat :=
  [(t.1,t.2),((t.1+1)%n,t.2),((t.1+3)%n,t.2)]

theorem sourceRow_mem {n : Nat} {t : Tag} (live : t.1 < n) : sourceRow n t ∈ circulant n := by
  obtain ⟨i,b⟩ := t
  have used : signed b (span n i) ∈ circulant n := by
    cases b with
    | true => simpa [circulant,trim] using (positive_row (pins := []) live)
    | false => exact negative_row live (keeps_iff.mpr (fun _ _ => List.not_mem_nil))
  simpa [sourceRow,signed,span,offsets,Nat.mod_eq_of_lt live] using used

private theorem pair_opposed (a : Nat → Bool) (u v : Nat) :
    (∀ b : Bool,Clause.eval a [(u,b),(v,b)] = true) ↔ a v = !a u := by
  constructor
  · intro both
    have ht := both true
    have hf := both false
    cases x : a u <;> cases y : a v <;> simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]
  · intro opposite b
    cases x : a u <;> cases y : a v <;> cases b <;>
      simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem row_binary_demands {n : Nat} (wide : 14 ≤ n) {t : Tag} (live : t.1 < n)
    (a : Nat → Bool) :
    (binaryRow (scores (circulant n)) (sourceRow n t)).eval a = true ↔ (demand n t).eval a = true := by
  obtain ⟨i,b⟩ := t
  let f := circulant n
  let r := sourceRow n (i,b)
  let j := (i+1)%n
  let k := (i+3)%n
  let x : Literal Nat := (i,b)
  let y : Literal Nat := (j,b)
  let z : Literal Nat := (k,b)
  have hr : r ∈ f := sourceRow_mem live
  have inc (l : Literal Nat) : l ∈ r ↔ l = x ∨ l = y ∨ l = z := by
    simp [r,sourceRow,x,y,z,j,k]
  have four : score f x.1 y.1 = 4 := circular_forward_score wide live (by decide) (by decide)
  have two : score f x.1 z.1 = 2 := circular_forward_score wide live (by decide) (by decide)
  have three : score f y.1 z.1 = 3 := by
    have wrap : (j+2)%n = k := by simp [j,k,Nat.mod_add_mod,Nat.add_assoc]
    have orig : score f j ((j+2)%n) = 3 :=
      circular_forward_score wide (Nat.mod_lt _ (by omega)) (by decide) (by decide)
    change score f j k = 3
    rw [← wrap]
    exact orig
  have different : i ≠ j := by
    change i ≠ (i+1)%n
    by_cases inside : i+1<n
    · rw [Nat.mod_eq_of_lt inside]; omega
    · rw [show i+1=n by omega,Nat.mod_self]; omega
  have pair : (x,y) ∈ candidates r :=
    candidates_iff.mpr ⟨(inc x).mpr (.inl rfl),(inc y).mpr (.inr (.inl rfl)),different⟩
  have maxBound (p : LiteralPair × Nat) (listed : p ∈ scorePairs (scores f) r) : p.2 ≤ 4 := by
    rcases triangle_candidates inc four two three hr listed with ⟨_,eq⟩ | small <;> omega
  have maximum := has_maximal_pair hr pair four maxBound
  have nonempty : (winners (scorePairs (scores f) r)).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    rw [List.isEmpty_iff.mp empty] at maximum
    exact List.not_mem_nil maximum
  have emitted : binaryRow (scores f) r =
      (winners (scorePairs (scores f) r)).map (fun p => pairClause p.1) := by
    have big : ¬ r.length ≤ 2 := by simp [r,sourceRow]
    simp only [binaryRow,ite_eq_right big,nonempty,Bool.false_eq_true,ite_false]
  change (binaryRow (scores f) r).eval a = true ↔ (demand n (i,b)).eval a = true
  rw [emitted,CNF.eval_eq_true_iff]
  constructor
  · intro all
    exact all _ (List.mem_map_of_mem maximum)
  · intro known q listed
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
    have carries := winners_iff.mp hp
    have lower : 4 ≤ p.2 := carries.2 _ (winners_iff.mp maximum).1
    rcases triangle_candidates inc four two three hr carries.1 with ⟨orient,_⟩ | small
    · rcases orient with h | h
      · exact h.symm ▸ known
      · rw [h]
        obtain ⟨l,inPair,hit⟩ := (Clause.eval_eq_true_iff ..).mp known
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,by simpa [pairClause,demand,x,y,j,or_comm] using inPair,hit⟩
    · omega

theorem binary_cycle_eval {n : Nat} (wide : 14 ≤ n) (a : Nat → Bool) :
    (binary (circulant n)).eval a = true ↔
      ∀ i < n,∀ b : Bool,(demand n (i,b)).eval a = true := by
  rw [binary,CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro all i hi b
    exact (row_binary_demands wide hi a).mp (all (sourceRow n (i,b)) (sourceRow_mem hi))
  · intro all r used
    obtain ⟨i,hi,b,rfl⟩ := root_triple used
    exact (row_binary_demands wide hi a).mpr (all i hi b)

theorem odd_cycle_probe_none {n : Nat} (wide : 14 ≤ n) (odd : n%2 = 1) :
    probe (circulant n) = none := by
  apply ite_eq_right
  intro pass
  obtain ⟨a,good⟩ := (CanonicalResidual.PhaseEnvelopes.twoSAT_correct (binary_width _)).mp pass
  have noModel := no_odd_stride_coloring (n := n) (stride := 1) (length := n) (by omega) odd (by simp)
  exact noModel ⟨a,fun i hi => (pair_opposed a i ((i+1)%n)).mp ((binary_cycle_eval wide a).mp good i hi)⟩

private def fromAfter (n cut v : Nat) : Nat := (v+(n-(cut+1)%n))%n

private theorem startAtZero {n cut : Nat} (pos : 0 < n) :
    fromAfter n cut ((cut+1)%n) = 0 := by
  unfold fromAfter
  rw [show (cut+1)%n+(n-(cut+1)%n) = n by have h := Nat.mod_lt (cut+1) pos; omega,Nat.mod_self]

private theorem after_step (n cut v : Nat) :
    fromAfter n cut ((v+1)%n) = (fromAfter n cut v+1)%n := by
  unfold fromAfter
  rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_right_comm]

private theorem terminalAtCut {n cut : Nat} (pos : 0 < n) :
    fromAfter n cut cut = n-1 := by
  have zero := startAtZero (cut := cut) pos
  rw [after_step] at zero
  have width : fromAfter n cut cut < n := Nat.mod_lt _ pos
  by_cases interior : fromAfter n cut cut+1<n
  · rw [Nat.mod_eq_of_lt interior] at zero
    omega
  · omega

private theorem fromAfter_injective {n cut u v : Nat} (hu : u < n) (hv : v < n)
    (eq : fromAfter n cut u = fromAfter n cut v) : u = v := by
  have same : u+(n-(cut+1)%n) ≡ v+(n-(cut+1)%n) [MOD n] := eq
  have cancel := Nat.ModEq.add_right_cancel' _ same
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using cancel

theorem odd_cycle_omit_one {n : Nat} (pos : 0 < n) (odd : n%2 = 1)
    (cut : Tag) (inside : cut.1 < n) :
    ∃ a : Nat → Bool, ∀ t : Tag, t.1 < n → t ≠ cut → (demand n t).eval a = true := by
  let a (v : Nat) := if fromAfter n cut.1 v%2 = 0 then !cut.2 else cut.2
  refine ⟨a,?_⟩
  intro t live apart
  obtain ⟨v,b⟩ := t
  by_cases eq : v = cut.1
  · subst v
    have tone : b ≠ cut.2 := fun same => apart (Prod.ext rfl same)
    have sign : b = !cut.2 := by
      cases x : cut.2 <;> cases b <;> simp_all
    have parity : (n-1)%2 = 0 := by omega
    have bit : a cut.1 = b := by
      simp [a,terminalAtCut pos,parity,sign]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨_,List.mem_cons_self,bit⟩
  · have dist : fromAfter n cut.1 v < n := Nat.mod_lt _ pos
    have nextSmall : fromAfter n cut.1 v+1 < n := by
      by_contra notSmall
      have finish : fromAfter n cut.1 v = n-1 := by omega
      exact eq (fromAfter_injective live inside (finish.trans (terminalAtCut pos).symm))
    have next : fromAfter n cut.1 ((v+1)%n) = fromAfter n cut.1 v+1 := by
      rw [after_step,Nat.mod_eq_of_lt nextSmall]
    have parity : (fromAfter n cut.1 v+1)%2 = 0 ↔ fromAfter n cut.1 v%2 ≠ 0 := by omega
    have opp : a ((v+1)%n) = !a v := by
      by_cases yes : fromAfter n cut.1 v%2 = 0 <;> simp [a,next,parity,yes]
    exact (pair_opposed a v ((v+1)%n)).mpr opp b

theorem proper_demand_subset_sat {n : Nat} (pos : 0 < n) (odd : n%2 = 1)
    {ts : List Tag} (live : ∀ t ∈ ts,t.1 < n) (cut : Tag) (inside : cut.1 < n) (absent : cut ∉ ts) :
    CNF.Satisfiable (ts.map (demand n)) := by
  obtain ⟨a,pass⟩ := odd_cycle_omit_one pos odd cut inside
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨t,listed,rfl⟩ := List.mem_map.mp hr
  exact pass t (live t listed) (fun eq => absent (eq ▸ listed))

#print axioms row_binary_demands
#print axioms binary_cycle_eval
#print axioms odd_cycle_probe_none
#print axioms odd_cycle_omit_one
#print axioms proper_demand_subset_sat

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
