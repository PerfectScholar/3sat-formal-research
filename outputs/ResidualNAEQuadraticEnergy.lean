import ResidualNAEQuadraticStar

namespace CanonicalResidual.NAE.QuadraticStar

open Cslib.Logic.PL
open scoped BigOperators

abbrev flipLiteral := CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.flip

set_option maxHeartbeats 1100000

abbrev Key := Nat × Nat
abbrev Occurrence := Key × Bool
abbrev Coupling := Key × Int
abbrev Energy := Int × List Coupling

def edge (u v : Nat) : Key := if u ≤ v then (u,v) else (v,u)

def pair (l r : Literal Nat) : Occurrence := (edge l.1 r.1,l.2 == r.2)

def rowPairs : Clause Nat → List Occurrence
  | [l,r,s] => [pair l r,pair l s,pair r s]
  | _ => []

def occurrences (f : CNF Nat) : List Occurrence := f.flatMap rowPairs

def count (terms : List Occurrence) (k : Key) (sign : Bool) : Nat :=
  (terms.filter fun e => e.1 == k && e.2 == sign).length

def weight (terms : List Occurrence) (k : Key) : Int := (count terms k true : Int) - count terms k false

def coalesce (terms : List Occurrence) : List Coupling :=
  let keys := (terms.map Prod.fst).eraseDups
  (keys.map (fun k => (k,weight terms k))).filter (fun e => e.2 != 0)

def product (a : Nat → Bool) (k : Key) : ℚ := spin (a k.1) * spin (a k.2)

def occurrenceCost (a : Nat → Bool) (t : Occurrence) : ℚ := spin t.2 * product a t.1

def couplingCost (a : Nat → Bool) (e : Coupling) : ℚ := (e.2 : ℚ) * product a e.1

def energyCost (a : Nat → Bool) (es : List Coupling) : ℚ := (es.map (couplingCost a)).sum

private theorem list_sum_keys (ks : List Key) (nodup : ks.Nodup) (f : Key → ℚ) :
    (ks.map f).sum = ∑ k ∈ ks.toFinset, f k := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using absent),ih rest]

private theorem weight_cons (t : Occurrence) (ts : List Occurrence) (k : Key) :
    ((weight (t::ts) k : Int) : ℚ) =
      (if k = t.1 then spin t.2 else 0) + (weight ts k : ℚ) := by
  obtain ⟨t,b⟩ := t
  by_cases eq : k = t
  · subst k
    cases b <;> simp [weight,count,spin,Int.cast_sub] <;> ring
  · have back : t ≠ k := Ne.symm eq
    simp [weight,count,eq,back]

private theorem group_over (a : Nat → Bool) (keys : Finset Key) (ts : List Occurrence)
    (covers : ∀ t ∈ ts, t.1 ∈ keys) :
    (∑ k ∈ keys, (weight ts k : ℚ) * product a k) = (ts.map (occurrenceCost a)).sum := by
  induction ts with
  | nil => simp [weight,count]
  | cons t ts ih =>
    simp only [weight_cons,add_mul,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih (fun r hr => covers r (List.mem_cons_of_mem _ hr))]
    congr 1
    rw [Finset.sum_eq_single t.1]
    · simp [occurrenceCost]
    · intro k _ ne
      simp [ne]
    · intro no
      exact (no (covers t List.mem_cons_self)).elim

private theorem keep_nonzero (a : Nat → Bool) (es : List Coupling) :
    energyCost a (es.filter fun e => e.2 != 0) = energyCost a es := by
  induction es with
  | nil => simp [energyCost]
  | cons e es ih =>
    by_cases h : e.2 = 0 <;> simp [energyCost,couplingCost,h,energyCost] at ih ⊢ <;> simp [ih]

theorem coalesce_exact (a : Nat → Bool) (ts : List Occurrence) :
    energyCost a (coalesce ts) = (ts.map (occurrenceCost a)).sum := by
  rw [coalesce,keep_nonzero]
  let ks := (ts.map Prod.fst).eraseDups
  simp only [energyCost,List.map_map]
  change (List.map (fun k => (weight ts k : ℚ) * product a k) ks).sum = _
  rw [list_sum_keys ks (List.nodup_eraseDups ..)]
  apply group_over
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem ht))

private theorem product_edge (a : Nat → Bool) (u v : Nat) :
    product a (edge u v) = spin (a u) * spin (a v) := by
  by_cases h : u ≤ v <;> simp [product,edge,h,mul_comm]

private theorem pair_cost (a : Nat → Bool) (l r : Literal Nat) :
    occurrenceCost a (pair l r) = spin (l.eval a) * spin (r.eval a) := by
  obtain ⟨u,p⟩ := l
  obtain ⟨v,q⟩ := r
  unfold occurrenceCost pair
  rw [product_edge]
  cases p <;> cases q <;> cases hu : a u <;> cases hv : a v <;> norm_num [spin,Literal.eval,hu,hv]

private def mixed (a : Nat → Bool) (r : Clause Nat) : Bool :=
  r.eval a && r.eval (fun v => !(a v))

private theorem row_exact (a : Nat → Bool) (r : Clause Nat) (size : r.length = 3) :
    ((rowPairs r).map (occurrenceCost a)).sum = if mixed a r then -1 else 3 := by
  obtain ⟨l,k,m,rfl⟩ : ∃ l k m, r = [l,k,m] := by
    obtain _ | ⟨l,_ | ⟨k,_ | ⟨m,_ | ⟨_,_⟩⟩⟩⟩ := r <;> simp_all
  have flipEval (p : Literal Nat) : p.eval (fun v => !(a v)) = !(p.eval a) := by
    obtain ⟨u,b⟩ := p
    cases b <;> cases hu : a u <;> simp [Literal.eval,hu]
  simp only [rowPairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_cost,mixed,
    Clause.eval_cons,Clause.eval_nil,flipEval]
  cases l.eval a <;> cases k.eval a <;> cases m.eval a <;> norm_num [spin]

private theorem occurrences_append (a : Nat → Bool) (r : Clause Nat) (f : CNF Nat) :
    ((occurrences (r::f)).map (occurrenceCost a)).sum =
      ((rowPairs r).map (occurrenceCost a)).sum + ((occurrences f).map (occurrenceCost a)).sum := by
  simp [occurrences]

theorem score_floor (a : Nat → Bool) (f : CNF Nat) (exactThree : ∀ r ∈ f, r.length = 3) :
    -(f.length : ℚ) ≤ energyCost a (coalesce (occurrences f)) ∧
    (energyCost a (coalesce (occurrences f)) = -(f.length : ℚ) ↔ f.evalNAE a = true) := by
  simp only [coalesce_exact]
  induction f with
  | nil => simp [occurrences,CNF.evalNAE]
  | cons r f ih =>
    obtain ⟨lb,eq⟩ := ih (fun q h => exactThree q (List.mem_cons_of_mem _ h))
    rw [occurrences_append,row_exact a r (exactThree _ List.mem_cons_self)]
    have rest : CNF.evalNAE a (r::f) = (mixed a r && CNF.evalNAE a f) := by
      simp only [CNF.evalNAE,CNF.eval_cons,mixed]
      cases r.eval a <;> cases r.eval (fun v => !(a v)) <;> cases CNF.eval a f <;>
        cases CNF.eval (fun v => !(a v)) f <;> decide
    rw [rest]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    cases mixed a r
    · simp
      constructor
      · linarith
      · intro zero
        linarith
    · simp only [ite_true,Bool.true_and]
      constructor
      · linarith
      · rw [← eq]
        constructor <;> intro h <;> linarith

def acceptsRaw (f : CNF Nat) : Bool :=
  f.all (fun r => r.length == 3 && f.contains (r.map flipLiteral))

def compile (f : CNF Nat) : Option Energy :=
  if acceptsRaw f then some (-(f.length : Int),coalesce (occurrences f)) else none

private theorem flip_eval (a : Nat → Bool) (r : Clause Nat) :
    Clause.eval a (r.map flipLiteral) = r.eval (fun v => !(a v)) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨u,b⟩ := l
    cases b <;> cases ha : a u <;>
      simp [flipLiteral,CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.flip,Literal.eval,Clause.eval_cons,ha,ih]

theorem compile_exact (a : Nat → Bool) {f : CNF Nat} {e : Energy} (h : compile f = some e) :
    energyCost a e.2 ≥ (e.1 : ℚ) ∧ (energyCost a e.2 ≤ (e.1 : ℚ) ↔ f.eval a = true) := by
  have yes : acceptsRaw f = true := by
    cases hguard : acceptsRaw f <;> simp_all [compile]
  have data := List.all_eq_true.mp yes
  have ternary (r : Clause Nat) (hr : r ∈ f) : r.length = 3 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data r hr)).1
  have both (truth : f.eval a = true) : f.eval (fun v => !(a v)) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rw [← flip_eval]
    exact (CNF.eval_eq_true_iff ..).mp truth _ (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (data r hr)).2)
  have found : e = (-(f.length : Int),coalesce (occurrences f)) := by simpa [compile,yes,eq_comm] using h
  subst e
  obtain ⟨floor,eq⟩ := score_floor a f ternary
  simp only [Int.cast_neg,Int.cast_natCast]
  refine ⟨floor,?_⟩
  constructor
  · intro le
    exact (Bool.and_eq_true_iff.mp (eq.mp (le_antisymm le floor))).1
  · intro truth
    exact (eq.mpr (Bool.and_eq_true_iff.mpr ⟨truth,both truth⟩)).le

#print axioms coalesce_exact
#print axioms score_floor
#print axioms compile_exact

end CanonicalResidual.NAE.QuadraticStar
