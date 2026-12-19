import ResidualNAEQuadraticBudget
import ResidualNAEQuadraticIterationBounds

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Budget

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table)
open scoped BigOperators

set_option maxHeartbeats 1750000

def termMass (ts : Terms) : Nat := (ts.map (fun t => t.2.natAbs)).sum

def edgeMass (es : List Coupling) : Nat := (es.map (fun e => e.2.natAbs)).sum

def mass (e : Energy) : Nat := e.1.natAbs + edgeMass e.2

private theorem sumAbs (ws : List Int) : ws.sum.natAbs ≤ (ws.map Int.natAbs).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

private theorem listSum (ks : List Support) (unique : ks.Nodup) (f : Support → Nat) :
    (ks.map f).sum = ∑ k ∈ ks.toFinset, f k := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using fresh),ih tail]

private theorem filterMass (ts : Terms) (s : Support) :
    (weightAt ts s).natAbs ≤ termMass (ts.filter fun t => t.1 == s) := by
  exact (sumAbs _).trans_eq (by simp [termMass,List.map_map,Function.comp_def])

private theorem mass_group (ts : Terms) (ks : Finset Support)
    (covers : ∀ t ∈ ts, t.1 ∈ ks) :
    (∑ s ∈ ks, termMass (ts.filter fun t => t.1 == s)) = termMass ts := by
  induction ts with
  | nil => simp [termMass]
  | cons t ts ih =>
    let f (s : Support) := if s = t.1 then t.2.natAbs else 0
    have consMass (s : Support) :
        termMass ((t::ts).filter fun e => e.1 == s) =
          f s + termMass (ts.filter fun e => e.1 == s) := by
      by_cases eq : s = t.1
      · subst s
        simp [termMass,f]
      · simp [termMass,f,eq,Ne.symm eq]
    simp only [consMass,Finset.sum_add_distrib]
    rw [ih (fun t ht => covers t (List.mem_cons_of_mem _ ht))]
    have one : (∑ s ∈ ks, f s) = t.2.natAbs := by
      rw [Finset.sum_eq_single t.1]
      · simp [f]
      · intro r _ ne
        simp [f,ne]
      · exact fun no => (no (covers t List.mem_cons_self)).elim
    rw [one]
    rfl

private theorem massFilter (ts : Terms) (p : Term → Bool) :
    termMass (ts.filter p) ≤ termMass ts := by
  induction ts with
  | nil => simp [termMass]
  | cons t ts ih =>
    cases h : p t
    · have filtered : (t::ts).filter p = ts.filter p := by simp [h]
      rw [filtered]
      change termMass (ts.filter p) ≤ t.2.natAbs + termMass ts
      omega
    · simpa [termMass,h,List.filter_cons] using Nat.add_le_add_left ih t.2.natAbs

theorem aggregate_mass (ts : Terms) : termMass (aggregate ts) ≤ termMass ts := by
  let ks := (ts.map Prod.fst).eraseDups
  let ws := ks.map (fun s => (s,weightAt ts s))
  refine (massFilter ws (fun t => t.2 != 0)).trans ?_
  unfold termMass ws
  rw [List.map_map]
  change (ks.map (fun s => (weightAt ts s).natAbs)).sum ≤ termMass ts
  rw [listSum ks (List.nodup_eraseDups ..)]
  apply (Finset.sum_le_sum (fun s (_ : s ∈ ks.toFinset) => filterMass ts s)).trans_eq
  apply mass_group
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem ht))

theorem install_mass_bound (ts : Terms) :
    (weightAt ts []).natAbs + edgeMass (Iteration.pairs ts) ≤ termMass ts := by
  induction ts with
  | nil => simp [weightAt,edgeMass,Iteration.pairs,termMass]
  | cons t ts ih =>
    obtain ⟨s,k⟩ := t
    by_cases empty : s = []
    · subst s
      simp only [weightAt,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,List.sum_cons,
        Iteration.pairs,List.length_nil]
      change (k + weightAt ts []).natAbs + edgeMass (Iteration.pairs ts) ≤ k.natAbs + termMass ts
      exact (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans (by omega)
    · by_cases two : s.length = 2
      · have keep : (s.length == 2) = true := beq_iff_eq.mpr two
        have no : (s == ([] : Support)) = false := Bool.eq_false_of_not_eq_true (empty ∘ beq_iff_eq.mp)
        simp only [weightAt,List.filter_cons,no,Iteration.pairs,keep,ite_true,List.map_cons,
          edgeMass,List.sum_cons,Iteration.couplingOf,termMass]
        change (weightAt ts []).natAbs + (k.natAbs + edgeMass (Iteration.pairs ts)) ≤ k.natAbs + termMass ts
        omega
      · have noPair := Bool.eq_false_of_not_eq_true (two ∘ beq_iff_eq.mp)
        have noConst := Bool.eq_false_of_not_eq_true (empty ∘ beq_iff_eq.mp)
        simp only [weightAt,List.filter_cons,noConst,Iteration.pairs,noPair,edgeMass,
          termMass,List.map_cons,List.sum_cons]
        change (weightAt ts []).natAbs + edgeMass (Iteration.pairs ts) ≤ k.natAbs + termMass ts
        exact ih.trans (by omega)

private theorem moved_mass (ps : Table) (es : List Coupling) : termMass (es.map (moved ps)) = edgeMass es := by
  induction es with
  | nil => simp [termMass,edgeMass]
  | cons r es ih =>
    change (moved ps r).2.natAbs + termMass (es.map (moved ps)) = r.2.natAbs + edgeMass es
    rw [ih]
    congr 1
    change (intSpin (!((CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.lookup ps
      r.1.1).2 ^^ (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.lookup ps
      r.1.2).2)) r.2).natAbs = r.2.natAbs
    unfold intSpin
    split <;> simp

theorem transport_edge_mass (ps : Table) (e : Energy) : edgeMass (transport ps e).2 ≤ edgeMass e.2 := by
  let ts := aggregate (e.2.map (moved ps))
  change edgeMass (Iteration.pairs ts) ≤ edgeMass e.2
  exact (Nat.le_add_left ..).trans ((install_mass_bound ts).trans ((aggregate_mass _).trans_eq (moved_mass ps e.2)))

theorem transport_mass (ps : Table) (e : Energy) : mass (transport ps e) ≤ mass e := by
  let ts := aggregate (e.2.map (moved ps))
  change (e.1 - weightAt ts []).natAbs + edgeMass (Iteration.pairs ts) ≤ _
  calc
    _ ≤ e.1.natAbs + ((weightAt ts []).natAbs + edgeMass (Iteration.pairs ts)) :=
      (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans_eq (by omega)
    _ ≤ e.1.natAbs + termMass ts := Nat.add_le_add_left (install_mass_bound ts) _
    _ ≤ e.1.natAbs + termMass (e.2.map (moved ps)) := Nat.add_le_add_left (aggregate_mass _) _
    _ = mass e := by rw [moved_mass]; rfl

theorem transport_count (ps : Table) (e : Energy) : (transport ps e).2.length ≤ e.2.length := by
  have emit := List.length_filter_le (fun t : Term => t.1.length == 2) (aggregate (e.2.map (moved ps)))
  have merge := Iteration.aggregate_count (e.2.map (moved ps))
  change (Iteration.pairs (aggregate (e.2.map (moved ps)))).length ≤ _
  simp only [Iteration.pairs,List.length_map] at merge ⊢
  exact emit.trans merge

def NoLoops (e : Energy) : Prop := ∀ r ∈ e.2, r.1.1 ≠ r.1.2

theorem transport_noLoops (ps : Table) (e : Energy) : NoLoops (transport ps e) := by
  intro r hr
  obtain ⟨t,ht,eq,_⟩ := Iteration.pairs_origin hr
  obtain ⟨⟨u,hu,eu⟩,_⟩ := mem_aggregate ht
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hu
  have incl : GoodSupport (moved ps g).1 := good_edge ..
  have key : (moved ps g).1 = [r.1.1,r.1.2] := eu.trans eq
  have nd := incl.2.1
  rw [key] at nd
  simpa using nd

theorem floor_noLoops (e : Energy) (h : NoLoops e) : floor e.2 = -(edgeMass e.2 : Int) := by
  have prove (es : List Coupling) (good : ∀ r ∈ es, r.1.1 ≠ r.1.2) :
      floor es = -(edgeMass es : Int) := by
    induction es with
    | nil => simp [floor,edgeMass]
    | cons r es ih =>
      change edgeFloor r + floor es = -((r.2.natAbs+edgeMass es : Nat) : Int)
      rw [ih (fun r hr => good r (List.mem_cons_of_mem _ hr))]
      simp [edgeFloor,good r List.mem_cons_self,add_comm]
  exact prove _ h

theorem transport_slack (ps : Table) (e : Energy) (normal : NoLoops e) :
    (transport ps e).1 - floor (transport ps e).2 ≤ e.1 - floor e.2 := by
  let ts := aggregate (e.2.map (moved ps))
  rw [floor_noLoops e normal,floor_noLoops _ (transport_noLoops ps e)]
  change e.1 - weightAt ts [] - -(edgeMass (Iteration.pairs ts) : Int) ≤ e.1 - -(edgeMass e.2 : Int)
  have bound := (install_mass_bound ts).trans ((aggregate_mass _).trans_eq (moved_mass ps e.2))
  have intBound : ((weightAt ts []).natAbs : Int) + (edgeMass (Iteration.pairs ts) : Int) ≤ edgeMass e.2 := by
    exact_mod_cast bound
  have low : -(weightAt ts []) ≤ ((weightAt ts []).natAbs : Int) := by
    rw [Int.natCast_natAbs]
    exact neg_le_abs _
  omega

#print axioms aggregate_mass
#print axioms transport_mass
#print axioms transport_count
#print axioms transport_slack

end CanonicalResidual.NAE.QuadraticStar.Batch.Budget
