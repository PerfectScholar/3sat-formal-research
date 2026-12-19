import ResidualNAEQuadraticCliqueTripleMass
import ResidualNAEQuadraticCliqueTripleRewrite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Iteration (live_hit)
open Budget (edgeMass mass)

set_option maxHeartbeats 2650000

private def chargedMass (r : Record) : Nat := if r.1.isSome then edgeMass r.2 else 0

private theorem edge_mass_append (xs ys : List Coupling) : edgeMass (xs ++ ys) = edgeMass xs + edgeMass ys := by
  simp only [edgeMass,List.map_append,List.sum_append]

private theorem edge_mass_scale (d : Int) (xs : List Coupling) : edgeMass (scaleRows d xs) = d.natAbs * edgeMass xs := by
  induction xs with
  | nil => simp [edgeMass,scaleRows]
  | cons r rs ih =>
    change (d*r.2).natAbs + edgeMass (scaleRows d rs) = d.natAbs * (r.2.natAbs + edgeMass rs)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

private theorem selected_mass (rs : List Record) :
    (rs.map chargedMass).sum + edgeMass (retained rs) = (rs.map (fun r => edgeMass r.2)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨found,ys⟩ := r
    cases found <;> simp only [chargedMass,List.map_cons,List.sum_cons,retained,List.flatMap_cons,Option.isSome_none,
      Option.isSome_some,ite_true,Bool.false_eq_true,ite_false,zero_add,List.nil_append,edge_mass_append] at ih ⊢ <;> omega

private theorem aggregate_bound {p : Ports} (ordered : Ordered p) (clauses : Nat) (xs : List Coupling) :
    BoundedProfile (sumProfiles (menus (records clauses p xs))) (((records clauses p xs).map chargedMass).sum) := by
  apply sum_profiles_bound
  intro r hr
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
  cases h : profile clauses p ys with
  | none => simpa only [h,Option.getD_none,chargedMass,Option.isSome_none,Bool.false_eq_true,ite_false] using zero_profile_bound
  | some m => simpa only [h,Option.getD_some,chargedMass,Option.isSome_some,ite_true] using profile_bound ordered h

theorem raw_rewrite_mass {p : Ports} (ordered : Ordered p) (clauses : Nat) (e : Energy) :
    mass (rawRewrite clauses p e) ≤ (scale (sumProfiles (menus (records clauses p e.2)))).natAbs * mass e := by
  let rows := records clauses p e.2
  let t := sumProfiles (menus rows)
  let d := scale t
  let q := emit p t
  have sizes : (rows.map chargedMass).sum + edgeMass (retained rows) = edgeMass e.2 := by
    rw [selected_mass]
    simpa only [rows,records,edgeMass,List.map_map,Function.comp_def] using pieces_charge p e.2 (fun r => r.2.natAbs)
  have bound : mass q ≤ d.natAbs * (rows.map chargedMass).sum :=
    emit_mass p (combined_parity (clauses := clauses) ordered e.2) (aggregate_bound ordered clauses e.2)
  have shift : (d*e.1-q.1).natAbs ≤ d.natAbs*e.1.natAbs + q.1.natAbs := by
    simpa only [sub_eq_add_neg,Int.natAbs_mul,Int.natAbs_neg] using Int.natAbs_add_le (d * e.1) (-q.1)
  change (d*e.1-q.1).natAbs + edgeMass (q.2 ++ scaleRows d (retained rows)) ≤ d.natAbs * mass e
  rw [edge_mass_append,edge_mass_scale]
  calc
    _ ≤ d.natAbs*e.1.natAbs + mass q + d.natAbs*edgeMass (retained rows) := by unfold mass; omega
    _ ≤ d.natAbs*e.1.natAbs + d.natAbs*(rows.map chargedMass).sum + d.natAbs*edgeMass (retained rows) := by
      omega
    _ = _ := by rw [Nat.add_assoc,← Nat.mul_add,sizes,mass,Nat.mul_add]

private theorem retained_sources {rs : List Record} {r : Coupling} (used : r ∈ retained rs) :
    ∃ x ∈ rs, r ∈ x.2 := by
  obtain ⟨x,hx,hr⟩ := List.mem_flatMap.mp used
  split at hr
  · exact False.elim (List.not_mem_nil hr)
  · exact ⟨x,hx,hr⟩

private theorem emit_sources {p : Ports} {t : Profile} {r : Coupling} (h : r ∈ (emit p t).2) :
    r.1.1 ∈ [p.1,p.2.1,p.2.2] ∧ r.1.2 ∈ [p.1,p.2.1,p.2.2] := by
  change r ∈ [((p.1,p.2.1),(coefficients t).2.1),((p.1,p.2.2),(coefficients t).2.2.1),
    ((p.2.1,p.2.2),(coefficients t).2.2.2)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem raw_rewrite_names {p : Ports} {e : Energy} (candidate : p ∈ candidates e.2) (clauses : Nat) :
    liveNames (rawRewrite clauses p e).2 ⊆ liveNames e.2 := by
  let rs := records clauses p e.2
  let t := sumProfiles (menus rs)
  rintro v used
  obtain ⟨r,hr,loc⟩ := live_hit.mp used
  change r ∈ (emit p t).2 ++ scaleRows (scale t) (retained rs) at hr
  rcases List.mem_append.mp hr with added | saved
  · have ends := emit_sources added
    obtain ⟨_,first,middle,last⟩ := candidate_spec candidate
    have inside : v ∈ [p.1,p.2.1,p.2.2] := by rcases loc with rfl | rfl; exacts [ends.1,ends.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl <;> assumption
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp saved
    obtain ⟨x,hx,seen⟩ := retained_sources ha
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
    exact live_hit.mpr ⟨a,(piece_sublist hy).subset seen,loc⟩

theorem next_resources {clauses : Nat} {e r : Energy} (h : next clauses e = some r) :
    r.2.length < e.2.length ∧ mass r ≤ 2*mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  obtain ⟨p,seen,hit⟩ := next_witness h
  obtain ⟨eq,short⟩ := rewrite_read hit
  have bound := raw_rewrite_mass (candidate_spec seen).1 clauses e
  refine ⟨short,?_,?_⟩ <;> rw [eq]
  · exact (Budget.transport_mass [] _).trans (bound.trans (Nat.mul_le_mul_right _ (scale_read_le_two _)))
  · exact fun _ hv => raw_rewrite_names seen clauses (Budget.normalize_names _ hv)

#print axioms raw_rewrite_mass
#print axioms next_resources

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
