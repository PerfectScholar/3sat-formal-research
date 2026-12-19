import ResidualNAEQuadraticCliqueFourClosureMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Iteration (evalInteger Feasible live_hit)
open Budget (edgeMass mass)
open TripleBoundary (xorModel xor_score_mod_four scaleRows)

set_option maxHeartbeats 5500000

private def positivePlane : State → State × State × State
  | (true,false,false) => ((true,false,false),(true,true,false),(true,false,true))
  | (false,true,false) => ((false,true,false),(true,true,false),(false,true,true))
  | (false,false,true) => ((false,false,true),(true,false,true),(false,true,true))
  | (true,true,false) => ((false,false,false),(true,true,false),(false,false,true))
  | (true,false,true) => ((false,false,false),(false,true,false),(true,false,true))
  | (false,true,true) => ((false,false,false),(true,false,false),(false,true,true))
  | (true,true,true) => ((true,false,false),(false,true,false),(false,false,true))
  | (false,false,false) => ((false,false,false),(false,false,false),(false,false,false))

private def planeSum (f : State → Int) (t : State × State × State) : Int :=
  f t.1 + f t.2.1 + f t.2.2 + f (xorState t.1 t.2.1 t.2.2)

private theorem numerator_plane (m : Profile) (k : State) (nonconstant : k ≠ (false,false,false)) :
    numerator m k + numerator m (false,false,false) = 2*planeSum (read m) (positivePlane k) := by
  rcases k with ⟨_ | _,_ | _,_ | _⟩ <;>
    simp [positivePlane,planeSum,numerator,xorState,masks,signBit,intSpin] at nonconstant ⊢ <;> ring

private theorem integral_of_planes {m : Profile} (zero : quartic m = 0)
    (planes : ∀ s t u, (read m s + read m t + read m u + read m (xorState s t u)) % 4 = 0) :
    integral m = true := by
  have divisible (k : State) : planeSum (read m) (positivePlane k) % 4 = 0 :=
    planes (positivePlane k).1 (positivePlane k).2.1 (positivePlane k).2.2
  have top := numerator_plane m allThree (by decide)
  change numerator m allThree = 0 at zero
  have target := divisible allThree
  have total : numerator m (false,false,false) % 8 = 0 := by omega
  apply List.all_eq_true.mpr
  intro k _
  apply beq_iff_eq.mpr
  by_cases constant : k = (false,false,false)
  · simpa only [constant] using total
  · have h := numerator_plane m k constant
    have mod := divisible k
    omega

theorem integral_of_lift {p : Ports} (ordered : Ordered p) {xs tail : List Coupling} {m : Profile}
    (h : UniformModFour xs) (zero : quartic m = 0)
    (lift : ∀ a, ∃ b, evalInteger xs b = read m (agreement p a) + evalInteger tail a) : integral m = true := by
  apply integral_of_planes zero
  intro s t u
  obtain ⟨a,sa⟩ := agreement_surjective ordered s
  obtain ⟨b,sb⟩ := agreement_surjective ordered t
  obtain ⟨c,sc⟩ := agreement_surjective ordered u
  have sd : agreement p (xorModel a b c) = xorState s t u := by rw [agreement_xor,sa,sb,sc]
  obtain ⟨a',ha⟩ := lift a
  obtain ⟨b',hb⟩ := lift b
  obtain ⟨c',hc⟩ := lift c
  obtain ⟨d',hd⟩ := lift (xorModel a b c)
  have ab := h a' b'
  have ac := h a' c'
  have ad := h a' d'
  have sum := xor_score_mod_four tail a b c
  rw [sa] at ha
  rw [sb] at hb
  rw [sc] at hc
  rw [sd] at hd
  omega

private def chargedMass (r : Record) : Nat := if r.1.isSome then edgeMass r.2 else 0

private theorem edge_mass_append (xs ys : List Coupling) : edgeMass (xs ++ ys) = edgeMass xs + edgeMass ys := by
  simp only [edgeMass,List.map_append,List.sum_append]

private theorem edge_mass_scale (d : Int) (xs : List Coupling) : edgeMass (scaleRows d xs) = d.natAbs * edgeMass xs := by
  induction xs with
  | nil => simp [edgeMass,scaleRows]
  | cons r rs ih =>
    change (d*r.2).natAbs + edgeMass (scaleRows d rs) = d.natAbs * (r.2.natAbs + edgeMass rs)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

private theorem mass_balance (rs : List Record) :
    (rs.map chargedMass).sum + edgeMass (retained rs) = (rs.map (fun r => edgeMass r.2)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨found,ys⟩ := r
    cases found <;> simp only [chargedMass,List.map_cons,List.sum_cons,retained,List.flatMap_cons,Option.isSome_none,
      Option.isSome_some,ite_true,Bool.false_eq_true,ite_false,zero_add,List.nil_append,edge_mass_append] at ih ⊢ <;> omega

theorem offered_mass {p : Ports} {clauses : Nat} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (degree : quartic (sumProfiles (menus (recordsWith p e.2 offer))) = 0) :
    let rs := recordsWith p e.2 offer
    mass (assemble p e.1 rs) ≤ (scale (sumProfiles (menus rs))).natAbs * mass e := by
  let rows := recordsWith p e.2 offer
  let t := sumProfiles (menus rows)
  let d := scale t
  let q := emit p t
  have sizes : (rows.map chargedMass).sum + edgeMass (retained rows) = edgeMass e.2 := by
    rw [mass_balance]
    simpa only [rows,recordsWith,edgeMass,List.map_map,Function.comp_def] using Select.pieces_charge p e.2 (fun r => r.2.natAbs)
  have table : BoundedProfile (read t) (rows.map chargedMass).sum := by
    apply sum_profiles_bound
    intro r hr
    obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
    cases h : offer ys with
    | none =>
      have z (s : State) : read ((0,0,0,0),(0,0,0,0)) s = 0 := by rcases s with ⟨_ | _,_ | _,_ | _⟩ <;> rfl
      simpa only [h,Option.getD_none,chargedMass,Option.isSome_none,Bool.false_eq_true,ite_false] using
        (show BoundedProfile (read ((0,0,0,0),(0,0,0,0))) 0 from by intro s t u; simp [plane,z])
    | some m =>
      simpa only [h,Option.getD_some,chargedMass,Option.isSome_some,ite_true] using
        conditional_profile_bound (profile_exact ordered (valid ys m h))
  have part : mass q ≤ d.natAbs * (rows.map chargedMass).sum :=
    emit_mass p (combined_parity ordered e.2 valid) degree table
  have shift : (d*e.1-q.1).natAbs ≤ d.natAbs*e.1.natAbs + q.1.natAbs := by
    simpa only [sub_eq_add_neg,Int.natAbs_mul,Int.natAbs_neg] using Int.natAbs_add_le (d * e.1) (-q.1)
  change (d*e.1-q.1).natAbs + edgeMass (q.2 ++ scaleRows d (retained rows)) ≤ d.natAbs * mass e
  rw [edge_mass_append,edge_mass_scale]
  calc
    _ ≤ d.natAbs*e.1.natAbs + mass q + d.natAbs*edgeMass (retained rows) := by unfold mass; omega
    _ ≤ d.natAbs*e.1.natAbs + d.natAbs*(rows.map chargedMass).sum + d.natAbs*edgeMass (retained rows) := by omega
    _ = _ := by rw [Nat.add_assoc,← Nat.mul_add,sizes,mass,Nat.mul_add]

private theorem shifted_mod_four {c a b x y : Int} (va : c+a = x) (vb : c+b = y)
    (h : x % 4 = y % 4) : a % 4 = b % 4 := by omega

private theorem doubled_mod_four {c a b x y u v : Int} (va : c+a = 2*(x+u)) (vb : c+b = 2*(y+v))
    (h : x % 2 = y % 2) (g : u % 2 = v % 2) : a % 4 = b % 4 := by omega

theorem offered_dilation {p : Ports} {clauses : Nat} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile} (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (zero : quartic (sumProfiles (menus (recordsWith p e.2 offer))) = 0) :
    let rs := recordsWith p e.2 offer
    let new := (assemble p e.1 rs).2
    let d := scale (sumProfiles (menus rs))
    (d = 1 ∨ d = 2) ∧ (UniformModFour e.2 → d = 1 ∧ UniformModFour new) ∧ (d = 2 → UniformModFour new) := by
  let rs := recordsWith p e.2 offer
  let t := sumProfiles (menus rs)
  let q := emit p t
  let d := scale t
  have parity := combined_parity ordered e.2 valid
  have lift := offered_score_lift ordered e.2 valid
  have values (a : Nat → Bool) : q.1 + evalInteger (assemble p e.1 rs).2 a =
      d * (read t (agreement p a) + evalInteger (retained rs) a) := assembled_score p e.1 rs parity zero a
  change (d = 1 ∨ d = 2) ∧ (UniformModFour e.2 → d = 1 ∧ UniformModFour _) ∧ (d = 2 → UniformModFour _)
  refine ⟨by by_cases h : integral t = true <;> simp [d,scale,h],?_,?_⟩
  · intro old
    have dOne : d = 1 := by
      have integer := integral_of_lift ordered old zero lift
      simp [d,scale,show integral t = true by exact integer]
    refine ⟨dOne,?_⟩
    intro a b
    obtain ⟨a',ha⟩ := lift a
    obtain ⟨b',hb⟩ := lift b
    have same := old a' b'
    have va := values a
    have vb := values b
    rw [dOne,one_mul] at va vb
    change evalInteger e.2 a' = read t (agreement p a) + evalInteger (retained rs) a at ha
    change evalInteger e.2 b' = read t (agreement p b) + evalInteger (retained rs) b at hb
    exact shifted_mod_four (va.trans ha.symm) (vb.trans hb.symm) same
  · intro dTwo a b
    have va := values a
    have vb := values b
    rw [dTwo] at va vb
    have pa := parity (agreement p a)
    have pb := parity (agreement p b)
    have pt := PairBoundary.Summary.eval_parity (retained rs) a b
    exact doubled_mod_four va vb (pa.trans pb.symm) pt

namespace Select

def selectedScale (bound clauses : Nat) (e : Energy) (p : Ports) : Int :=
  let rs := records clauses p e.2
  scale (sumProfiles (menus (restrict (choose bound e.2.length rs) rs)))

theorem selected_scale_of_uniform (bound clauses : Nat) (e : Energy) {p : Ports}
    (ordered : Ordered p) (uniform : UniformModFour e.2) : selectedScale bound clauses e p = 1 := by
  obtain ⟨offer,align,valid,zero⟩ := selected_layout bound clauses p e.2
  rw [← align] at zero
  have h := ((offered_dilation ordered e valid zero).2.1 uniform).1
  rw [align] at h
  exact h

theorem rewrite_doubled_uniform {clauses : Nat} {p : Ports} {e r : Energy} (ordered : Ordered p)
    (hit : rewriteAt clauses e p = some r) (two : selectedScale (64*clauses) clauses e p = 2) :
    UniformModFour r.2 := by
  let raw := selectedRaw (64*clauses) clauses e p
  let out := Budget.normalize raw
  change (if out.2.length < e.2.length then some out else none) = some r at hit
  obtain ⟨offer,align,valid,zero⟩ := selected_layout (64*clauses) clauses p e.2
  rw [← align] at zero
  have congr := (offered_dilation ordered e valid zero).2.2
  rw [align] at congr
  split at hit
  · rw [← Option.some.inj hit]
    exact normalize_uniform_mod_four (congr two)
  · contradiction

theorem ports_live {xs : List Coupling} {p : Ports} (candidate : p ∈ candidates xs) :
    portNames p ⊆ liveNames xs := by
  obtain ⟨t,ht,remaining⟩ := List.mem_flatMap.mp candidate
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp remaining
  obtain ⟨_,a,b,c⟩ := TripleBoundary.candidate_spec ht
  have d := (List.mem_filter.mp hw).1
  intro v hv
  simp only [portNames,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

theorem selected_raw_names {p : Ports} {e : Energy} (candidate : p ∈ candidates e.2) (bound clauses : Nat) :
    liveNames (selectedRaw bound clauses e p).2 ⊆ liveNames e.2 := by
  obtain ⟨offer,align,_,_⟩ := selected_layout bound clauses p e.2
  let rs := recordsWith p e.2 offer
  let t := sumProfiles (menus rs)
  have eq : selectedRaw bound clauses e p = assemble p e.1 rs := by rw [show rs = _ by exact align]; rfl
  intro v hv
  obtain ⟨r,hr,loc⟩ := live_hit.mp hv
  rw [eq] at hr
  change r ∈ (emit p t).2 ++ scaleRows (scale t) (retained rs) at hr
  rcases List.mem_append.mp hr with edge | old
  · simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at edge
    apply ports_live candidate
    rcases edge with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases loc with rfl | rfl <;> simp [portNames]
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp old
    obtain ⟨item,hi,use⟩ := List.mem_flatMap.mp hx
    split at use
    · exact False.elim (List.not_mem_nil use)
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hi
      exact live_hit.mpr ⟨x,PortPartition.row_source hy use,loc⟩

theorem rewrite_properties {clauses : Nat} {e r : Energy} {p : Ports} (ordered : Ordered p)
    (hit : rewriteAt clauses e p = some r) :
    (Feasible r ↔ Feasible e) ∧ r.2.length < e.2.length ∧
    ∃ d : Int, (d = 1 ∨ d = 2) ∧ (UniformModFour e.2 → d = 1 ∧ UniformModFour r.2) ∧
      (d = 2 → UniformModFour r.2) ∧ mass r ≤ d.natAbs * mass e := by
  let raw := selectedRaw (64*clauses) clauses e p
  let out := Budget.normalize raw
  have sound := rewrite_exact ordered hit
  change (if out.2.length < e.2.length then some out else none) = some r at hit
  have ⟨eq,short⟩ : r = out ∧ out.2.length < e.2.length := by
    split at hit
    · rename_i h
      exact ⟨(Option.some.inj hit).symm,h⟩
    · contradiction
  obtain ⟨offer,align,valid,zero⟩ := selected_layout (64*clauses) clauses p e.2
  rw [← align] at zero
  have rawEq : raw = assemble p e.1 (recordsWith p e.2 offer) := by rw [align]; rfl
  obtain ⟨choices,old,new⟩ := offered_dilation ordered e valid zero
  have limit := offered_mass ordered e valid zero
  refine ⟨sound,by simpa only [eq] using short,_,choices,?_,?_,?_⟩
  · intro uniform
    obtain ⟨one,same⟩ := old uniform
    refine ⟨one,?_⟩
    rw [eq]
    exact normalize_uniform_mod_four (by rwa [rawEq])
  · intro two
    rw [eq]
    exact normalize_uniform_mod_four (by rw [rawEq]; exact new two)
  · rw [eq]
    exact (Budget.transport_mass [] raw).trans (by rwa [rawEq])

theorem next_properties {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    (Feasible r ↔ Feasible e) ∧ r.2.length < e.2.length ∧ liveNames r.2 ⊆ liveNames e.2 ∧
      ∃ d : Int, (d = 1 ∨ d = 2) ∧ (UniformModFour e.2 → d = 1 ∧ UniformModFour r.2) ∧
        (d = 2 → UniformModFour r.2) ∧ mass r ≤ d.natAbs * mass e := by
  obtain ⟨pre,p,post,eq,hr,_⟩ := List.findSome?_eq_some_iff.mp hit
  have seen : p ∈ candidates e.2 := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨exactness,short,scaling⟩ := rewrite_properties (candidate_ordered seen) hr
  refine ⟨exactness,short,?_,scaling⟩
  let raw := selectedRaw (64*clauses) clauses e p
  let out := Budget.normalize raw
  change (if out.2.length < e.2.length then some out else none) = some r at hr
  split at hr
  · rw [← Option.some.inj hr]
    exact fun _ hv => selected_raw_names seen _ _ (Budget.normalize_names _ hv)
  · contradiction

end Select

#print axioms integral_of_lift
#print axioms offered_mass
#print axioms offered_dilation
#print axioms Select.selected_scale_of_uniform
#print axioms Select.rewrite_doubled_uniform
#print axioms Select.selected_raw_names
#print axioms Select.next_properties

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
