import ResidualColourLayerWinding

/-! Verify that every apex has a two-colour lift, using colourings of vertex deletions. -/
namespace CanonicalResidual.ColourApexFold.LayerWinding.Local

open PairQuotient

set_option maxHeartbeats 1500000

def neighbors (g : Graph) (v : Nat) : List Nat :=
  g.2.filterMap fun e => if e.1 == v then some e.2 else if e.2 == v then some e.1 else none

theorem mem_neighbors {g : Graph} {v u : Nat} : u ∈ neighbors g v ↔ adjacent g v u = true := by
  rw [neighbors,List.mem_filterMap,adjacent_iff]
  constructor
  · rintro ⟨⟨x,y⟩,used,atEdge⟩
    simp only [beq_iff_eq] at atEdge
    split at atEdge
    · rename_i hv
      obtain rfl := Option.some.inj atEdge
      subst x
      exact .inl used
    · split at atEdge
      · rename_i hv
        obtain rfl := Option.some.inj atEdge
        subst y
        exact .inr used
      · contradiction
  · rintro (direct | backward)
    · exact ⟨(v,u),direct,by simp⟩
    · refine ⟨(u,v),backward,?_⟩
      by_cases same : u = v <;> simp [same]

def far (g : Graph) (a v : Nat) : Bool :=
  let fromA := neighbors g a
  let fromV := neighbors g v
  (a != v) && !fromA.contains v && !fromA.any fromV.contains

theorem far_data {g : Graph} {a v : Nat} (w : far g a v = true) :
    a ≠ v ∧ adjacent g a v = false ∧
      ∀ t, adjacent g a t = true → adjacent g v t = false := by
  simp only [far,Bool.and_eq_true_iff,Bool.not_eq_true',bne_iff_ne] at w
  refine ⟨w.1.1,Bool.eq_false_iff.mpr (fun near => ?_),?_⟩
  · exact Bool.false_ne_true (w.1.2.symm.trans (List.contains_iff_mem.mpr (mem_neighbors.mpr near)))
  · intro t tNear
    apply Bool.eq_false_iff.mpr
    intro vNear
    have both := List.any_eq_true.mpr ⟨t,mem_neighbors.mpr tNear,List.contains_iff_mem.mpr (mem_neighbors.mpr vNear)⟩
    exact Bool.false_ne_true (w.2.symm.trans both)

def isolate (g : Graph) (v : Nat) : Graph :=
  (g.1,g.2.filter fun e => e.1 != v && e.2 != v)

private theorem omit_adjacent {g : Graph} {cut x y : Nat} (hx : x ≠ cut) (hy : y ≠ cut)
    (edge : adjacent g x y = true) : adjacent (isolate g cut) x y = true := by
  apply adjacent_iff.mpr
  rcases adjacent_iff.mp edge with forward | backward
  · exact .inl (List.mem_filter.mpr ⟨forward,by simp [hx,hy]⟩)
  · exact .inr (List.mem_filter.mpr ⟨backward,by simp [hx,hy]⟩)

theorem far_keeps_lift {g : Graph} {a v : Nat} (anchor : a ∈ g.1) (separate : far g a v = true)
    (localModel : Colourable (isolate g v) 3) : Colourable (ApexLift.lift g a) 2 := by
  obtain ⟨ha,hav,hpath⟩ := far_data separate
  obtain ⟨paint,fit⟩ := ApexLift.lift_colourable (k := 2) (by decide) (g := isolate g v) (apex := a)
    anchor localModel
  have shadow {s : Nat} (inShadow : s ∈ shadows g a) : s ≠ v ∧ s ∈ shadows (isolate g v) a := by
    have ⟨used,near⟩ := mem_shadows.mp inShadow
    have different : s ≠ v := fun same => Bool.false_ne_true (hav.symm.trans (same ▸ near))
    exact ⟨different,mem_shadows.mpr ⟨used,omit_adjacent ha different near⟩⟩
  have reachable {s x : Nat} (inShadow : s ∈ shadows g a) (near : adjacent g s x = true) : x ≠ v := by
    intro same
    subst x
    have forbidden := hpath s (mem_shadows.mp inShadow).2
    exact Bool.false_ne_true (forbidden.symm.trans ((adjacent_symm g v s).trans near))
  have verify (e : Edge) (used : e ∈ (ApexLift.lift g a).2) : paint e.1 ≠ paint e.2 := by
    obtain ⟨u,w,t,s,original,⟨hu,hw,ht,hs,first,next⟩,rfl⟩ := ApexLift.lift_edge_data used
    have tu := reachable hs next
    have tw := reachable ht first
    have tm := shadow ht
    have sm := shadow hs
    have oldLink := omit_adjacent tu tw (adjacent_iff.mpr (.inl original))
    exact fit _ (ApexLift.state_mem hu tm.2) _ (ApexLift.state_mem hw sm.2)
      (ApexLift.lift_has_link oldLink ⟨hu,hw,tm.2,sm.2,
        omit_adjacent tm.1 tw first,omit_adjacent sm.1 tu next⟩)
  refine ⟨paint,fun x _ y _ edge => ?_⟩
  rcases adjacent_iff.mp edge with e | e
  · exact verify (x,y) e
  · exact (verify (y,x) e).symm

abbrev Deletion := Nat × Nat

def colour (code v : Nat) : Fin 3 := ⟨(code / 3^v) % 3,Nat.mod_lt _ (by decide)⟩

def validDeletion (g : Graph) (p : Deletion) : Bool :=
  (isolate g p.1).2.all fun e => colour p.2 e.1 != colour p.2 e.2

theorem deletion_colourable {g : Graph} {p : Deletion} (pass : validDeletion g p = true) :
    Colourable (isolate g p.1) 3 := by
  have edge (e : Edge) (used : e ∈ (isolate g p.1).2) : colour p.2 e.1 ≠ colour p.2 e.2 :=
    bne_iff_ne.mp (List.all_eq_true.mp pass e used)
  refine ⟨colour p.2,fun u _ w _ linked => ?_⟩
  rcases adjacent_iff.mp linked with forward | backward
  · exact edge (u,w) forward
  · exact (edge (w,u) backward).symm

def allLive (g : Graph) (proofs : List Deletion) : Bool :=
  (proofs.all (validDeletion g)) &&
    g.1.all (fun a => !(neighbors g a).contains a && proofs.any (fun p => far g a p.1))

theorem all_live_sound {g : Graph} {proofs : List Deletion} (pass : allLive g proofs = true) : dead g = false := by
  obtain ⟨valid,localCert⟩ := Bool.and_eq_true_iff.mp pass
  have allAt {a : Nat} (used : a ∈ g.1) : (!(neighbors g a).contains a) = true ∧
      proofs.any (fun p => far g a p.1) = true := Bool.and_eq_true_iff.mp (List.all_eq_true.mp localCert a used)
  apply Bool.eq_false_iff.mpr
  intro found
  rcases Bool.or_eq_true_iff.mp found with self | bad
  · obtain ⟨a,used,edge⟩ := List.any_eq_true.mp self
    have present := List.contains_iff_mem.mpr (mem_neighbors.mpr edge)
    simpa only [present,Bool.not_true,Bool.false_eq_true] using (allAt used).1
  · obtain ⟨a,used,impossible⟩ := List.any_eq_true.mp bad
    obtain ⟨p,listed,separate⟩ := List.any_eq_true.mp (allAt used).2
    exact ApexLift.rejects_at_iff.mp impossible
      (far_keeps_lift used separate (deletion_colourable (List.all_eq_true.mp valid p listed)))

def PairCertificates := List Deletion × List Deletion

def verifiesAt (g : Graph) (e : Edge) (cs : PairCertificates) : Bool :=
  allLive (addEdge g e) cs.1 && allLive (identify g e) cs.2

def verifiesOn (g : Graph) (es : List Edge) (cs : List PairCertificates) : Bool :=
  (es.length == cs.length) && (es.zip cs).all (fun p => verifiesAt g p.1 p.2)

def verifiesGroups (g : Graph) (es : List Edge) : List (List PairCertificates) → Bool
  | [] => es.isEmpty
  | cs :: tail => verifiesOn g (es.take cs.length) cs && verifiesGroups g (es.drop cs.length) tail

theorem verifies_at_sound {g : Graph} {e : Edge} {cs : PairCertificates}
    (checked : verifiesAt g e cs = true) : probe g e = none := by
  have ⟨diff,same⟩ := Bool.and_eq_true_iff.mp checked
  simp only [probe,all_live_sound diff,all_live_sound same,Bool.false_eq_true,ite_false]

theorem verifies_on_sound {g : Graph} {es : List Edge} {cs : List PairCertificates}
    (checked : verifiesOn g es cs = true) : ∀ e ∈ es, probe g e = none := by
  obtain ⟨lengths,all⟩ := Bool.and_eq_true_iff.mp checked
  intro e used
  obtain ⟨i,bound,same⟩ := List.mem_iff_getElem.mp used
  have ilen : i < cs.length := (beq_iff_eq.mp lengths) ▸ bound
  have position : (e,cs[i]) ∈ es.zip cs := by
    rw [← same,← List.getElem_zip (h := by rw [List.length_zip]; omega)]
    exact List.getElem_mem _
  exact verifies_at_sound (List.all_eq_true.mp all _ position)

theorem verifies_groups_sound {g : Graph} {es : List Edge} {cs : List (List PairCertificates)}
    (checked : verifiesGroups g es cs = true) : ∀ e ∈ es, probe g e = none := by
  induction cs generalizing es with
  | nil =>
    have empty : es = [] := List.isEmpty_iff.mp checked
    simp [empty]
  | cons first later ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp checked
    intro e used
    rw [← List.take_append_drop first.length es] at used
    exact (List.mem_append.mp used).elim (verifies_on_sound head e) (ih rest e)

theorem run_fixed_by_certificates {g : Graph} {self : List Deletion} {cs : List (List PairCertificates)}
    (normal : normalize g = g) (alive : allLive g self = true) (pairs : verifiesGroups g (candidates g) cs = true) :
    run g = some g := by
  have unchanged : PairQuotient.step g = some g := by
    have exhausted := List.findSome?_eq_none_iff.mpr (verifies_groups_sound pairs)
    simp only [PairQuotient.step,all_live_sound alive,Bool.false_eq_true,ite_false,exhausted,Option.getD_none]
  have stable : advance (some g) = some g := unchanged
  unfold run
  rw [normal]
  exact Function.iterate_fixed (f := advance) stable _

end CanonicalResidual.ColourApexFold.LayerWinding.Local
