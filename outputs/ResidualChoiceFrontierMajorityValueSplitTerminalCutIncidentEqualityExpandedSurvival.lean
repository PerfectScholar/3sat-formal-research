import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedExtension

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Triple rowHolds)
open Cslib.Logic.PL
open NAE (Hypergraph ThreeUniform LargeUnions Hull Internal)
open LocalRefutation (Survives ClosedAssignment Extends)

private theorem clause_names (r : Triple) {c : Clause Nat} (used : c ∈ Anchors.rowCNF r) :
    c.map Prod.fst = Names r := by
  simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> rfl

private theorem outside_count {edges : Hypergraph} {orient : Finset Nat → Triple}
    (size : ThreeUniform edges) (shape : Supports edges orient) {e : Finset Nat} (he : e ∈ edges)
    {c : Clause Nat} (used : c ∈ Anchors.rowCNF (orient e)) (domain : Finset Nat) :
    (c.filter fun l => Decidable.decide (l.1 ∉ domain)).length = (e \ domain).card := by
  let ns := (Names (orient e)).filter (fun n => Decidable.decide (n ∉ domain))
  have same : ns.toFinset = e \ domain := by
    ext v
    have member : v ∈ Names (orient e) ↔ v ∈ e := by
      have matched : v ∈ (Names (orient e)).toFinset ↔ v ∈ e := by rw [shape e he]
      exact List.mem_toFinset.symm.trans matched
    simp only [ns,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_sdiff,member]
  have count := List.toFinset_card_of_nodup ((oriented_nodup size shape he).filter
    (fun n => Decidable.decide (n ∉ domain)))
  rw [← same,show ns.toFinset.card = ns.length from count]
  dsimp only [ns]
  rw [← clause_names _ used,List.filter_map,List.length_map]
  rfl

private theorem closed_oriented {edges : Hypergraph} {orient : Finset Nat → Triple}
    (size : ThreeUniform edges) (shape : Supports edges orient)
    {domain : Finset Nat} {a : Nat → Bool} (closed : NAE.Closed edges domain)
    (model : ∀ e ∈ Internal edges domain, rowHolds (orient e) a) :
    ClosedAssignment (body (orientedRows edges orient)) domain a := by
  intro c used count
  obtain ⟨r,hr,fromRow⟩ := List.mem_flatMap.mp used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have listed := Finset.mem_toList.mp he
  rw [outside_count size shape listed fromRow domain] at count
  have no := closed e listed
  have inside : e ⊆ domain := by
    intro n hn
    by_contra off
    have pos := Finset.card_pos.mpr ⟨n,Finset.mem_sdiff.mpr ⟨hn,off⟩⟩
    omega
  refine ⟨fun l hl => inside ?_,?_⟩
  · rw [← shape e listed,← clause_names _ fromRow,List.mem_toFinset]
    exact List.mem_map_of_mem hl
  · have yes := (Anchors.rowCNF_exact a (orient e)).mpr (model e (Finset.mem_filter.mpr ⟨listed,inside⟩))
    exact (CNF.eval_eq_true_iff ..).mp yes c fromRow

theorem survives_oriented_hull {edges : Hypergraph} {orient : Finset Nat → Triple} {limit : Nat}
    (size : ThreeUniform edges) (shape : Supports edges orient) (expand : LargeUnions edges limit)
    (d : Nat) {seed domain : Finset Nat} {a : Nat → Bool} (hull : Hull edges seed domain)
    (model : ∀ e ∈ Internal edges domain, rowHolds (orient e) a)
    (spare : seed.card+d ≤ limit) : Survives d (body (orientedRows edges orient)) domain a := by
  induction d generalizing seed domain a with
  | zero => exact closed_oriented size shape hull.closed model
  | succ d ih =>
    refine ⟨closed_oriented size shape hull.closed model,?_⟩
    intro v
    let next := insert v seed
    have bound : next.card+d ≤ limit := by
      have more := Finset.card_insert_le (s := seed) (a := v)
      change (insert v seed).card+d ≤ limit
      omega
    obtain ⟨larger,newHull⟩ := NAE.has_hull size expand (show next.card ≤ limit by omega)
    have included : domain ⊆ larger :=
      hull.least larger ((Finset.subset_insert _ _).trans newHull.includes) newHull.closed
    let interior := Internal edges larger
    have small := NAE.internal_bound size expand (show next.card ≤ limit by omega) newHull
    have localShape : Supports interior orient := fun e he => shape e (Finset.mem_filter.mp he).1
    have known : ∀ e ∈ interior, e ⊆ domain → rowHolds (orient e) a := by
      intro e he inside
      exact model e (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,inside⟩)
    have atMost : ∀ e ∈ interior, e ⊆ domain ∨ (e ∩ domain).card ≤ 1 :=
      fun e he => NAE.closed_small_intersection size hull.closed (Finset.mem_filter.mp he).1
    obtain ⟨b,stable,holds⟩ := extend_oriented interior orient domain a (NAE.internal_uniform size)
      localShape (NAE.internal_expands expand small) known (.inr atMost)
    exact ⟨larger,b,⟨included,stable⟩,newHull.includes (Finset.mem_insert_self _ _),ih newHull holds bound⟩

theorem survives_oriented_seed {edges : Hypergraph} {orient : Finset Nat → Triple} {limit d : Nat}
    (size : ThreeUniform edges) (shape : Supports edges orient) (expand : LargeUnions edges limit)
    {seed : Finset Nat} {a : Nat → Bool} (smallSeed : seed.card ≤ 2) (budget : seed.card+d ≤ limit) :
    ∃ domain b, Extends seed a domain b ∧ Survives d (body (orientedRows edges orient)) domain b := by
  have fits : seed.card ≤ limit := by omega
  obtain ⟨domain,hull⟩ := NAE.has_hull size expand fits
  let interior := Internal edges domain
  have small := NAE.internal_bound size expand fits hull
  have localShape : Supports interior orient := fun e he => shape e (Finset.mem_filter.mp he).1
  have known : ∀ e ∈ interior, e ⊆ seed → rowHolds (orient e) a := by
    intro e he inside
    have three := size e (Finset.mem_filter.mp he).1
    have bound := Finset.card_le_card inside
    omega
  obtain ⟨b,agrees,model⟩ := extend_oriented interior orient seed a (NAE.internal_uniform size)
    localShape (NAE.internal_expands expand small) known (.inl smallSeed)
  exact ⟨domain,b,⟨hull.includes,agrees⟩,survives_oriented_hull size shape expand d hull model budget⟩

theorem oriented_two_pin_probe {edges : Hypergraph} {orient : Finset Nat → Triple} {d : Nat}
    (size : ThreeUniform edges) (shape : Supports edges orient) (expand : LargeUnions edges (d+2))
    {u v : Nat} (aside : u ≠ v) (s t : Bool) :
    Probe.scan d (((body (orientedRows edges orient)).restrict u s).restrict v t) = false := by
  let a : Nat → Bool := Function.update (Function.update (fun _ => false) u s) v t
  have first : a u = s := by simp [a,Function.update_of_ne aside]
  have second : a v = t := by simp [a]
  let seed : Finset Nat := {u,v}
  have small : seed.card ≤ 2 := DistinctSupports.card_pair u v
  obtain ⟨domain,b,extend,safe⟩ := survives_oriented_seed (d := d) size shape expand
    (seed := seed) (a := a) small (by omega)
  have uh : u ∈ seed := by simp [seed]
  have vh : v ∈ seed := by simp [seed]
  have pinned := (safe.restrict (extend.1 uh)).restrict (extend.1 vh)
  rw [(extend.2 u uh).trans first,(extend.2 v vh).trans second] at pinned
  apply Bool.eq_false_iff.mpr
  intro proved
  exact LocalRefutation.trace_excludes_survival (Probe.scan_trace _ _ proved) _ _ pinned

theorem oriented_evidence_empty {edges : Hypergraph} {orient : Finset Nat → Triple} {d : Nat}
    (size : ThreeUniform edges) (shape : Supports edges orient) (expand : LargeUnions edges (d+2)) :
    HornPair.evidenceAt d (body (orientedRows edges orient)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨u,v,bit⟩ present
  have less := ((HornPair.pair_iff ..).mp present).2.2
  have missed := oriented_two_pin_probe size shape expand (Nat.ne_of_lt less) false
    (!(SignedPropagationSubstitution.signedValue false bit))
  simp [HornPair.detectsAt,HornPair.badPhase,missed]

theorem oriented_saturation_fixed {edges : Hypergraph} {orient : Finset Nat → Triple} {d : Nat}
    (size : ThreeUniform edges) (shape : Supports edges orient) (expand : LargeUnions edges (d+2)) :
    HornPair.runWith (HornPair.evidenceAt d) (body (orientedRows edges orient)) =
      body (orientedRows edges orient) :=
  HornPair.runWith_fixed_of_empty (oriented_evidence_empty size shape expand)

theorem oriented_support_list {edges : Hypergraph} {orient : Finset Nat → Triple}
    (shape : Supports edges orient) :
    (orientedRows edges orient).map (fun r => (Names r).toFinset) = edges.toList := by
  unfold orientedRows
  rw [List.map_map]
  calc
    _ = edges.toList.map id := List.map_congr_left (fun e he => shape e (Finset.mem_toList.mp he))
    _ = _ := List.map_id _

theorem shared_names_force_same_support {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) {e q : Finset Nat} (he : e ∈ edges) (hq : q ∈ edges)
    {u v : Nat} (aside : u ≠ v) (ue : u ∈ e) (ve : v ∈ e) (uq : u ∈ q) (vq : v ∈ q) : e = q := by
  by_contra different
  let t : Hypergraph := {e,q}
  have inside : t ⊆ edges := by
    intro f hf
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> assumption
  have many : t.card = 2 := by simp [t,different]
  have union := expand t inside (by simp [t]) (by omega)
  have shared : 1 < (e ∩ q).card := Finset.one_lt_card.mpr
    ⟨u,Finset.mem_inter.mpr ⟨ue,uq⟩,v,Finset.mem_inter.mpr ⟨ve,vq⟩,aside⟩
  have count := Finset.card_union_add_card_inter e q
  rw [size e he,size q hq] at count
  have same : t.biUnion id = e ∪ q := by simp [t,Finset.biUnion_insert]
  rw [many,same] at union
  omega

theorem oriented_linear {edges : Hypergraph} {orient : Finset Nat → Triple}
    (size : ThreeUniform edges) (shape : Supports edges orient) (expand : LargeUnions edges 2) :
    Linear (orientedRows edges orient) := by
  constructor
  · intro r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact oriented_nodup size shape (Finset.mem_toList.mp he)
  · intro r hr s hs u ur v vr aside us vs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    have he' := Finset.mem_toList.mp he
    have hq' := Finset.mem_toList.mp hq
    have ue : u ∈ e := shape e he' ▸ List.mem_toFinset.mpr ur
    have ve : v ∈ e := shape e he' ▸ List.mem_toFinset.mpr vr
    have uq : u ∈ q := shape q hq' ▸ List.mem_toFinset.mpr us
    have vq : v ∈ q := shape q hq' ▸ List.mem_toFinset.mpr vs
    exact congrArg orient (shared_names_force_same_support size expand he' hq' aside ue ve uq vq)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
