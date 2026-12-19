import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionSummary

/-! Separated pivots can be projected together while their factors share outside names. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open NAE (Hypergraph ThreeUniform Mixed Coloring)

def Separated (edges : Hypergraph) (pivots : Finset Nat) : Prop :=
  ∀ e ∈ edges, (e ∩ pivots).card ≤ 1

private theorem other_outside {edges : Hypergraph} {pivots e : Finset Nat} {x v : Nat}
    (sep : Separated edges pivots) (used : e ∈ edges) (inside : x ∈ e ∩ pivots)
    (hv : v ∈ e) (different : v ≠ x) : v ∉ pivots := by
  intro hit
  have one : ({x} : Finset Nat) = e ∩ pivots :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr inside) (by simpa using sep e used)
  have crossed := Finset.mem_inter.mpr ⟨hv,hit⟩
  rw [← one] at crossed
  exact different (Finset.mem_singleton.mp crossed)

theorem projects_separated_iff {edges : Hypergraph} {pivots : Finset Nat}
    (sep : Separated edges pivots) (a : Assignment) :
    Projects edges pivots a ↔ ∀ x ∈ pivots, Projects edges {x} a := by
  constructor
  · rintro ⟨b,agrees,ok⟩ x hx
    refine ⟨Function.update a x (b x),fun v hv => Function.update_of_ne (by simpa using hv) _ _,?_⟩
    intro e he
    obtain ⟨inEdges,v,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨member,single⟩ := Finset.mem_inter.mp hv
    have atX := Finset.mem_singleton.mp single
    subst v
    have inside : x ∈ e ∩ pivots := Finset.mem_inter.mpr ⟨member,hx⟩
    have needed : e ∈ incident edges pivots := Finset.mem_filter.mpr ⟨inEdges,⟨x,inside⟩⟩
    apply NAE.mixed_transfer (ok e needed)
    intro w hw
    by_cases same : w = x
    · subst w
      exact Function.update_self ..
    · exact (Function.update_of_ne same _ _).trans
        (agrees w (other_outside sep inEdges inside hw same)).symm
  · intro localModels
    classical
    have every (x : ↥pivots) : Projects edges {x.val} a := localModels x.val x.property
    choose localModel outside localOk using every
    let b : Assignment := fun v => if hv : v ∈ pivots then localModel ⟨v,hv⟩ v else a v
    refine ⟨b,fun v hv => dite_eq_right hv,?_⟩
    intro e he
    obtain ⟨inEdges,x,inBoth⟩ := Finset.mem_filter.mp he
    obtain ⟨onEdge,hx⟩ := Finset.mem_inter.mp inBoth
    let pick : ↥pivots := ⟨x,hx⟩
    have active : e ∈ incident edges {pick.val} :=
      Finset.mem_filter.mpr ⟨inEdges,x,Finset.mem_inter.mpr ⟨onEdge,Finset.mem_singleton_self x⟩⟩
    apply NAE.mixed_transfer (localOk pick e active)
    intro v hv
    by_cases same : v = x
    · subst v
      exact dite_eq_left hx
    · exact (dite_eq_right (other_outside sep inEdges inBoth hv same)).trans
        (outside pick v (by simpa [pick] using same)).symm

def untouched (edges : Hypergraph) (pivots : Finset Nat) : Hypergraph :=
  edges.filter fun e => ¬ (e ∩ pivots).Nonempty

theorem full_projection_iff (edges : Hypergraph) (pivots : Finset Nat) (a : Assignment) :
    (∃ b : Assignment, (∀ v ∉ pivots, b v = a v) ∧ Coloring edges b) ↔
      Coloring (untouched edges pivots) a ∧ Projects edges pivots a := by
  constructor
  · rintro ⟨b,same,model⟩
    refine ⟨?_,⟨b,same,fun e he => model e (Finset.mem_filter.mp he).1⟩⟩
    intro e he
    obtain ⟨original,off⟩ := Finset.mem_filter.mp he
    apply NAE.mixed_transfer (model e original)
    exact fun v hv => (same v (fun hit => off ⟨v,Finset.mem_inter.mpr ⟨hv,hit⟩⟩)).symm
  · rintro ⟨retained,b,same,localModel⟩
    refine ⟨b,same,?_⟩
    intro e he
    by_cases hit : (e ∩ pivots).Nonempty
    · exact localModel e (Finset.mem_filter.mpr ⟨he,hit⟩)
    · apply NAE.mixed_transfer (retained e (Finset.mem_filter.mpr ⟨he,hit⟩))
      exact fun v hv => same v (fun used => hit ⟨v,Finset.mem_inter.mpr ⟨hv,used⟩⟩)

abbrev PairScope := Nat × Nat
abbrev PairFactor := List PairScope

def readScope (a : Assignment) (p : PairScope) : PairBits := (a p.1,a p.2)

def factorAccepts (f : PairFactor) (a : Assignment) : Bool := !hasConflict (f.map (readScope a))

def CoversPivot (edges : Hypergraph) (x : Nat) (f : PairFactor) : Prop :=
  (∀ p ∈ f, p.1 ≠ x ∧ p.2 ≠ x) ∧
    ∀ e : Finset Nat, e ∈ edges ∧ x ∈ e ↔ ∃ p ∈ f, e = {x,p.1,p.2}

theorem factor_exact {edges : Hypergraph} {x : Nat} {f : PairFactor} (rep : CoversPivot edges x f)
    (a : Assignment) : factorAccepts f a = true ↔ Projects edges {x} a := by
  let first (i : Fin f.length) := (f[i.val]).1
  let second (i : Fin f.length) := (f[i.val]).2
  have off (i : Fin f.length) : first i ≠ x ∧ second i ≠ x := rep.1 _ (List.getElem_mem _)
  have covers (e : Finset Nat) : e ∈ edges ∧ x ∈ e ↔ ∃ i, e = {x,first i,second i} := by
    rw [rep.2 e]
    constructor
    · rintro ⟨p,hp,eq⟩
      obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨i,hi⟩,by simpa only [first,second,read] using eq⟩
    · rintro ⟨i,eq⟩
      exact ⟨f[i.val],List.getElem_mem _,eq⟩
  rw [projects_singleton_pairWord edges x a first second off covers]
  have listed : List.ofFn (fun i => (a (first i),a (second i))) = f.map (readScope a) := by
    apply List.ext_getElem
    · simp
    · intro i left right
      simp [first,second,readScope]
  simp only [factorAccepts,← listed,Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr (conflict_ofFn (word := fun i : Fin f.length => (a (first i),a (second i))))

theorem exists_pair_factor {edges : Hypergraph} (uniform : ThreeUniform edges) (x : Nat) :
    ∃ f : PairFactor, CoversPivot edges x f := by
  let near := (edges.filter fun e => x ∈ e).toList
  have used {e : Finset Nat} (he : e ∈ near) : e ∈ edges ∧ x ∈ e :=
    Finset.mem_filter.mp (Finset.mem_toList.mp he)
  have chooseEnds (e : {q // q ∈ near}) :
      ∃ p : PairScope, p.1 ≠ x ∧ p.2 ≠ x ∧ e.val = {x,p.1,p.2} := by
    have live := used e.property
    have count := Finset.card_erase_of_mem live.2
    rw [uniform _ live.1] at count
    obtain ⟨u,v,_,ends⟩ := Finset.card_eq_two.mp count
    have hu : u ∈ e.val.erase x := by rw [ends]; simp
    have hv : v ∈ e.val.erase x := by rw [ends]; simp
    refine ⟨(u,v),(Finset.mem_erase.mp hu).1,(Finset.mem_erase.mp hv).1,?_⟩
    exact (Finset.insert_erase live.2).symm.trans (congrArg (insert x) ends)
  choose pair proof using chooseEnds
  refine ⟨near.attach.map pair,⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(proof e).1,(proof e).2.1⟩
  · intro e
    constructor
    · intro live
      let item : {q // q ∈ near} := ⟨e,Finset.mem_toList.mpr (Finset.mem_filter.mpr live)⟩
      exact ⟨pair item,List.mem_map_of_mem (by simp), (proof item).2.2⟩
    · rintro ⟨p,hp,eq⟩
      obtain ⟨item,_,rfl⟩ := List.mem_map.mp hp
      rw [← (proof item).2.2] at eq
      rw [eq]
      exact used item.property

theorem full_factor_projection {edges : Hypergraph} {pivots : Finset Nat} (sep : Separated edges pivots)
    (f : ↥pivots → PairFactor) (rep : ∀ x, CoversPivot edges x.val (f x)) (a : Assignment) :
    (∃ b : Assignment, (∀ v ∉ pivots, b v = a v) ∧ Coloring edges b) ↔
      Coloring (untouched edges pivots) a ∧ ∀ x : ↥pivots, factorAccepts (f x) a = true := by
  rw [full_projection_iff,projects_separated_iff sep]
  exact and_congr_right fun _ => ⟨fun yes x => (factor_exact (rep x) a).mpr (yes x.val x.property),
    fun yes x hx => (factor_exact (rep ⟨x,hx⟩) a).mp (yes ⟨x,hx⟩)⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.exists_pair_factor
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.full_factor_projection
