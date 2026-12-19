import ResidualHornPairAllDepthBarrier
import ResidualTwoTerminalNAEBarrier

namespace CanonicalResidual.NAE

open Cslib.Logic.PL

private theorem constant_on_removed {edges : Hypergraph} {e : Finset Nat}
    (bad : ¬ ∃ a, Coloring edges a) {a : Nat → Bool} (coloring : Coloring (edges.erase e) a)
    {u v : Nat} (hu : u ∈ e) (hv : v ∈ e) : a u = a v := by
  have no : ¬ Mixed e a := by
    intro yes
    apply bad
    refine ⟨a,fun q hq => ?_⟩
    by_cases same : q = e
    · exact same.symm ▸ yes
    · exact coloring q (Finset.mem_erase.mpr ⟨same,hq⟩)
  cases one : a u <;> cases two : a v
  · rfl
  · exact (no ⟨v,hv,u,hu,two,one⟩).elim
  · exact (no ⟨u,hu,v,hv,one,two⟩).elim
  · rfl

private theorem still_occurs {edges : Hypergraph} {e : Finset Nat} {v : Nat} (he : e ∈ edges)
    (hv : v ∈ e) (many : (edges.filter fun q => v ∈ q).card ≠ 1) :
    v ∈ (encode (edges.erase e)).vars := by
  have other : ∃ q ∈ edges.erase e, v ∈ q := by
    by_contra no
    have one : (edges.filter fun q => v ∈ q) = {e} := by
      ext q
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hq,comes⟩
        by_contra apart
        exact no ⟨q,Finset.mem_erase.mpr ⟨apart,hq⟩,comes⟩
      · rintro rfl
        exact ⟨he,hv⟩
    exact many (by rw [one,Finset.card_singleton])
  obtain ⟨q,hq,seen⟩ := other
  exact CNF.mem_vars.mpr ⟨row q true,mem_encode.mpr ⟨q,hq,true,rfl⟩,
    true,mem_row.mpr ⟨seen,rfl⟩⟩

private theorem flip_coloring {edges : Hypergraph} {a : Nat → Bool} (coloring : Coloring edges a) :
    Coloring edges (fun v => !a v) := by
  intro e he
  obtain ⟨x,hx,y,hy,on,off⟩ := coloring e he
  exact ⟨y,hy,x,hx,by simp [off],by simp [on]⟩

theorem removed_ports_models {edges : Hypergraph} {e : Finset Nat} {u v : Nat}
    (bad : ¬ ∃ a, Coloring edges a) (proper : ∃ a, Coloring (edges.erase e) a)
    (hu : u ∈ e) (hv : v ∈ e) (s t : Bool) :
    (∃ a, Coloring (edges.erase e) a ∧ a u = s ∧ a v = t) ↔ s = t := by
  constructor
  · rintro ⟨a,colors,first,second⟩
    exact first.symm.trans ((constant_on_removed bad colors hu hv).trans second)
  · intro same
    subst t
    obtain ⟨a,colors⟩ := proper
    have agrees := constant_on_removed bad colors hu hv
    by_cases matchBit : a u = s
    · exact ⟨a,colors,matchBit,agrees.symm.trans matchBit⟩
    · have opposite : (!a u) = s := by cases b : a u <;> cases s <;> simp_all
      exact ⟨(fun x => !a x),flip_coloring colors,opposite,
        (congrArg Bool.not agrees.symm).trans opposite⟩

theorem sat_fixed_forced_of_expansion {edges : Hypergraph} (cap : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (cap+2)) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ (f : CNF Nat) (u v : Nat),
      u < v ∧ u ∈ f.vars ∧ v ∈ f.vars ∧ (∀ r ∈ f, r.length = 3) ∧
      (∀ a : Nat → Bool, f.eval a = true → a u = a v) ∧
      (∀ bit : Bool, ∃ a : Nat → Bool, f.eval a = true ∧ a u = bit ∧ a v = bit) ∧
      ∀ d ≤ cap, HornPair.evidenceAt d f = [] ∧ HornPair.runWith (HornPair.evidenceAt d) f = f := by
  obtain ⟨core,sub,impossible,minimal⟩ := minimal_noncolorable_subgraph edges bad
  have coreSize : ThreeUniform core := fun q hq => size q (sub hq)
  have live : core.Nonempty := by
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    exact impossible ⟨fun _ => false,by simp [empty,Coloring]⟩
  obtain ⟨e,he⟩ := live
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by rw [coreSize e he]; decide)
  have ordered : ∃ u ∈ e, ∃ v ∈ e, u < v := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨x,hx,y,hy,lt⟩
    · exact ⟨y,hy,x,hx,gt⟩
  obtain ⟨u,hu,v,hv,lt⟩ := ordered
  let rest := core.erase e
  have restSub : rest ⊆ edges := (Finset.erase_subset e core).trans sub
  have restSize : ThreeUniform rest := fun q hq => size q (restSub hq)
  have restExpand : LargeUnions rest (cap+2) :=
    fun t incl nonempty howMany => expand t (incl.trans restSub) nonempty howMany
  have forced (a : Nat → Bool) (model : (encode rest).eval a = true) : a u = a v :=
    constant_on_removed impossible (eval_encode.mp model) hu hv
  have uLives : u ∈ (encode rest).vars :=
    still_occurs he hu (no_leaf_of_minimal_noncolorable core coreSize impossible minimal he hu)
  have vLives : v ∈ (encode rest).vars :=
    still_occurs he hv (no_leaf_of_minimal_noncolorable core coreSize impossible minimal he hv)
  refine ⟨encode rest,u,v,lt,uLives,vLives,fun r hr => (uniform_encode rest restSize r hr).1,
    forced,?_,fun d allowed => (wider_cap_declines cap restSize restExpand d allowed).2⟩
  intro bit
  obtain ⟨a,colors,first,second⟩ :=
    (removed_ports_models impossible (minimal e he) hu hv bit bit).mpr rfl
  exact ⟨a,eval_encode.mpr colors,first,second⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.sat_fixed_forced_of_expansion
#print axioms CanonicalResidual.NAE.removed_ports_models
