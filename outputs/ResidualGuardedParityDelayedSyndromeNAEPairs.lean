import ResidualGuardedParityDelayedSyndromeNAEUnaries
import ResidualNAEAnchoredSpan

/-! An anchored slice survives every bounded affine round under two pins. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Coloring)
open MaskedCycle (splice_guard splice_clusters splice_mix)

private theorem guard_retains_region (k : Nat) (G : Equations) (fs : Body)
    (restrict : Assignment → Assignment) (R : Assignment → Prop)
    (base : ∀ a, R a → G.Holds (restrict a))
    (localRedundant : ∀ cs : Body, cs.length = k → cs ⊆ fs → ∀ e : Eqn,
      (∀ a, R a → Holds cs (restrict a) → e.Holds (restrict a)) → ∀ a, R a → e.Holds (restrict a))
    (a : Assignment) (inside : R a) : (Learning.guard k G fs).Holds (restrict a) := by
  intro e he
  rcases List.mem_append.mp he with old | new
  · exact base a inside e old
  have every (i : Nat) (x : Assignment) (hx : R x) :
      ((Learning.advance k G fs (Learning.pool G fs))^[i] []).Holds (restrict x) := by
    induction i generalizing x with
    | zero => simp [AffineSystem.Holds]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2 with known | learned
      · exact ih x hx r (List.contains_iff_mem.mp known)
      · obtain ⟨cs,len,sub,entails⟩ := (Learning.learns_exact ..).mp learned
        exact localRedundant cs len sub r (fun y hy cy => entails _ (by
          simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro (base y hy) (ih y hy)) cy) x hx
  rw [Learning.close_eq_iterate] at new
  exact every _ a inside e new

theorem nae_paired_denies_exact {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges (k+1)) (positive : 0 < k) (u v : Nat) (bu bv : Bool) :
    let pack := encode (NAE.encode edges)
    Paired.denies k pack.1 pack.2 (pin (u,bu)) (pin (v,bv)) = true ↔
      ¬ ∃ w : Assignment, AffineSystem.Holds (pin (u,bu)::pin (v,bv)::pack.1) w := by
  classical
  let f := NAE.encode edges
  let pack := encode f
  let H : Equations := pin (u,bu)::pin (v,bv)::pack.1
  change Paired.denies k pack.1 pack.2 (pin (u,bu)) (pin (v,bv)) = true ↔ ¬ ∃ w, H.Holds w
  constructor
  · intro denied feasible
    obtain ⟨wanted,initial⟩ := feasible
    have initialParts : (pin (u,bu)).Holds wanted ∧ (pin (v,bv)).Holds wanted ∧ pack.1.Holds wanted := by
      simpa only [H,AffineSystem.Holds,List.forall_mem_cons] using initial
    obtain ⟨p,pKeeps⟩ := encoded_source_pin f wanted initialParts.2.2 u
    obtain ⟨q,qKeeps⟩ := encoded_source_pin f wanted initialParts.2.2 v
    let fixed : Finset Nat := {p,q}
    have few : fixed.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    let ref := wanted ∘ master
    obtain ⟨seed,seedPins,seedColors⟩ :=
      NAE.exists_anchored_assignment uniform expand (by omega) fixed few ref
    let anchors := NAE.anchoredEdges edges fixed seed
    have inOriginal : anchors ⊆ edges := Finset.filter_subset _ _
    have anchorCount : anchors.card ≤ 1 := NAE.anchored_le_one uniform expand (by omega) fixed few seed
    let R : Assignment → Prop := fun a =>
      NAE.Agrees fixed seed a ∧ ∀ e ∈ anchors, NAE.Mixed e a
    let encoded : Assignment → Assignment := MaskedCycle.splice f wanted
    have starts (a : Assignment) (legal : R a) : H.Holds (encoded a) := by
      have keepP : a p = ref p := (legal.1 p (by simp [fixed])).trans (seedPins p (by simp [fixed]))
      have keepQ : a q = ref q := (legal.1 q (by simp [fixed])).trans (seedPins q (by simp [fixed]))
      have first : (pin (u,bu)).Holds (encoded a) :=
        (AffineClauseVolume.pin_holds ..).mpr
          ((pKeeps a keepP).trans ((AffineClauseVolume.pin_holds ..).mp initialParts.1))
      have second : (pin (v,bv)).Holds (encoded a) :=
        (AffineClauseVolume.pin_holds ..).mpr
          ((qKeeps a keepQ).trans ((AffineClauseVolume.pin_holds ..).mp initialParts.2.1))
      simpa only [H,AffineSystem.Holds,List.forall_mem_cons] using
        And.intro first ⟨second,splice_guard f wanted a⟩
    have redundant (cs : Body) (len : cs.length = k) (sub : cs ⊆ pack.2) (e : Eqn)
        (learn : ∀ a, R a → Holds cs (encoded a) → e.Holds (encoded a))
        (target : Assignment) (legal : R target) : e.Holds (encoded target) := by
      obtain ⟨todo,sourceClauses,clauseCount,lifts⟩ := cluster_subformula f cs sub
      obtain ⟨chosen,chosenSub,chosenCount,models⟩ := nae_local_edges sourceClauses
      let patch := chosen ∪ anchors
      have patchSub : patch ⊆ edges := Finset.union_subset chosenSub inOriginal
      have patchCap : patch.card ≤ k+1 := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (chosenCount.trans (clauseCount.trans len.le)) anchorCount)
      let P : Assignment → Prop := fun a => AffineSystem.Holds [e] (encoded a)
      have closed (a b c : Assignment) (A : P a) (B : P b) (C : P c) :
          P (fun x => a x + b x + c x) := by
        have together := AffineWidthTwo.mix3 A B C
        change AffineSystem.Holds [e] (MaskedCycle.mix (encoded a) (encoded b) (encoded c)) at together
        rwa [splice_mix] at together
      have stable : NAE.anchoredEdges edges fixed seed = NAE.anchoredEdges edges fixed target :=
        NAE.anchoredEdges_congr legal.1
      have consistent (g : Finset Nat) (hg : g ∈ NAE.anchoredEdges patch fixed target) : NAE.Mixed g target := by
        apply legal.2 g
        change g ∈ NAE.anchoredEdges edges fixed seed
        rw [stable]
        exact NAE.anchoredEdges_mono patchSub hg
      have establishes (a : Assignment) (agrees : NAE.Agrees fixed target a) (color : Coloring patch a) :
          P a := by
        have inR : R a := ⟨fun x hx => (agrees x hx).trans (legal.1 x hx),
          fun g hg => color g (Finset.mem_union_right _ hg)⟩
        have model : Holds cs (encoded a) := splice_clusters f wanted a sub
          (lifts a (models a (fun g hg => color g (Finset.mem_union_left _ hg))))
        intro row used
        obtain rfl := List.mem_singleton.mp used
        exact learn a inR model
      have sat := NAE.spans_anchored_slice (fun g hg => uniform g (patchSub hg))
        (fun t ht live cap => expand t (ht.trans patchSub) live (cap.trans patchCap)) fixed target few
        consistent closed establishes
      exact sat e List.mem_cons_self
    have seedLegal : R seed := ⟨fun _ _ => rfl,seedColors⟩
    exact (Paired.denies_exact ..).mp denied
      ⟨encoded seed,guard_retains_region k H pack.2 encoded R starts redundant seed seedLegal⟩
  · intro impossible
    apply (Paired.denies_exact ..).mpr
    rintro ⟨a,learned⟩
    exact impossible ⟨a,fun e he => learned e (List.mem_append_left _ he)⟩

theorem nae_paired_guard_exact {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges (k+1)) (positive : 0 < k) (a : Assignment) :
    let pack := encode (NAE.encode edges)
    (Paired.guard k pack.1 pack.2).Holds a ↔ pack.1.Holds a := by
  let pack := encode (NAE.encode edges)
  change (Paired.guard k pack.1 pack.2).Holds a ↔ pack.1.Holds a
  constructor
  · exact fun h e he => h e (List.mem_append_left _ he)
  · intro base e he
    rcases List.mem_append.mp he with old | fresh
    · exact base e old
    obtain ⟨⟨⟨u,v⟩,b⟩,member,rfl⟩ := List.mem_map.mp fresh
    have hits := Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2
    apply (Paired.equation_exact ..).mpr
    by_contra wrong
    have violates : (a u = false ∧ a v = !b) ∨ (a u = true ∧ a v = b) := by
      cases au : a u <;> cases av : a v <;> cases b <;> simp_all
    rcases violates with ⟨left,right⟩ | ⟨left,right⟩
    · apply (nae_paired_denies_exact uniform expand positive u v false (!b)).mp hits.1
      refine ⟨a,?_⟩
      simpa only [AffineSystem.Holds,List.forall_mem_cons] using
        And.intro ((AffineClauseVolume.pin_holds a (u,false)).mpr left)
          (And.intro ((AffineClauseVolume.pin_holds a (v,!b)).mpr right) base)
    · apply (nae_paired_denies_exact uniform expand positive u v true b).mp hits.2
      refine ⟨a,?_⟩
      simpa only [AffineSystem.Holds,List.forall_mem_cons] using
        And.intro ((AffineClauseVolume.pin_holds a (u,true)).mpr left)
          (And.intro ((AffineClauseVolume.pin_holds a (v,b)).mpr right) base)

theorem nae_paired_probe_none {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges (k+1)) (positive : 0 < k) (bad : ¬ ∃ a, Coloring edges a) :
    Paired.probe k (encode (NAE.encode edges)).1 (encode (NAE.encode edges)).2 = none := by
  unfold Paired.probe
  exact nae_target_none uniform expand (by omega) bad _ (nae_paired_guard_exact uniform expand positive)

theorem nae_input_fallback {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges 4) (bad : ¬ ∃ a, Coloring edges a) :
    let f := NAE.encode edges
    inputProbe (prepared f) = none ∧ decideThree f = acceptsComponentRows (encode f).1 (encode f).2 := by
  let f := NAE.encode edges
  have unary := nae_unary_entry_none uniform
    (fun t ht live cap => expand t ht live (cap.trans (by decide))) bad
  have paired := nae_paired_probe_none (k := 3) uniform expand (by decide) bad
  have ready : prepared f = encode f := nae_prepared uniform
  have unknown : inputProbe (prepared f) = none := by
    unfold inputProbe
    rw [unary]
    rwa [ready]
  refine ⟨unknown,?_⟩
  change (match inputProbe (prepared f) with
    | some bit => bit
    | none => acceptsComponentRows (prepared f).1 (prepared f).2) =
      acceptsComponentRows (encode f).1 (encode f).2
  rw [unknown,ready]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_paired_denies_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_input_fallback
