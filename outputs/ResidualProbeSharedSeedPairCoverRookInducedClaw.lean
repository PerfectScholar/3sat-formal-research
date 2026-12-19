import ResidualProbeSharedSeedPairCoverRookNestedCut

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookInducedClaw

open DoubleCover.Tie.FixedPoint (Adjoins)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup_aliases representative representative_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk)

def edges (c : Nat) : Edges := [(c,c+1),(c,c+2),(c,c+3)]
def names (c : Nat) : List Nat := [c,c+1,c+2,c+3]

theorem mem_names {c x : Nat} : x ∈ names c ↔ c ≤ x ∧ x < c+4 := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem edge_names {c : Nat} {e : Nat × Nat} (h : e ∈ edges c) :
    e.1 ∈ names c ∧ e.2 ∈ names c := by
  simp [edges] at h
  rcases h with rfl | rfl | rfl <;> simp [names]

structure Occurs (g : Edges) (c : Nat) : Prop where
  spokes : edges c ⊆ g
  siblings : ∀ x ∈ names c, ∀ y ∈ names c, c < x → c < y → x ≠ y → ¬ Adjoins g x y

theorem no_layout {g : Edges} {c : Nat} (claw : Occurs g c) (cs : RookLayout.Layout) :
    ¬ RookLayout.FitsLayout g cs := by
  rintro ⟨unique,_,forward,back⟩
  obtain ⟨z,hz,a,ha,ez,ea,za⟩ := forward (c,c+1) (claw.spokes (by simp [edges]))
  obtain ⟨y,hy,b,hb,ey,eb,yb⟩ := forward (c,c+2) (claw.spokes (by simp [edges]))
  obtain ⟨x,hx,d,hd,ex,ed,xd⟩ := forward (c,c+3) (claw.spokes (by simp [edges]))
  have yz := List.inj_on_of_nodup_map unique hy hz (ey.trans ez.symm)
  have xz := List.inj_on_of_nodup_map unique hx hz (ex.trans ez.symm)
  subst y
  subst x
  have apart {l r : RookLayout.Cell} (hl : l ∈ cs) (hr : r ∈ cs)
      (lName : l.1 ∈ names c) (rName : r.1 ∈ names c)
      (lAbove : c < l.1) (rAbove : c < r.1) (diff : l.1 ≠ r.1) :
      ¬ (l.2.1 = r.2.1 ∨ l.2.2 = r.2.2) := by
    intro linked
    exact claw.siblings _ lName _ rName lAbove rAbove diff
      (back l hl r hr (RookLayout.conflict_iff.mpr ⟨diff,linked⟩))
  have aLive : a.1 ∈ names c := by rw [ea]; simp [names]
  have bLive : b.1 ∈ names c := by rw [eb]; simp [names]
  have dLive : d.1 ∈ names c := by rw [ed]; simp [names]
  have ab := apart ha hb aLive bLive (by omega) (by omega) (by omega)
  have ad := apart ha hd aLive dLive (by omega) (by omega) (by omega)
  have bd := apart hb hd bLive dLive (by omega) (by omega) (by omega)
  rcases (RookLayout.conflict_iff.mp za).2 with ar | ac <;>
    rcases (RookLayout.conflict_iff.mp yb).2 with br | bc <;>
    rcases (RookLayout.conflict_iff.mp xd).2 with dr | dc
  all_goals first
    | exact ab (.inl (ar.symm.trans br))
    | exact ab (.inr (ac.symm.trans bc))
    | exact ad (.inl (ar.symm.trans dr))
    | exact ad (.inr (ac.symm.trans dc))
    | exact bd (.inl (br.symm.trans dr))
    | exact bd (.inr (bc.symm.trans dc))

theorem occurs_self (c : Nat) : Occurs (edges c) c := by
  refine ⟨fun _ hit => hit,?_⟩
  intro x _ y _ hx hy _ hit
  simp [Adjoins,edges] at hit
  omega

theorem Occurs.drop {g : Edges} {cut : List Nat} {c : Nat}
    (h : Occurs g c) (away : ∀ x ∈ names c, x ∉ cut) : Occurs (Pivot.drop g cut) c := by
  constructor
  · intro e he
    have ends := edge_names he
    exact Pivot.drop_iff.mpr ⟨h.spokes he,away _ ends.1,away _ ends.2⟩
  · intro x hx y hy xAbove yAbove distinct linked
    exact h.siblings x hx y hy xAbove yAbove distinct (linked.imp
      (fun t => (Pivot.drop_iff.mp t).1) (fun t => (Pivot.drop_iff.mp t).1))

theorem cut_misses_arm {g : Edges} {cut : List Nat} {a b : Nat}
    (good : RookCliqueCut.clique g cut = true)
    (apart : ∀ x ∈ names a, ∀ y ∈ names b, x ≠ y ∧ ¬ Adjoins g x y) :
    (∀ x ∈ names a, x ∉ cut) ∨ (∀ y ∈ names b, y ∉ cut) := by
  by_cases hit : ∃ x ∈ names a, x ∈ cut
  · obtain ⟨x,hx,used⟩ := hit
    apply Or.inr
    intro y hy there
    exact (apart x hx y hy).2 (RookCliqueCut.clique_exact.mp good x used y there (apart x hx y hy).1)
  · exact .inl (fun x hx used => hit ⟨x,hx,used⟩)

theorem compile_one_none {g : Edges} {a b : Nat}
    (left : Occurs g a) (right : Occurs g b)
    (apart : ∀ x ∈ names a, ∀ y ∈ names b, x ≠ y ∧ ¬ Adjoins g x y) :
    RookNestedCut.compileOne g = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro cut _
  unfold RookNestedCut.offer
  split
  next allowed =>
    cases ready : RookCliqueCut.prepare (Pivot.drop g cut) with
    | none => rfl
    | some cs =>
      exfalso
      have fitting := RookCliqueCut.prepare_exact ready
      rcases cut_misses_arm allowed apart with miss | miss
      · exact no_layout (left.drop miss) _ fitting
      · exact no_layout (right.drop miss) _ fitting
  next => rfl

theorem split_one {g : Edges} {seed : Nat} (live : seed ∈ vertices g)
    (connected : ∀ x ∈ vertices g, Walk g seed x) : Components.split g = [g] := by
  let key := representative g seed
  have aliasesKeys (x : Nat) (hx : x ∈ vertices g) : representative g x = key :=
    ((representative_exact ..).mpr (connected x hx)).symm
  have every : ∀ v ∈ Components.keys (aliases g), v = key := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hv)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact (lookup_aliases g x).symm.trans (aliasesKeys x hx)
  have row : (seed,key) ∈ aliases g := by
    unfold aliases
    exact List.mem_map.mpr ⟨seed,live,Prod.ext rfl (lookup_aliases g seed).symm⟩
  have listed : key ∈ Components.keys (aliases g) :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨(seed,key),row,rfl⟩)
  have only : Components.keys (aliases g) = [key] := by
    cases eq : Components.keys (aliases g) with
    | nil => simp [eq] at listed
    | cons k tail =>
      have lead := every k (eq.symm ▸ List.mem_cons_self ..)
      have unique : (k::tail).Nodup := eq ▸ List.nodup_dedup _
      have empty : tail = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        (List.nodup_cons.mp unique).1
          ((every x (eq.symm ▸ List.mem_cons_of_mem _ hx)).trans lead.symm ▸ hx)
      rw [lead,empty]
  have block : Components.block g (aliases g) key = g := by
    apply List.filter_eq_self.mpr
    intro e he
    change (representative g e.1 == key) = true
    exact beq_iff_eq.mpr (aliasesKeys _ (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
  simp [Components.split,Components.splitWith,only,block]

theorem compile_none {g : Edges} {a b : Nat} (one : Components.split g = [g])
    (left : Occurs g a) (right : Occurs g b)
    (apart : ∀ x ∈ names a, ∀ y ∈ names b, x ≠ y ∧ ¬ Adjoins g x y) :
    RookNestedCut.compile g = none := by
  simp [RookNestedCut.compile,one,compile_one_none left right apart,RookNestedCut.pack]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookInducedClaw
