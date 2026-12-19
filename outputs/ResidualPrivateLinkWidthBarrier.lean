
import ResidualPrivateLinkComponents
import ResidualScopeGuardStarTriangleFree
import ResidualCoveredPivotLinear

/-! A deficient private-link component in a triangle-free linear 3-CNF exposes at
least four variables. The obstruction uses the two clauses at leaves and their
nearest neighbours, rather than a list of possible assignments. -/
namespace CanonicalResidual.PrivateLinkComponents.WidthBarrier

open Cslib.Logic.PL Finset
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)
open scoped BigOperators

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

structure Model (f : CNF Nat) (ends : Ends V E) (names : E ↪ Nat) (rows : V → Clause Nat) : Prop where
  linear : HornPair.LinearThree f
  triangleFree : NoTriangle f
  listed : ∀ v, rows v ∈ f
  fits : Fits ends names rows
  connected : Connected ends
  noLoop : ∀ e, ends e false ≠ ends e true

def degree (ends : Ends V E) (v : V) : Nat := (incidentEdges ends {v}).card

noncomputable def fringe (names : E ↪ Nat) (rows : V → Clause Nat) (v : V) : Finset Nat :=
  open Classical in (support (rows v)).filter fun n => n ∉ Set.range names

noncomputable def boundary (names : E ↪ Nat) (rows : V → Clause Nat) : Finset Nat :=
  univ.biUnion (fringe names rows)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem fringe_iff {names : E ↪ Nat} {rows : V → Clause Nat} {v : V} {n : Nat} :
    n ∈ fringe names rows v ↔ n ∈ support (rows v) ∧ n ∉ Set.range names := by
  classical
  simp [fringe]

omit [DecidableEq V] [DecidableEq E] in
private theorem fringe_subset (names : E ↪ Nat) (rows : V → Clause Nat) (v : V) :
    fringe names rows v ⊆ boundary names rows :=
  fun _ h => mem_biUnion.mpr ⟨v,mem_univ _,h⟩

omit [Fintype V] [DecidableEq E] in
private theorem degree_edge_iff {ends : Ends V E} {e : E} {v : V} :
    e ∈ incidentEdges ends {v} ↔ ∃ b, ends e b = v := by
  simp only [mem_incidentEdges,mem_singleton]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem internal_name {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat} {rows : V → Clause Nat}
    (cfg : Model f ends names rows) {e : E} {b : Bool} :
    names e ∈ support (rows (ends e b)) :=
  support_mem.mpr ⟨(names e,b),(cfg.fits _ e b).mpr rfl,rfl⟩

omit [DecidableEq E] in
private theorem degree_fringe {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat} {rows : V → Clause Nat}
    (cfg : Model f ends names rows) (v : V) :
    degree ends v + (fringe names rows v).card = 3 := by
  classical
  have eq : (incidentEdges ends {v}).map names =
      (support (rows v)).filter (fun n => n ∈ Set.range names) := by
    ext n
    constructor
    · intro h
      obtain ⟨e,used,rfl⟩ := mem_map.mp h
      obtain ⟨b,atV⟩ := degree_edge_iff.mp used
      exact mem_filter.mpr ⟨atV ▸ internal_name cfg (e := e) (b := b),⟨e,rfl⟩⟩
    · intro h
      obtain ⟨inside,e,rfl⟩ := mem_filter.mp h
      obtain ⟨⟨n,b⟩,hit,eq⟩ := support_mem.mp inside
      change n = names e at eq
      subst n
      exact mem_map.mpr ⟨e,degree_edge_iff.mpr ⟨b,(cfg.fits _ e b).mp hit⟩,rfl⟩
  rw [degree,← card_map names,eq,fringe,card_filter_add_card_filter_not]
  exact (cfg.linear.1 _ (cfg.listed v)).2

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem other_ne {ends : Ends V E} (noLoop : ∀ e, ends e false ≠ ends e true) (e : E) (b : Bool) :
    ends e b ≠ ends e (!b) := by
  cases b
  · exact noLoop e
  · exact (noLoop e).symm

omit [DecidableEq E] in
private theorem nonzero_degree {ends : Ends V E} (conn : Connected ends) (many : 2 ≤ Fintype.card V)
    (v : V) : 1 ≤ degree ends v := by
  have proper : ({v} : Finset V) ≠ univ := by
    intro h
    have eq := congrArg Finset.card h
    rw [card_singleton,card_univ] at eq
    omega
  obtain ⟨e,b,atV,_⟩ := conn {v} (singleton_nonempty v) proper
  exact card_pos.mpr ⟨e,mem_incidentEdges.mpr ⟨b,atV⟩⟩

omit [DecidableEq E] in
private theorem rows_injective {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat} {rows : V → Clause Nat}
    (cfg : Model f ends names rows) (many : 2 ≤ Fintype.card V) : Function.Injective rows := by
  intro v w same
  obtain ⟨e,here⟩ := card_pos.mp (nonzero_degree cfg.connected many v)
  obtain ⟨b,whereAt⟩ := degree_edge_iff.mp here
  have inV := (cfg.fits v e b).mpr whereAt
  have inW := (cfg.fits w e b).mp (same ▸ inV)
  exact whereAt.symm.trans inW

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem shared_eq {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat} {rows : V → Clause Nat}
    (cfg : Model f ends names rows) (inj : Function.Injective rows)
    {u v : V} (apart : u ≠ v) {x y : Nat}
    (hx : x ∈ support (rows u) ∩ support (rows v)) (hy : y ∈ support (rows u) ∩ support (rows v)) :
    x = y :=
  card_le_one.mp (cfg.linear.2 _ (cfg.listed u) _ (cfg.listed v) (inj.ne apart)) x hx y hy

omit [DecidableEq E] in
private theorem degree_sum (ends : Ends V E) (noLoop : ∀ e, ends e false ≠ ends e true) :
    ∑ v : V, degree ends v = 2 * Fintype.card E := by
  classical
  have row (v : V) : degree ends v =
      ∑ e : E, if ends e false = v ∨ ends e true = v then 1 else 0 := by
    unfold degree incidentEdges
    rw [card_eq_sum_ones, sum_filter]
    simp only [mem_singleton]
  simp_rw [row]
  rw [sum_comm]
  have each (e : E) : (∑ v : V, if ends e false = v ∨ ends e true = v then 1 else 0) = 2 := by
    rw [← sum_filter]
    have atEnds : (univ.filter (fun v : V => ends e false = v ∨ ends e true = v)) =
        {ends e false, ends e true} := by
      ext v
      simp [eq_comm]
    rw [atEnds,← card_eq_sum_ones,card_pair (noLoop e)]
  simp [each,Nat.mul_comm]

private def leaves (ends : Ends V E) : Finset V := univ.filter fun v => degree ends v = 1

omit [DecidableEq E] in
private theorem sum_degree_and_leaves (ends : Ends V E) (noLoop : ∀ e, ends e false ≠ ends e true) :
    (∑ v : V, (degree ends v + if degree ends v = 1 then 1 else 0)) =
      2 * Fintype.card E + (leaves ends).card := by
  rw [sum_add_distrib,degree_sum ends noLoop,← sum_filter,← card_eq_sum_ones]
  rfl

omit [DecidableEq E] in
private theorem no_three_leaves_of_small {f : CNF Nat} {ends : Ends V E}
    {names : E ↪ Nat} {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (inj : Function.Injective rows) (small : (boundary names rows).card ≤ 3)
    {r s t : V} (dr : degree ends r = 1) (ds : degree ends s = 1) (dt : degree ends t = 1)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) : False := by
  let a := fringe names rows r
  let b := fringe names rows s
  let c := fringe names rows t
  have ca : a.card = 2 := by have h := degree_fringe cfg r; change degree ends r + a.card = 3 at h; omega
  have cb : b.card = 2 := by have h := degree_fringe cfg s; change degree ends s + b.card = 3 at h; omega
  have cc : c.card = 2 := by have h := degree_fringe cfg t; change degree ends t + c.card = 3 at h; omega
  have U {i j : V} (h : i ≠ j) {x y : Nat}
      (hx : x ∈ fringe names rows i ∩ fringe names rows j)
      (hy : y ∈ fringe names rows i ∩ fringe names rows j) : x = y := by
    obtain ⟨xi,xj⟩ := mem_inter.mp hx
    obtain ⟨yi,yj⟩ := mem_inter.mp hy
    exact shared_eq cfg inj h (mem_inter.mpr ⟨(fringe_iff.mp xi).1,(fringe_iff.mp xj).1⟩)
      (mem_inter.mpr ⟨(fringe_iff.mp yi).1,(fringe_iff.mp yj).1⟩)
  have common (i j : V) (hi : (fringe names rows i).card = 2) (hj : (fringe names rows j).card = 2) :
      (fringe names rows i ∩ fringe names rows j).Nonempty := by
    apply card_pos.mp
    have cap := (card_le_card (union_subset (fringe_subset names rows i) (fringe_subset names rows j))).trans small
    have exactCount := card_union_add_card_inter (fringe names rows i) (fringe names rows j)
    omega
  obtain ⟨x,hx⟩ := common r s ca cb
  obtain ⟨y,hy⟩ := common s t cb cc
  obtain ⟨z,hz⟩ := common t r cc ca
  have noAll (q : Nat) (hr : q ∈ a) (hs : q ∈ b) (ht : q ∈ c) : False := by
    have oneLeft : (a.erase q).card = 1 := card_erase_of_mem hr |>.trans (by rw [ca])
    have oneMid : (b.erase q).card = 1 := card_erase_of_mem hs |>.trans (by rw [cb])
    have oneRight : (c.erase q).card = 1 := card_erase_of_mem ht |>.trans (by rw [cc])
    obtain ⟨i,xi⟩ := card_pos.mp (by rw [oneLeft]; decide)
    obtain ⟨j,xj⟩ := card_pos.mp (by rw [oneMid]; decide)
    obtain ⟨k,xk⟩ := card_pos.mp (by rw [oneRight]; decide)
    obtain ⟨iq,ia⟩ := mem_erase.mp xi
    obtain ⟨jq,jb⟩ := mem_erase.mp xj
    obtain ⟨kq,kc⟩ := mem_erase.mp xk
    have ij : i ≠ j := fun eq => iq (U rs (mem_inter.mpr ⟨ia,eq.symm ▸ jb⟩) (mem_inter.mpr ⟨hr,hs⟩))
    have jk : j ≠ k := fun eq => jq (U st (mem_inter.mpr ⟨jb,eq.symm ▸ kc⟩) (mem_inter.mpr ⟨hs,ht⟩))
    have ki : k ≠ i := fun eq => kq (U tr (mem_inter.mpr ⟨kc,eq.symm ▸ ia⟩) (mem_inter.mpr ⟨ht,hr⟩))
    have sub : ({i,j,k,q} : Finset Nat) ⊆ boundary names rows := by
      intro n hn
      simp only [mem_insert,mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact fringe_subset names rows r ia
      · exact fringe_subset names rows s jb
      · exact fringe_subset names rows t kc
      · exact fringe_subset names rows r hr
    have four : ({i,j,k,q} : Finset Nat).card = 4 := by
      simp [card_insert_of_notMem,ij,jk,ki.symm,iq,jq,kq]
    have bound := (card_le_card sub).trans small
    omega
  have inside {i j : V} {k : Nat} (h : k ∈ fringe names rows i ∩ fringe names rows j) :
      k ∈ support (rows i) ∩ support (rows j) :=
    mem_inter.mpr ⟨(fringe_iff.mp (mem_inter.mp h).1).1,(fringe_iff.mp (mem_inter.mp h).2).1⟩
  have tri := cfg.triangleFree _ (cfg.listed r) _ (cfg.listed s) _ (cfg.listed t)
    (inj.ne rs) (inj.ne st) (inj.ne tr) _ (inside hx) _ (inside hy) _ (inside hz)
  rcases tri with same | same | same
  · exact noAll x (mem_inter.mp hx).1 (mem_inter.mp hx).2 (same.symm ▸ (mem_inter.mp hy).2)
  · exact noAll y (same.symm ▸ (mem_inter.mp hz).2) (mem_inter.mp hy).1 (mem_inter.mp hy).2
  · exact noAll z (mem_inter.mp hz).2 (same.symm ▸ (mem_inter.mp hx).2) (mem_inter.mp hz).1

omit [DecidableEq V] [DecidableEq E] in
private theorem edge_fringe_disjoint {f : CNF Nat} {ends : Ends V E}
    {names : E ↪ Nat} {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (inj : Function.Injective rows) {u v : V} (apart : u ≠ v) {e : E} {b : Bool}
    (hu : ends e b = u) (hv : ends e (!b) = v) :
    Disjoint (fringe names rows u) (fringe names rows v) := by
  apply disjoint_left.mpr
  intro x xu xv
  have h := shared_eq cfg inj apart
    (mem_inter.mpr ⟨(fringe_iff.mp xu).1,(fringe_iff.mp xv).1⟩)
    (mem_inter.mpr ⟨hu ▸ internal_name cfg,hv ▸ internal_name cfg⟩)
  exact (fringe_iff.mp xu).2 ⟨e,h.symm⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem no_parallel {f : CNF Nat} {ends : Ends V E}
    {names : E ↪ Nat} {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (inj : Function.Injective rows) {u v : V} (apart : u ≠ v) {e d : E} {b c : Bool}
    (eU : ends e b = u) (eV : ends e (!b) = v)
    (dU : ends d c = u) (dV : ends d (!c) = v) : e = d := by
  apply names.injective
  exact shared_eq cfg inj apart
    (mem_inter.mpr ⟨eU ▸ internal_name cfg,eV ▸ internal_name cfg⟩)
    (mem_inter.mpr ⟨dU ▸ internal_name cfg,dV ▸ internal_name cfg⟩)

omit [DecidableEq V] [DecidableEq E] in
private theorem dist_two_disjoint {f : CNF Nat} {ends : Ends V E}
    {names : E ↪ Nat} {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (inj : Function.Injective rows) {u v w : V} (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u)
    {e d : E} (different : e ≠ d) {b c : Bool}
    (eU : ends e b = u) (eV : ends e (!b) = v)
    (dV : ends d c = v) (dW : ends d (!c) = w) :
    Disjoint (fringe names rows u) (fringe names rows w) := by
  apply disjoint_left.mpr
  intro x xu xw
  have impossible := cfg.triangleFree _ (cfg.listed u) _ (cfg.listed v) _ (cfg.listed w)
    (inj.ne uv) (inj.ne vw) (inj.ne wu)
    _ (mem_inter.mpr ⟨eU ▸ internal_name cfg,eV ▸ internal_name cfg⟩)
    _ (mem_inter.mpr ⟨dV ▸ internal_name cfg,dW ▸ internal_name cfg⟩)
    _ (mem_inter.mpr ⟨(fringe_iff.mp xw).1,(fringe_iff.mp xu).1⟩)
  rcases impossible with h | h | h
  · exact different (names.injective h)
  · exact (fringe_iff.mp xu).2 ⟨d,h⟩
  · exact (fringe_iff.mp xu).2 ⟨e,h.symm⟩

private theorem path_boundary {f : CNF Nat} {ends : Ends V E}
    {names : E ↪ Nat} {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (inj : Function.Injective rows) (smallDegree : ∀ v, degree ends v ≤ 2)
    {u : V} (leaf : degree ends u = 1) : 4 ≤ (boundary names rows).card := by
  have positive : 0 < (incidentEdges ends {u}).card := by simpa only [degree] using (show 0 < degree ends u by omega)
  obtain ⟨e,hit⟩ := card_pos.mp positive
  obtain ⟨b,eU⟩ := degree_edge_iff.mp hit
  let v := ends e (!b)
  have uv : u ≠ v := eU ▸ other_ne cfg.noLoop e b
  have eV : ends e (!b) = v := rfl
  have forward := edge_fringe_disjoint cfg inj uv eU eV
  have src : (fringe names rows u).card = 2 := by have h := degree_fringe cfg u; omega
  have capV := smallDegree v
  by_cases one : degree ends v ≤ 1
  · have far : 2 ≤ (fringe names rows v).card := by have h := degree_fringe cfg v; omega
    have unionBound := card_le_card (union_subset (fringe_subset names rows u) (fringe_subset names rows v))
    rw [card_union_of_disjoint forward] at unionBound
    omega
  · have many : 1 < (incidentEdges ends {v}).card := lt_of_not_ge one
    have already : e ∈ incidentEdges ends {v} := degree_edge_iff.mpr ⟨!b,eV⟩
    have someOther : 0 < ((incidentEdges ends {v}).erase e).card := by
      rw [card_erase_of_mem already]
      omega
    obtain ⟨d,use⟩ := card_pos.mp someOther
    obtain ⟨different,there⟩ := mem_erase.mp use
    obtain ⟨c,dV⟩ := degree_edge_iff.mp there
    let w := ends d (!c)
    have vw : v ≠ w := dV ▸ other_ne cfg.noLoop d c
    have dW : ends d (!c) = w := rfl
    have wu : w ≠ u := by
      intro eq
      have eBack : ends e (!(!b)) = u := by simpa using eU
      exact different.symm (no_parallel cfg inj uv.symm eV eBack dV (dW.trans eq))
    have next := edge_fringe_disjoint cfg inj vw dV dW
    have across := dist_two_disjoint cfg inj uv vw wu different.symm eU eV dV dW
    have unionBound := card_le_card (union_subset
      (union_subset (fringe_subset names rows u) (fringe_subset names rows v)) (fringe_subset names rows w))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨across,next⟩),card_union_of_disjoint forward] at unionBound
    have mid : (fringe names rows v).card = 1 := by have h := degree_fringe cfg v; omega
    have far : 1 ≤ (fringe names rows w).card := by
      have h := degree_fringe cfg w
      have bound := smallDegree w
      omega
    omega

theorem deficient_boundary {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat}
    {rows : V → Clause Nat} (cfg : Model f ends names rows) (many : 2 ≤ Fintype.card V)
    (deficient : Fintype.card E < Fintype.card V) : 4 ≤ (boundary names rows).card := by
  classical
  by_contra! small
  have inj := rows_injective cfg many
  have atMost : (leaves ends).card ≤ 2 := by
    by_contra! manyLeaves
    obtain ⟨r,s,t,hr,hs,ht,rs,rt,st⟩ := Finset.two_lt_card_iff.mp manyLeaves
    exact no_three_leaves_of_small cfg inj (by omega)
      (mem_filter.mp hr).2 (mem_filter.mp hs).2 (mem_filter.mp ht).2 rs st rt.symm
  have age (v : V) : 2 ≤ degree ends v + if degree ends v = 1 then 1 else 0 := by
    have live := nonzero_degree cfg.connected many v
    split <;> omega
  have count := sum_degree_and_leaves ends cfg.noLoop
  have twos : (∑ _ : V, (2 : Nat)) = 2 * Fintype.card V := by simp [Nat.mul_comm]
  have total : 2 * Fintype.card V ≤ 2 * Fintype.card E + (leaves ends).card := by
    rw [← twos,← count]
    exact sum_le_sum (fun v _ => age v)
  have bound (v : V) : degree ends v ≤ 2 := by
    by_contra! more
    have strict : 2 < degree ends v + if degree ends v = 1 then 1 else 0 := by split <;> omega
    have excess : 2 * Fintype.card V < 2 * Fintype.card E + (leaves ends).card := by
      rw [← twos,← count]
      exact sum_lt_sum (fun v _ => age v) ⟨v,mem_univ _,strict⟩
    omega
  obtain ⟨v,h⟩ := card_pos.mp (show 0 < (leaves ends).card by omega)
  have impossible := path_boundary cfg inj bound (mem_filter.mp h).2
  omega

omit [DecidableEq E] in
theorem fresh_boundary_count {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat}
    {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (fresh : ∀ u v : V, u ≠ v → Disjoint (fringe names rows u) (fringe names rows v)) :
    (boundary names rows).card + 2 * Fintype.card E = 3 * Fintype.card V := by
  have sum :
      (∑ v : V, (degree ends v + (fringe names rows v).card)) = 3 * Fintype.card V := by
    simp [degree_fringe cfg,Nat.mul_comm]
  have outer : (boundary names rows).card = ∑ v : V, (fringe names rows v).card := by
    unfold boundary
    exact Finset.card_biUnion (fun u _ v _ different => fresh u v different)
  rw [sum_add_distrib,degree_sum ends cfg.noLoop,← outer] at sum
  simpa only [Nat.add_comm] using sum

omit [DecidableEq E] in
theorem fresh_tree_boundary {f : CNF Nat} {ends : Ends V E} {names : E ↪ Nat}
    {rows : V → Clause Nat} (cfg : Model f ends names rows)
    (fresh : ∀ u v : V, u ≠ v → Disjoint (fringe names rows u) (fringe names rows v))
    (tree : Fintype.card E + 1 = Fintype.card V) :
    (boundary names rows).card = Fintype.card V + 2 := by
  have exactCount := fresh_boundary_count cfg fresh
  omega

#print axioms deficient_boundary
#print axioms fresh_tree_boundary

end CanonicalResidual.PrivateLinkComponents.WidthBarrier
