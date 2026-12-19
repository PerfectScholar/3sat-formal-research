import ResidualGuardedParityDelayedSyndromeCNFPrivateWitness
import ResidualNAEBinaryBarrier

/-! On same-sign clauses, signed reconstruction requires one name shared by every incident clause. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue tautology)

private theorem row_criterion {row : Clause Nat} {x y : Nat} {flip b : Bool}
    (signed : ∀ l ∈ row, l.2 = b) (incident : touches x row = true) :
    tautology (row.map (SignedPropagationSubstitution.rename (substitute x (y,flip)))) = true ↔
      flip = true ∧ y ≠ x ∧ touches y row = true := by
  let ren := SignedPropagationSubstitution.rename (substitute x (y,flip))
  have atX (l : Literal Nat) (hl : l ∈ row) (on : l.1 = x) : ren l = (y,signedValue b flip) := by
    simp [ren,SignedPropagationSubstitution.rename,substitute,on,signed l hl]
  have offX (l : Literal Nat) (hl : l ∈ row) (off : l.1 ≠ x) : ren l = (l.1,b) := by
    simp [ren,SignedPropagationSubstitution.rename,substitute,off,signed l hl,signedValue]
  constructor
  · intro ok
    obtain ⟨l,used,found⟩ := List.any_eq_true.mp ok
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp used
    obtain ⟨q,hq,opposite⟩ := List.mem_map.mp (List.contains_iff_mem.mp found)
    have clash : ren q = PropagationRepair.opposite (ren p) := by rw [← eq] at opposite; exact opposite
    have labels := congrArg (fun a : Literal Nat => a.1) clash
    change (ren q).1 = (ren p).1 at labels
    have signs : (ren q).2 = !((ren p).2) := congrArg Prod.snd clash
    have notSelf (t : Bool) : t ≠ (!t) := by cases t <;> decide
    by_cases pOn : p.1 = x
    · by_cases qOn : q.1 = x
      · rw [atX q hq qOn,atX p hp pOn] at signs
        exact (notSelf _ signs).elim
      · rw [offX q hq qOn,atX p hp pOn] at labels signs
        change q.1 = y at labels
        have needed : flip = true := by
          cases flip <;> simp_all [signedValue]
        exact ⟨needed,fun eq => qOn (labels.trans eq),touches_iff.mpr ⟨q,hq,labels⟩⟩
    · by_cases qOn : q.1 = x
      · rw [atX q hq qOn,offX p hp pOn] at labels signs
        change y = p.1 at labels
        have needed : flip = true := by
          cases flip <;> simp_all [signedValue]
        exact ⟨needed,fun eq => pOn (labels.symm.trans eq),touches_iff.mpr ⟨p,hp,labels.symm⟩⟩
      · rw [offX q hq qOn,offX p hp pOn] at signs
        exact (notSelf _ signs).elim
  · rintro ⟨rfl,away,hit⟩
    obtain ⟨p,hp,on⟩ := touches_iff.mp incident
    obtain ⟨q,hq,off⟩ := touches_iff.mp hit
    have plain : ren q = (y,b) := (offX q hq (fun h => away (off.symm.trans h))).trans (by rw [off])
    have neg : ren p = (y,!b) := atX p hp on
    apply List.any_eq_true.mpr
    refine ⟨(y,b),List.mem_map.mpr ⟨q,hq,plain⟩,List.contains_iff_mem.mpr ?_⟩
    exact List.mem_map.mpr ⟨p,hp,neg⟩

theorem checked_uniform_iff {f : CNF Nat} {x y : Nat} {flip : Bool}
    (uniform : ∀ r ∈ f, ∃ b : Bool, ∀ l ∈ r, l.2 = b) (used : x ∈ f.vars) :
    checked f x (y,flip) = true ↔
      flip = true ∧ y ≠ x ∧ ∀ r ∈ f, touches x r = true → touches y r = true := by
  constructor
  · intro ok
    have all (r : Clause Nat) (hr : r ∈ f) (hit : touches x r = true) :=
      (row_criterion (uniform r hr).choose_spec hit).mp (checked_iff.mp ok r hr hit)
    obtain ⟨row,hr,b,lit⟩ := CNF.mem_vars.mp used
    obtain ⟨sign,apart,_⟩ := all row hr (touches_iff.mpr ⟨(x,b),lit,rfl⟩)
    exact ⟨sign,apart,fun r hr hit => (all r hr hit).2.2⟩
  · rintro ⟨sign,apart,common⟩
    apply checked_iff.mpr
    intro r hr hit
    obtain ⟨b,hs⟩ := uniform r hr
    exact (row_criterion hs hit).mpr ⟨sign,apart,common r hr hit⟩

theorem sweep_eq_if_no_certificate (f : CNF Nat)
    (refuses : ∀ x ∈ f.vars, ∀ t, checked f x t ≠ true) : sweep f = f := by
  let names := f.vars.dedup
  have keep (todo : List Nat) (seen : todo ⊆ f.vars) : todo.foldl (pruneAt names) f = f := by
    induction todo with
    | nil => rfl
    | cons x todo ih =>
      have no : find names f x = none := List.find?_eq_none.mpr
        (fun t _ => refuses x (seen List.mem_cons_self) t)
      simp only [List.foldl_cons,pruneAt,no,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ih (fun _ hv => seen (List.mem_cons_of_mem _ hv))
  exact keep names (fun v hv => List.mem_dedup.mp hv)

private theorem row_touches (x : Nat) (e : Finset Nat) (b : Bool) : touches x (NAE.row e b) = true ↔ x ∈ e := by
  rw [touches_iff]
  constructor
  · rintro ⟨⟨v,p⟩,literal,rfl⟩
    exact (NAE.mem_row.mp literal).1
  · intro h
    exact ⟨(x,b),NAE.mem_row.mpr ⟨h,rfl⟩,rfl⟩

theorem two_incident_edges {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (bad : ¬ ∃ a, NAE.Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, NAE.Coloring (edges.erase e) a)
    {x : Nat} (used : ∃ e ∈ edges, x ∈ e) :
    ∃ p ∈ edges, ∃ q ∈ edges, p ≠ q ∧ x ∈ p ∧ x ∈ q := by
  obtain ⟨e,he,inside⟩ := used
  let incident := edges.filter fun q => x ∈ q
  have live : e ∈ incident := Finset.mem_filter.mpr ⟨he,inside⟩
  have positive := Finset.card_pos.mpr (show incident.Nonempty from ⟨e,live⟩)
  have notOne : incident.card ≠ 1 := NAE.no_leaf_of_minimal_noncolorable edges uniform bad minimal he inside
  obtain ⟨p,hp,q,hq,apart⟩ := Finset.one_lt_card.mp (show 1 < incident.card by omega)
  obtain ⟨pIn,px⟩ := Finset.mem_filter.mp hp
  obtain ⟨qIn,qx⟩ := Finset.mem_filter.mp hq
  exact ⟨p,pIn,q,qIn,apart,px,qx⟩

theorem nae_certificate_refuses {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (expand : NAE.LargeUnions edges 2) (bad : ¬ ∃ a, NAE.Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, NAE.Coloring (edges.erase e) a)
    (x : Nat) (used : x ∈ (NAE.encode edges).vars) (t : Target) :
    checked (NAE.encode edges) x t ≠ true := by
  rintro ok
  obtain ⟨row,hr,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨e,he,s,rfl⟩ := NAE.mem_encode.mp hr
  have inside : x ∈ e := (NAE.mem_row.mp lit).1
  obtain ⟨first,a,second,b,different,ax,bx⟩ := two_incident_edges uniform bad minimal ⟨e,he,inside⟩
  obtain ⟨y,flip⟩ := t
  have signs : ∀ r ∈ NAE.encode edges, ∃ b : Bool, ∀ l ∈ r, l.2 = b :=
    fun r hr => (NAE.uniform_encode edges uniform r hr).2.2
  obtain ⟨_,apart,common⟩ := (checked_uniform_iff signs used).mp ok
  have neighbor (q : Finset Nat) (hq : q ∈ edges) (hit : x ∈ q) : y ∈ q :=
    (row_touches y q true).mp
      (common _ (NAE.mem_encode.mpr ⟨q,hq,true,rfl⟩) ((row_touches x q true).mpr hit))
  have both : ({x,y} : Finset Nat) ⊆ first ∩ second := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨ax,bx⟩
    · exact Finset.mem_inter.mpr ⟨neighbor first a ax,neighbor second b bx⟩
  have lower := Finset.card_le_card both
  have upper := NAE.overlap_small uniform expand a b different
  simp [apart.symm] at lower
  omega

theorem nae_sweep_fixed {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (expand : NAE.LargeUnions edges 2) (bad : ¬ ∃ a, NAE.Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, NAE.Coloring (edges.erase e) a) :
    sweep (NAE.encode edges) = NAE.encode edges :=
  sweep_eq_if_no_certificate _ (nae_certificate_refuses uniform expand bad minimal)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.checked_uniform_iff
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.nae_sweep_fixed
