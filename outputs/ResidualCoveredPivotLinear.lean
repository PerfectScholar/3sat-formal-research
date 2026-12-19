import ResidualCoveredPivotClosure
import ResidualHornPairLinearBarrier
import ResidualPureSweep

namespace CanonicalResidual.CoveredPivot.Linear

open Cslib.Logic.PL Finset DistinctSupports
open HornPair (LinearThree)
open SilentPivot (eraseName fragments fragments_mem)

set_option maxHeartbeats 730000

theorem exact_three {f : CNF Nat} (shape : LinearThree f) : f.IsExactThreeDistinct := by
  intro r hr
  obtain ⟨width,card⟩ := shape.1 r hr
  refine ⟨width,?_⟩
  have counts : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    rw [List.length_map,width]
    exact card
  change ((r.map Prod.fst : List Nat) : Multiset Nat).Nodup
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp counts

private theorem no_opposites {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) (hn : l.negate ∈ r) : False := by
  have unique : r.Pairwise (fun (x y : Literal Nat) => x.1 ≠ y.1) := List.pairwise_map.mp ((exact_three shape r hr).2)
  let : Std.Symm (fun (x y : Literal Nat) => x.1 ≠ y.1) := ⟨fun _ _ h => Ne.symm h⟩
  have apart : l ≠ l.negate := by
    obtain ⟨v,b⟩ := l
    cases b <;> simp [Std.Sat.Literal.negate]
  exact unique.forall hl hn apart rfl

private theorem plain_row {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (hr : r ∈ f) :
    SignedPropagationSubstitution.tautology r = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  obtain ⟨l,first,second⟩ := (SilentPivot.taut_iff r).mp h
  exact no_opposites shape hr (List.mem_toFinset.mp first) (List.mem_toFinset.mp second)

private theorem name_erase (v : Nat) (r : Clause Nat) : support (eraseName v r) = (support r).erase v := by
  ext x
  simp only [support_mem,eraseName,List.mem_filter,Finset.mem_erase,bne_iff_ne]
  constructor
  · rintro ⟨l,⟨used,other⟩,rfl⟩
    exact ⟨other,l,used,rfl⟩
  · rintro ⟨other,l,used,rfl⟩
    exact ⟨l,⟨used,other⟩,rfl⟩

private theorem supports_append (r s : Clause Nat) : support (r ++ s) = support r ∪ support s := by
  simp only [support,List.map_append,List.toFinset_append]

private theorem literal_support {r : Clause Nat} {l : Literal Nat} (used : l ∈ r) : l.1 ∈ support r :=
  support_mem.mpr ⟨l,used,rfl⟩

private theorem shared_only_pivot {f : CNF Nat} (shape : LinearThree f) {r s : Clause Nat}
    (hr : r ∈ f) (hs : s ∈ f) (apart : r ≠ s) {v x : Nat}
    (pivotR : v ∈ support r) (pivotS : v ∈ support s) (hitR : x ∈ support r) (hitS : x ∈ support s) : x = v :=
  Finset.card_le_one.mp (shape.2 r hr s hs apart) x (Finset.mem_inter.mpr ⟨hitR,hitS⟩)
    v (Finset.mem_inter.mpr ⟨pivotR,pivotS⟩)

theorem uncovered_resolvent {f : CNF Nat} (shape : LinearThree f) {v : Nat} {r s : Clause Nat}
    (hr : r ∈ f) (hs : s ∈ f) (pos : (v,true) ∈ r) (neg : (v,false) ∈ s) :
    let joined := eraseName v r ++ eraseName v s
    (support joined).card = 4 ∧ ¬ Tautological joined.toFinset ∧ ∀ c ∈ f, ¬ c ⊆ joined := by
  let joined := eraseName v r ++ eraseName v s
  have apart : r ≠ s := fun same => no_opposites shape hr (l := (v,true)) pos (same.symm ▸ neg)
  have pivotR : v ∈ support r := literal_support pos
  have pivotS : v ∈ support s := literal_support neg
  have leftSupport : support (eraseName v r) = (support r).erase v := name_erase _ _
  have rightSupport : support (eraseName v s) = (support s).erase v := name_erase _ _
  have supportJoin : support joined = (support r).erase v ∪ (support s).erase v := by
    rw [show joined = eraseName v r ++ eraseName v s from rfl,supports_append,leftSupport,rightSupport]
  have disjoint : Disjoint ((support r).erase v) ((support s).erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨other,inR⟩ := Finset.mem_erase.mp hx
    exact other (shared_only_pivot shape hr hs apart pivotR pivotS inR (Finset.mem_erase.mp hy).2)
  have four : (support joined).card = 4 := by
    rw [supportJoin,Finset.card_union_of_disjoint disjoint,Finset.card_erase_of_mem pivotR,Finset.card_erase_of_mem pivotS,
      (shape.1 r hr).2,(shape.1 s hs).2]
  have noTaut : ¬ Tautological joined.toFinset := by
    rintro ⟨l,first,second⟩
    have denied : l.negate ∈ joined := List.mem_toFinset.mp second
    rcases List.mem_append.mp (List.mem_toFinset.mp first) with left | right <;>
      rcases List.mem_append.mp denied with denyL | denyR
    · exact no_opposites shape hr (List.mem_filter.mp left).1 (List.mem_filter.mp denyL).1
    · have seenL : l.1 ∈ (support r).erase v := leftSupport ▸ literal_support left
      have seenR : l.1 ∈ (support s).erase v := rightSupport ▸ literal_support (l := l.negate) denyR
      exact Finset.disjoint_left.mp disjoint seenL seenR
    · have seenL : l.1 ∈ (support r).erase v := leftSupport ▸ literal_support (l := l.negate) denyL
      have seenR : l.1 ∈ (support s).erase v := rightSupport ▸ literal_support right
      exact Finset.disjoint_left.mp disjoint seenL seenR
    · exact no_opposites shape hs (List.mem_filter.mp right).1 (List.mem_filter.mp denyR).1
  refine ⟨four,noTaut,?_⟩
  intro c hc sub
  have inside : support c ⊆ (support r).erase v ∪ (support s).erase v := supportJoin ▸ support_mono sub
  have misses : v ∉ support c := by
    intro hit
    have present := inside hit
    simp at present
  have left : (support c ∩ support r).card ≤ 1 := shape.2 c hc r hr (fun same => misses (same.symm ▸ pivotR))
  have right : (support c ∩ support s).card ≤ 1 := shape.2 c hc s hs (fun same => misses (same.symm ▸ pivotS))
  have contained : support c ⊆ (support c ∩ support r) ∪ (support c ∩ support s) := by
    intro name used
    rcases Finset.mem_union.mp (inside used) with onLeft | onRight
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨used,(Finset.mem_erase.mp onLeft).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨used,(Finset.mem_erase.mp onRight).2⟩)
  have count := (Finset.card_le_card contained).trans (Finset.card_union_le _ _)
  rw [(shape.1 c hc).2] at count
  omega

theorem safe_iff_unipolar {f : CNF Nat} (shape : LinearThree f) (v : Nat) : safe f v = true ↔
    ¬ ((∃ r ∈ f,(v,true) ∈ r) ∧ (∃ s ∈ f,(v,false) ∈ s)) := by
  simp only [safe,List.all_eq_true,pair_exact]
  constructor
  · rintro ready ⟨⟨r,hr,hp⟩,⟨s,hs,hn⟩⟩
    obtain ⟨_,plain,uncovered⟩ := uncovered_resolvent shape hr hs hp hn
    have left := fragments_mem.mpr ⟨r,hr,hp,plain_row shape hr,rfl⟩
    have right := fragments_mem.mpr ⟨s,hs,hn,plain_row shape hs,rfl⟩
    obtain ⟨c,hc,sub⟩ := (ready _ left _ right).resolve_left plain
    exact uncovered c hc sub
  · intro impossible l hl r hr
    obtain ⟨c,hc,hp,_,_⟩ := fragments_mem.mp hl
    obtain ⟨d,hd,hn,_,_⟩ := fragments_mem.mp hr
    exact (impossible ⟨⟨c,hc,hp⟩,⟨d,hd,hn⟩⟩).elim

theorem candidates_empty {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) : candidates f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨live,allowed⟩ := mem_candidates.mp hv
  exact (safe_iff_unipolar shape v).mp allowed ⟨both v live true,both v live false⟩

theorem closure_fixed {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) : closure f = f :=
  (stable_terminal_unique .initial (candidates_empty shape both)).symm

theorem reciprocal_empty {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) :
    ReciprocalAutarky.domain f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨l,_,marked⟩ := ReciprocalAutarky.mem_domain.mp hv
  obtain ⟨live,choice⟩ := (ReciprocalAutarky.marked_exact f l).mp marked
  have adverse {p : Literal Nat} (live : p.1 ∈ f.vars) : ∃ r ∈ ReciprocalAutarky.bad f p,p.negate ∈ r := by
    obtain ⟨r,hr,hn⟩ := both p.1 live (!p.2)
    exact ⟨r,ReciprocalAutarky.bad_mem.mpr ⟨hr,hn,fun yes => no_opposites shape hr yes hn⟩,hn⟩
  obtain ⟨r,hr,negative⟩ := adverse live
  rcases choice with none | ⟨q,qLive,different,one,two⟩
  · exact List.not_mem_nil (none ▸ hr)
  · obtain ⟨s,hs,sNegative⟩ := adverse qLive
    have origR := (ReciprocalAutarky.bad_mem.mp hr).1
    have origS := (ReciprocalAutarky.bad_mem.mp hs).1
    have qIn := one r hr
    have lIn := two s hs
    have apart : r ≠ s := fun same => no_opposites shape origR qIn (same.symm ▸ sNegative)
    exact different (shared_only_pivot shape origR origS apart (literal_support (l := l.negate) negative) (literal_support lIn)
      (literal_support qIn) (literal_support (l := q.negate) sNegative))

end CanonicalResidual.CoveredPivot.Linear
