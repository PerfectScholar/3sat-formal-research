import ResidualChainMatchingFamily

/-! Functional chains and their allocation obstruction are independent of the
order of rows describing the transitions, roots, stops, and collisions. -/
namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL
open SemanticSupport.ChoiceMatching (palette decideMatch decideMatch_exact capacity)

set_option maxHeartbeats 850000
set_option maxRecDepth 18000

def Functional (es : List Edge) : Prop := ∀ e ∈ es, ∀ d ∈ es, e.1 = d.1 → e = d

structure SameView (f g : CNF Nat) : Prop where
  edges : (network f).1.Perm (network g).1
  stops : (network f).2.Perm (network g).2
  starts : (roots f).Perm (roots g)
  conflicts : ∀ x y, clash f x y = clash g x y

private theorem contains_perm {α : Type} [BEq α] [LawfulBEq α] {l r : List α} (perm : l.Perm r) (x : α) :
    l.contains x = r.contains x := by
  rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  exact perm.mem_iff

private theorem next_perm {a b : Network} (es : a.1.Perm b.1) (one : Functional b.1) (v : Nat) :
    next a v = next b v := by
  unfold next
  cases found : b.1.find? (fun e => e.1 == v) with
  | none => exact List.find?_eq_none.mpr (fun e he => List.find?_eq_none.mp found e (es.mem_iff.mp he))
  | some e =>
    have he := List.mem_of_find?_eq_some found
    have key : (e.1 == v) = true := List.find?_some (p := fun d : Edge => d.1 == v) found
    cases here : a.1.find? (fun d => d.1 == v) with
    | none => exact ((List.find?_eq_none.mp here e (es.mem_iff.mpr he)) key).elim
    | some d =>
      have hd := es.mem_iff.mp (List.mem_of_find?_eq_some here)
      have other : (d.1 == v) = true := List.find?_some (p := fun k : Edge => k.1 == v) here
      rw [one d hd e he ((beq_iff_eq.mp other).trans (beq_iff_eq.mp key).symm)]

private theorem demand_permutation {a b : Network} (es : a.1.Perm b.1) (st : a.2.Perm b.2)
    (one : Functional b.1) (v : Nat) : demandOf a v = demandOf b v := by
  have step : walkStep a = walkStep b := by
    funext s
    simp only [walkStep,contains_perm st,next_perm es one]
  have walked : walk a v = walk b v := by simp only [walk,step,es.length_eq]
  simp only [demandOf,walked,contains_perm st]

theorem demands_permutation {f g : CNF Nat} (view : SameView f g) (one : Functional (network g).1) :
    (demands f).Perm (demands g) := by
  have byRoot : demandOf (network f) = demandOf (network g) := funext
    (demand_permutation view.edges view.stops one)
  simpa only [demands,byRoot] using view.starts.filterMap (demandOf (network g))

def AlignedPair (f : CNF Nat) (xs ys : List Nat) : Prop := (xs.zip ys).all (fun q => clash f q.1 q.2) = true

private theorem alignedPair_symm (f : CNF Nat) {xs ys : List Nat} (h : AlignedPair f xs ys) : AlignedPair f ys xs := by
  unfold AlignedPair at h ⊢
  rw [← List.zip_swap xs ys,List.all_map]
  simpa only [Function.comp_def,Prod.swap,clash,Bool.or_comm] using h

theorem aligned_pairwise (f : CNF Nat) (ds : Demands) : aligned f ds = true ↔ ds.Pairwise (AlignedPair f) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro yes i j hi hj ij
    have left : (ds[i],i) ∈ ds.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have right : (ds[j],j) ∈ ds.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
    have good := List.all_eq_true.mp (List.all_eq_true.mp yes _ left) _ right
    exact (Bool.or_eq_true_iff.mp good).resolve_left (fun eq => (Nat.ne_of_lt ij) (beq_iff_eq.mp eq))
  · intro pairs
    apply List.all_eq_true.mpr
    rintro ⟨xs,i⟩ used
    apply List.all_eq_true.mpr
    rintro ⟨ys,j⟩ found
    have ⟨hi,ri⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp used)
    have ⟨hj,rj⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp found)
    subst xs
    subst ys
    rcases Nat.lt_trichotomy i j with before | same | after
    · exact Bool.or_eq_true_iff.mpr (.inr (pairs i j hi hj before))
    · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr same))
    · exact Bool.or_eq_true_iff.mpr (.inr (alignedPair_symm f (pairs j i hj hi after)))

theorem aligned_from_view {f g : CNF Nat} (view : SameView f g) (one : Functional (network g).1)
    (yes : aligned g (demands g) = true) : aligned f (demands f) = true := by
  have perm := demands_permutation view one
  have pair := (aligned_pairwise g _).mp yes
  have moved := (perm.pairwise_iff (fun h => alignedPair_symm g h)).mpr pair
  apply (aligned_pairwise f _).mpr
  exact moved.imp (fun {a b} h => by
    unfold AlignedPair at h ⊢
    simpa only [view.conflicts] using h)

theorem reject_of_crowded {f : CNF Nat} {n : Nat} (yes : aligned f (demands f) = true)
    (short : ∀ menu ∈ demands f,menu.length ≤ n) (crowded : n < (demands f).length) : reject f = true := by
  let ds := demands f
  have colour : palette (allocation ds) ⊆ (List.range n).map slot := by
    intro r used
    obtain ⟨choices,listed,h⟩ := List.mem_flatten.mp (List.mem_dedup.mp used)
    obtain ⟨menu,inDs,rfl⟩ := List.mem_map.mp listed
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le (short menu inDs)),rfl⟩
  have bound := (List.nodup_dedup _).length_le_of_subset colour
  have shortPalette : (palette (allocation ds)).length ≤ n := by
    change (palette (allocation ds)).length ≤ ((List.range n).map slot).length at bound
    simpa using bound
  have no : decideMatch (allocation ds) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have cap := capacity ((decideMatch_exact _).mp accepted)
    have count : (allocation ds).length = ds.length := by simp [allocation]
    have many : n < ds.length := crowded
    rw [count] at cap
    omega
  change (aligned f ds && !decideMatch (allocation ds)) = true
  simp [yes,no,ds]

theorem reject_crowded_view {f g : CNF Nat} {n : Nat} (view : SameView f g) (one : Functional (network g).1)
    (yes : aligned g (demands g) = true) (short : ∀ menu ∈ demands g, menu.length ≤ n)
    (crowded : n < (demands g).length) : reject f = true := by
  have same := demands_permutation view one
  exact reject_of_crowded (aligned_from_view view one yes)
    (fun menu used => short menu (same.mem_iff.mp used)) (same.length_eq.symm ▸ crowded)

theorem family_functional {m n : Nat} {carrier ticket : Names} (distinct : DistinctCarrier m n carrier) :
    Functional (network (family m n carrier ticket)).1 := by
  rw [family_network]
  intro e he d hd name
  obtain ⟨i,hi,indexed⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp indexed
  obtain ⟨k,hk,other⟩ := List.mem_flatMap.mp hd
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp other
  obtain ⟨rfl,rfl⟩ := distinct i (List.mem_range.mp hi) j (List.mem_range.mp hj).le
    k (List.mem_range.mp hk) l (List.mem_range.mp hl).le name
  rfl

theorem reject_family_view {f : CNF Nat} {m n : Nat} {carrier ticket : Names}
    (view : SameView f (family m n carrier ticket)) (distinct : DistinctCarrier m n carrier)
    (crowded : n < m) : reject f = true := by
  apply reject_crowded_view view (family_functional distinct) (family_aligned distinct)
  · intro menu used
    rw [family_demands distinct] at used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    change (((List.range n).map (ticket i)).reverse).length ≤ n
    simp
  · simpa [family_demands distinct] using crowded

end CanonicalResidual.ChainMatching
