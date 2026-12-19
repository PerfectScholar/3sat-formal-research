import ResidualCompanionSquarePadding
import ResidualAffineEmptyThreeOuterCompanions

namespace CanonicalResidual.CompanionSquare

open Cslib.Logic.PL
open AffineEmptyThreeEncoding
open AffineEmptyThreeEncoding.Padding (Shape fill fork padded subset_fill fill_shape)
open ChainMatching.Layout (Arranged row_forward)

set_option maxHeartbeats 1250000
set_option maxRecDepth 19000

private abbrev Lit := Literal Nat

def support (r : Clause Nat) : Finset Nat := (r.map Prod.fst).toFinset

/-- Native ternary clauses with the same unsigned support carry the same
signed literals, regardless of source order or repeated rows. -/
def UniqueWideSupport (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ s ∈ f, r.length = 3 → s.length = 3 → support r = support s → r.Perm s

def liftedLiteral (u : Nat ↪ Nat) (l : Lit) : Lit := Prod.map u id (visible l)

theorem lifted_injective (u : Nat ↪ Nat) : Function.Injective (liftedLiteral u) := by
  intro l k equal
  have names := u.injective (congrArg (fun x : Lit => x.1) equal)
  change 2*l.1 = 2*k.1 at names
  have signs := congrArg (fun x : Lit => x.2) equal
  exact Prod.ext (by omega) signs

theorem relabel_support (u : Nat ↪ Nat) (r : Clause Nat) (v : Nat) :
    u v ∈ support (r.relabel u) ↔ v ∈ support r := by
  simp only [support,List.mem_toFinset,Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst]
  constructor
  · intro found
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp found
    exact List.mem_map.mpr ⟨l,hl,u.injective eq⟩
  · rintro found
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
    exact List.mem_map.mpr ⟨l,hl,rfl⟩

private theorem visible_support (r : Clause Nat) (v : Nat) :
    2*v ∈ support (r.map visible) ↔ v ∈ support r :=
  relabel_support ⟨fun x => 2*x,by intro a b h; change 2*a = 2*b at h; omega⟩ r v

private theorem fork_rows {v : Nat} {r s : Clause Nat} :
    s ∈ fork v r ↔ ∃ b, s = (v,b)::r := by
  simp only [fork,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h | h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro ⟨b,rfl⟩
    cases b <;> simp

private theorem visible_no_link (i : Nat) (r : Clause Nat) :
    link i ∉ support (r.map visible) := by
  simp only [support,List.mem_toFinset,List.map_map,Function.comp_def]
  intro seen
  obtain ⟨l,_,eq⟩ := List.mem_map.mp seen
  dsimp [visible,link] at eq
  omega

private theorem fork_has_link {r s : Clause Nat} {i : Nat} (used : s ∈ fork (link i) r) :
    link i ∈ support s := by
  obtain ⟨b,rfl⟩ := fork_rows.mp used
  simp [support]

private theorem fork_link_owner {r s : Clause Nat} {i j : Nat} (used : s ∈ fork (link j) r)
    (notTail : link i ∉ support r) (seen : link i ∈ support s) : i = j := by
  obtain ⟨b,rfl⟩ := fork_rows.mp used
  have choose : link i = link j ∨ link i ∈ support r := by
    simpa only [support,List.mem_toFinset,List.map_cons,List.mem_cons] using seen
  rcases choose with eq | bad
  · dsimp [link] at eq
    omega
  · exact (notTail bad).elim

private theorem fill_link_owner {p : Entry} {s : Clause Nat} {i : Nat}
    (used : s ∈ fill p) (seen : link i ∈ support s) : i = p.2 := by
  rcases p with ⟨r,j⟩
  match r with
  | [] =>
    have eq : s = [].map visible := List.mem_singleton.mp used
    exact (visible_no_link i [] (eq ▸ seen)).elim
  | [a] =>
    have noTail (b : Bool) : link i ∉ support [(pad j,b),visible a] := by
      simp only [support,List.mem_toFinset,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
      rintro (eq | eq)
      · dsimp [link,pad] at eq
        omega
      · exact visible_no_link i [a] (by simp [support,eq])
    rcases List.mem_append.mp used with first | second
    · exact fork_link_owner first (noTail true) seen
    · exact fork_link_owner second (noTail false) seen
  | [a,b] => exact fork_link_owner used (visible_no_link i [a,b]) seen
  | a::b::c::cs =>
    have eq : s = (a::b::c::cs).map visible := List.mem_singleton.mp used
    exact (visible_no_link i _ (eq ▸ seen)).elim

private theorem fill_short_has_link {p : Entry} {s : Clause Nat} (used : s ∈ fill p)
    (nonempty : p.1 ≠ []) (small : p.1.length < 3) : link p.2 ∈ support s := by
  rcases p with ⟨r,i⟩
  match r, nonempty, small with
  | [], nonempty, _ => exact (nonempty rfl).elim
  | [a], _, _ =>
    exact (List.mem_append.mp used).elim fork_has_link fork_has_link
  | [a,b], _, _ => exact fork_has_link used
  | a::b::c::cs, _, small =>
    change (a::b::c::cs).length < 3 at small
    simp only [List.length_cons] at small
    omega

private theorem fill_wide {p : Entry} {s : Clause Nat} (used : s ∈ fill p)
    (wide : p.1.length = 3) : s = p.1.map visible := by
  rcases p with ⟨r,i⟩
  match r, wide with
  | [_,_,_], _ => exact List.mem_singleton.mp used

/-- Equal unsigned support identifies the indexed source packet whenever one
row has a private variable. Otherwise it identifies the native ternary row. -/
theorem source_of_support {f : CNF Nat} (shape : Shape f) (unique : UniqueWideSupport f)
    {p q : Entry} (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx) {r s : Clause Nat}
    (hr : r ∈ fill p) (hs : s ∈ fill q) (same : support r = support s) : p.1.Perm q.1 := by
  have usedP := List.fst_mem_of_mem_zipIdx hp
  have usedQ := List.fst_mem_of_mem_zipIdx hq
  have ⟨nonemptyP,smallP,_⟩ := shape _ usedP
  have ⟨nonemptyQ,smallQ,_⟩ := shape _ usedQ
  by_cases shortP : p.1.length < 3
  · have owner := fill_link_owner hs (same ▸ fill_short_has_link hr nonemptyP shortP)
    rw [OuterCompanions.same_entry hp hq owner]
  by_cases shortQ : q.1.length < 3
  · have owner := fill_link_owner hr (same.symm ▸ fill_short_has_link hs nonemptyQ shortQ)
    rw [OuterCompanions.same_entry hq hp owner]
  have wideP : p.1.length = 3 := by omega
  have wideQ : q.1.length = 3 := by omega
  apply unique _ usedP _ usedQ wideP wideQ
  rw [fill_wide hr wideP,fill_wide hs wideQ] at same
  ext v
  rw [← visible_support p.1 v,← visible_support q.1 v,same]

private theorem padded_row {f g : CNF Nat} {u : Nat ↪ Nat}
    (view : Arranged g ((padded f).relabel u)) {r : Clause Nat} (hr : r ∈ g) :
    ∃ p ∈ f.zipIdx, ∃ s ∈ fill p, r.Perm (s.relabel u) := by
  obtain ⟨s,hs,perm⟩ := row_forward view hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp ht
  exact ⟨p,hp,t,inside,perm⟩

private theorem subset_support {r s : Clause Nat} (sub : r ⊆ s) : support r ⊆ support s := by
  intro v used
  simp only [support,List.mem_toFinset] at used ⊢
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
  exact List.mem_map_of_mem (sub hl)

private theorem corner_witness {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (view : Arranged g ((padded f).relabel u))
    {q : Query} (hits : forces g q = true) (a b : Bool) :
    ∃ p ∈ f.zipIdx, ∃ s ∈ fill p,
      s.relabel u ⊆ corner q a b ∧ support (s.relabel u) = support (corner q a b) := by
  obtain ⟨r,hr,sub⟩ := (forces_exact _ _).mp hits a b
  obtain ⟨p,hp,s,hs,perm⟩ := padded_row view hr
  have ⟨ne,small,nd⟩ := shape _ (List.fst_mem_of_mem_zipIdx hp)
  have exactRow := fill_shape ne small nd s hs
  have renames : ((s.relabel u).map Prod.fst).Nodup := by
    simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst] using
      (exactRow.2.map u.injective)
  have kept : s.relabel u ⊆ corner q a b := fun _ seen => sub (perm.mem_iff.mpr seen)
  refine ⟨p,hp,s,hs,kept,Finset.eq_of_subset_of_card_le (subset_support kept) ?_⟩
  unfold support
  rw [List.toFinset_card_of_nodup renames]
  have sourceSize : ((s.relabel u).map Prod.fst).length = 3 := by
    simpa [Clause.relabel] using exactRow.1
  have goalSize : ((corner q a b).map Prod.fst).length = 3 := rfl
  rw [sourceSize,← goalSize]
  exact List.toFinset_card_le _

private theorem common_corner_literal {q : Query} {l : Lit}
    (off : l ∈ corner q false false) (on : l ∈ corner q true true) : l = q.1 := by
  simp only [corner,List.mem_cons,List.not_mem_nil,or_false] at off on
  rcases off with h | h | h
  · exact h
  · simpa [h] using on
  · simpa [h] using on

/-- Any square accepted in a rearranged, relabeled padded layer recovers a
source unit. The opposite corners already force this provenance. -/
theorem forces_source_unit {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : Shape f) (unique : UniqueWideSupport f)
    (view : Arranged g ((padded f).relabel u))
    {q : Query} (hits : forces g q = true) :
    ∃ l : Lit, [l] ∈ f ∧ q.1 = liftedLiteral u l := by
  obtain ⟨p,hp,r,hr,off,offSupport⟩ := corner_witness shape view hits false false
  obtain ⟨t,ht,s,hs,on,onSupport⟩ := corner_witness shape view hits true true
  have same : support (r.relabel u) = support (s.relabel u) := by
    rw [offSupport,onSupport]
    rfl
  have before : support r = support s := by
    ext v
    rw [← relabel_support u r,← relabel_support u s,same]
  have source := source_of_support shape unique hp ht hr hs before
  have fixed {l : Lit} (used : l ∈ p.1) : liftedLiteral u l = q.1 := by
    have fromR := subset_fill hr (List.mem_map_of_mem (f := visible) used)
    have fromS := subset_fill hs (List.mem_map_of_mem (f := visible) (source.mem_iff.mp used))
    exact common_corner_literal (off (List.mem_map_of_mem fromR)) (on (List.mem_map_of_mem fromS))
  have listed := List.fst_mem_of_mem_zipIdx hp
  have ⟨ne,_,nd⟩ := shape _ listed
  obtain ⟨r,i⟩ := p
  cases r with
  | nil => exact (ne rfl).elim
  | cons l rest =>
    have keep : liftedLiteral u l = q.1 := fixed (List.mem_cons_self ..)
    cases rest with
    | nil => exact ⟨l,listed,keep.symm⟩
    | cons k more =>
      have also : liftedLiteral u k = q.1 := fixed (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have equal := lifted_injective u (keep.trans also.symm)
      exact ((List.nodup_cons.mp (nd.of_map Prod.fst)).1
        (equal.symm ▸ List.mem_cons_self ..)).elim

theorem contract_units_exact {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : Shape f) (unique : UniqueWideSupport f)
    (view : Arranged g ((padded f).relabel u)) {l : Lit} :
    [l] ∈ contract g ↔ ∃ k : Lit, [k] ∈ f ∧ l = liftedLiteral u k := by
  constructor
  · intro used
    rcases List.mem_append.mp (List.mem_filter.mp used).1 with old | added
    · obtain ⟨p,hp,s,hs,perm⟩ := padded_row view old
      have ⟨ne,small,nd⟩ := shape _ (List.fst_mem_of_mem_zipIdx hp)
      have exactC := fill_shape ne small nd s hs
      have length : ([l] : Clause Nat).length = s.length := by
        simpa [Clause.relabel] using perm.length_eq
      rw [exactC.1] at length
      simp at length
    · obtain ⟨_,q,_,hits,equal⟩ := additions_member.mp added
      have lk := List.cons.inj equal |>.1
      obtain ⟨k,listed,origin⟩ := forces_source_unit u shape unique view hits
      exact ⟨k,listed,lk.trans origin⟩
  · rintro ⟨k,listed,rfl⟩
    exact padded_unit_recovery u view listed

private theorem lift_in_fill_iff (u : Nat ↪ Nat) {p : Entry} {s : Clause Nat}
    (used : s ∈ fill p) {l : Lit} : liftedLiteral u l ∈ s.relabel u ↔ l ∈ p.1 := by
  have relabelInj : Function.Injective (Prod.map u id : Lit → Lit) := by
    intro x y eq
    have names := congrArg (fun k : Lit => k.1) eq
    have signs := congrArg (fun k : Lit => k.2) eq
    exact Prod.ext (u.injective names) signs
  have visibleInj : Function.Injective visible := lifted_injective (Function.Embedding.refl Nat)
  change Prod.map u id (visible l) ∈ s.map (Prod.map u id) ↔ l ∈ p.1
  rw [List.mem_map_of_injective relabelInj]
  refine ⟨?_,fun source => subset_fill used (List.mem_map_of_mem source)⟩
  intro seen
  rcases p with ⟨r,i⟩
  have noLink (b : Bool) : visible l ≠ (link i,b) := by
    intro eq
    have names := congrArg (fun k : Lit => k.1) eq
    dsimp [visible,link] at names
    omega
  have noPad (b : Bool) : visible l ≠ (pad i,b) := by
    intro eq
    have names := congrArg (fun k : Lit => k.1) eq
    dsimp [visible,pad] at names
    omega
  have fixTail {xs : Clause Nat} {t : Clause Nat} (ht : t ∈ fork (link i) xs)
      (seen : visible l ∈ t) : visible l ∈ xs := by
    obtain ⟨b,rfl⟩ := fork_rows.mp ht
    exact (List.mem_cons.mp seen).resolve_left (noLink b)
  match r with
  | [] =>
    obtain rfl := List.mem_singleton.mp used
    exact (List.not_mem_nil seen).elim
  | [a] =>
    have pick {b : Bool} (side : s ∈ fork (link i) [(pad i,b),visible a]) : l ∈ [a] := by
      have tail := (List.mem_cons.mp (fixTail side seen)).resolve_left (noPad b)
      exact (List.mem_map_of_injective visibleInj).mp tail
    exact (List.mem_append.mp used).elim pick pick
  | [a,b] => exact (List.mem_map_of_injective visibleInj).mp (fixTail used seen)
  | a::b::c::cs =>
    obtain rfl := List.mem_singleton.mp used
    exact (List.mem_map_of_injective visibleInj).mp seen

/-- On the old rows, cleanup has a precise source-level criterion. It discards
exactly the packets whose source clause contains a signed source unit. -/
theorem contract_keeps_packet_iff {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : Shape f) (unique : UniqueWideSupport f)
    (view : Arranged g ((padded f).relabel u))
    {p : Entry} (hp : p ∈ f.zipIdx) {r s : Clause Nat}
    (hr : r ∈ g) (hs : s ∈ fill p) (perm : r.Perm (s.relabel u)) :
    r ∈ contract g ↔ ∀ l : Lit, [l] ∈ f → l ∉ p.1 := by
  have ⟨ne,small,nd⟩ := shape _ (List.fst_mem_of_mem_zipIdx hp)
  have exactRow := fill_shape ne small nd s hs
  have wide : ¬ r.length ≤ 1 := by
    have size : r.length = s.length := by simpa [Clause.relabel] using perm.length_eq
    rw [exactRow.1] at size
    omega
  let all := g ++ additions g
  have units (l : Lit) : l ∈ ChainMatching.Layout.units all ↔
      ∃ k : Lit, [k] ∈ f ∧ l = liftedLiteral u k := by
    rw [ChainMatching.Layout.units_exact,← contract_units_exact u shape unique view]
    change [l] ∈ all ↔ [l] ∈ ChainMatching.Layout.clean all
    simp [ChainMatching.Layout.clean,ChainMatching.Layout.keep]
  have keep : r ∈ contract g ↔ ∀ l ∈ r, l ∉ ChainMatching.Layout.units all := by
    change r ∈ all.filter (ChainMatching.Layout.keep (ChainMatching.Layout.units all)) ↔ _
    have original : r ∈ all := List.mem_append_left _ hr
    simp [original,ChainMatching.Layout.keep,wide]
  rw [keep]
  constructor
  · intro avoids l hunit used
    have raw := (lift_in_fill_iff u hs).mpr used
    exact avoids (liftedLiteral u l) (perm.mem_iff.mpr raw) ((units _).mpr ⟨l,hunit,rfl⟩)
  · rintro avoids l hrow hunit
    obtain ⟨k,listed,rfl⟩ := (units _).mp hunit
    exact avoids k listed ((lift_in_fill_iff u hs).mp (perm.mem_iff.mp hrow))

/-- Describe the contracted formula by the origin of each surviving clause. -/
theorem contract_rows_exact {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : Shape f) (unique : UniqueWideSupport f)
    (view : Arranged g ((padded f).relabel u)) {r : Clause Nat} :
    r ∈ contract g ↔
      (∃ l : Lit, [l] ∈ f ∧ r = [liftedLiteral u l]) ∨
      (r ∈ g ∧ ∃ p ∈ f.zipIdx, ∃ s ∈ fill p,
        r.Perm (s.relabel u) ∧ ∀ l : Lit, [l] ∈ f → l ∉ p.1) := by
  constructor
  · intro kept
    rcases List.mem_append.mp (List.mem_filter.mp kept).1 with old | added
    · obtain ⟨p,hp,s,hs,perm⟩ := padded_row view old
      exact .inr ⟨old,p,hp,s,hs,perm,(contract_keeps_packet_iff u shape unique view hp old hs perm).mp kept⟩
    · obtain ⟨_,q,_,hits,eq⟩ := additions_member.mp added
      obtain ⟨l,listed,origin⟩ := forces_source_unit u shape unique view hits
      exact .inl ⟨l,listed,eq.trans (congrArg (fun k => [k]) origin)⟩
  · rintro (⟨l,listed,rfl⟩ | ⟨old,p,hp,s,hs,form,avoids⟩)
    · exact padded_unit_recovery u view listed
    · exact (contract_keeps_packet_iff u shape unique view hp old hs form).mpr avoids

end CanonicalResidual.CompanionSquare
