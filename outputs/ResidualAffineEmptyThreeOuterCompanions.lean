import ResidualAffineEmptyThreeEncoding
import ResidualCompanionCollapse
import ResidualChainMatchingLayoutView

namespace CanonicalResidual.AffineEmptyThreeEncoding.OuterCompanions

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged row_forward row_back)
open ThreeLiteralClosure (alphabet alphabet_contains ordered in_ordered)
open BoundedInputResolution (opposite without)

set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

private abbrev Lit := Literal Nat

def external (u : Nat ↪ Nat) (p : Entry) (k : Nat) : Lit :=
  Prod.map u id (read p.1 k)

def carrier (u : Nat ↪ Nat) (p : Entry) (kind : Option Bool) : Lit :=
  (u (link p.2),kind.isNone)

def padding (u : Nat ↪ Nat) (p : Entry) (b : Bool) : Lit := (u (pad p.2),b)

/-- The sign of the carrier distinguishes the original left and right rows. -/
def row (u : Nat ↪ Nat) (p : Entry) : Option Bool → Clause Nat
  | none => [external u p 0,external u p 1,carrier u p none]
  | some b => [carrier u p (some b),external u p 2,padding u p b]

def shortRight (u : Nat ↪ Nat) (p : Entry) : Clause Nat :=
  [carrier u p (some false),external u p 2]

theorem external_ne_carrier (u : Nat ↪ Nat) (p q : Entry) (k : Nat) :
    (external u p k).1 ≠ u (link q.2) := by
  intro same
  have h := u.injective same
  dsimp [external,read,visible,link] at h
  omega

private theorem external_ne_padding (u : Nat ↪ Nat) (p q : Entry) (k : Nat) :
    (external u p k).1 ≠ u (pad q.2) := by
  intro same
  have h := u.injective same
  dsimp [external,read,visible,pad] at h
  omega

private theorem carrier_ne_padding (u : Nat ↪ Nat) (p q : Entry) :
    u (link p.2) ≠ u (pad q.2) := by
  intro same
  have h := u.injective same
  dsimp [link,pad] at h
  omega

private theorem carrier_mem (u : Nat ↪ Nat) (p : Entry) (kind : Option Bool) :
    carrier u p kind ∈ row u p kind := by cases kind <;> simp [row]

theorem carrier_owner {u : Nat ↪ Nat} {p q : Entry} {b : Bool} {kind : Option Bool}
    (seen : (u (link p.2),b) ∈ row u q kind) : p.2 = q.2 ∧ b = kind.isNone := by
  have splitCarrier (sign : Bool) (same : (u (link p.2),b) = (u (link q.2),sign)) :
      p.2 = q.2 ∧ b = sign := by
    have h := u.injective (congrArg Prod.fst same)
    dsimp [link] at h
    exact ⟨by omega,congrArg Prod.snd same⟩
  cases kind with
  | none =>
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with first | second | last
    · exact (external_ne_carrier u q p 0 (congrArg Prod.fst first.symm)).elim
    · exact (external_ne_carrier u q p 1 (congrArg Prod.fst second.symm)).elim
    · exact splitCarrier true last
  | some sign =>
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with first | second | last
    · exact splitCarrier false first
    · exact (external_ne_carrier u q p 2 (congrArg Prod.fst second.symm)).elim
    · exact (carrier_ne_padding u p q (congrArg Prod.fst last)).elim

private theorem padding_absent_left (u : Nat ↪ Nat) (p q : Entry) (b : Bool) :
    padding u p b ∉ row u q none := by
  simp only [row,List.mem_cons,List.not_mem_nil,or_false]
  rintro (first | second | last)
  · exact external_ne_padding u q p 0 (congrArg Prod.fst first.symm)
  · exact external_ne_padding u q p 1 (congrArg Prod.fst second.symm)
  · exact carrier_ne_padding u q p (congrArg Prod.fst last.symm)

theorem same_entry {f : CNF Nat} {p q : Entry} (hp : p ∈ f.zipIdx)
    (hq : q ∈ f.zipIdx) (same : p.2 = q.2) : p = q := by
  rcases p with ⟨r,i⟩
  rcases q with ⟨s,j⟩
  cases same
  have a := List.mk_mem_zipIdx_iff_getElem?.mp hp
  have b := List.mk_mem_zipIdx_iff_getElem?.mp hq
  rw [a,Option.some.injEq] at b
  cases b
  rfl

private theorem without_mem {l k : Lit} {r : Clause Nat} :
    k ∈ without l r ↔ k ∈ r ∧ k ≠ l := by simp [without,bne_iff_ne]

private theorem opposite_fst (l : Lit) : (opposite l).1 = l.1 := rfl

private theorem opposite_ne (l : Lit) : opposite l ≠ l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [opposite]

private theorem left_no_flip {p : Entry} (shape : p.1.IsExactThreeDistinct)
    {u : Nat ↪ Nat} {l : Lit} (used : l ∈ row u p none) :
    opposite l ∉ row u p none := by
  have apart : (external u p 0).1 ≠ (external u p 1).1 := by
    rcases p with ⟨r,i⟩
    obtain ⟨a,b,c,rfl,distinct⟩ := Clause.isExactThreeDistinct_iff.mp shape
    intro same
    have h := u.injective same
    change 2*a.1 = 2*b.1 at h
    exact distinct.1 (by omega)
  have nd : ((row u p none).map Prod.fst).Nodup := by
    simp [row,carrier,apart,external_ne_carrier]
  intro flip
  exact opposite_ne l (List.inj_on_of_nodup_map nd flip used (opposite_fst l))

/-- The private carrier forces all complementary erased pairs to be the two
right rows of a single packet. This is a statement about literal membership. -/
private theorem paired_packet {f : CNF Nat} (shape : f.IsExactThreeDistinct) {u : Nat ↪ Nat}
    {p q : Entry} (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx)
    {kind other : Option Bool} {l : Lit}
    (used : l ∈ row u p kind) (flipped : opposite l ∈ row u q other)
    (same : ∀ k : Lit, k ∈ without l (row u p kind) ↔
      k ∈ without (opposite l) (row u q other)) :
    ∃ b, kind = some b ∧ l = padding u p b := by
  by_cases isCarrier : l = carrier u p kind
  · have seen : (u (link p.2),!kind.isNone) ∈ row u q other := by
      simpa only [isCarrier,carrier,opposite] using flipped
    have ⟨_,different⟩ := carrier_owner (p := p) seen
    cases kind with
    | none =>
      cases other with
      | none => simp at different
      | some b =>
        have keep : padding u q b ∈ without (opposite l) (row u q (some b)) := by
          refine without_mem.mpr ⟨by simp [row],?_⟩
          intro eq
          exact carrier_ne_padding u p q (by
            simpa only [isCarrier,carrier,opposite,padding] using (congrArg Prod.fst eq.symm))
        exact (padding_absent_left u q p b (without_mem.mp ((same _).mpr keep)).1).elim
    | some b =>
      cases other with
      | some c => simp at different
      | none =>
        have keep : padding u p b ∈ without l (row u p (some b)) := by
          refine without_mem.mpr ⟨by simp [row],?_⟩
          intro eq
          exact carrier_ne_padding u p p (by
            simpa only [isCarrier,carrier,padding] using (congrArg Prod.fst eq.symm))
        exact (padding_absent_left u p q b (without_mem.mp ((same _).mp keep)).1).elim
  · have keep := without_mem.mpr ⟨carrier_mem u p kind,Ne.symm isCarrier⟩
    have shared := (without_mem.mp ((same _).mp keep)).1
    have ⟨owner,sign⟩ := carrier_owner (p := p) shared
    have pq := same_entry hp hq owner
    subst q
    cases kind with
    | none =>
      cases other with
      | none => exact (left_no_flip (shape _ (List.fst_mem_of_mem_zipIdx hp)) used flipped).elim
      | some c => simp at sign
    | some b =>
      cases other with
      | none => simp at sign
      | some c =>
        simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with h | h | h
        · exact (isCarrier h).elim
        · exfalso
          have flip : opposite (external u p 2) ∈ row u p (some c) := h ▸ flipped
          simp only [row,List.mem_cons,List.not_mem_nil,or_false] at flip
          rcases flip with first | second | last
          · exact external_ne_carrier u p p 2 (congrArg Prod.fst first)
          · exact opposite_ne _ second
          · exact external_ne_padding u p p 2 (congrArg Prod.fst last)
        · exact ⟨b,rfl,h⟩

private theorem row_mem {f : CNF Nat} {p : Entry} (hp : p ∈ f.zipIdx)
    (u : Nat ↪ Nat) (kind : Option Bool) : row u p kind ∈ (encode f).relabel u := by
  apply List.mem_map.mpr
  refine ⟨row (Function.Embedding.refl Nat) p kind,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨p,hp,?_⟩
    cases kind with
    | none => exact .head _
    | some b => cases b <;> simp [packet,right,row,external,padding,carrier,read,visible]
  · cases kind <;> rfl

private theorem row_cases {f : CNF Nat} {u : Nat ↪ Nat} {r : Clause Nat}
    (hr : r ∈ (encode f).relabel u) :
    ∃ p ∈ f.zipIdx, ∃ kind, r = row u p kind := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp hs
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨p,hp,none,rfl⟩
  · exact ⟨p,hp,some true,rfl⟩
  · exact ⟨p,hp,some false,rfl⟩

private theorem order_congr {r s a : Clause Nat} (same : ∀ l, l ∈ r ↔ l ∈ s) :
    ordered a r = ordered a s := by
  apply List.filter_congr
  intro l _
  exact Bool.eq_iff_iff.mpr ((List.contains_iff_mem).trans ((same l).trans List.contains_iff_mem.symm))

theorem supported {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx) (kind : Option Bool) :
    row u p kind ⊆ alphabet g := by
  obtain ⟨r,hr,perm⟩ := row_back view (row_mem hp u kind)
  intro l used
  exact alphabet_contains hr (perm.mem_iff.mpr used)

private theorem ordered_row_mem {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx) (kind : Option Bool) :
    ordered (alphabet g) (row u p kind) ∈ FourLiteralCollapse.normal g := by
  obtain ⟨r,hr,perm⟩ := row_back view (row_mem hp u kind)
  exact List.mem_map.mpr ⟨r,hr,order_congr (fun _ => perm.mem_iff)⟩

private theorem ordered_row_cases {f g : CNF Nat} {u : Nat ↪ Nat} {r : Clause Nat}
    (view : Arranged g ((encode f).relabel u)) (hr : r ∈ FourLiteralCollapse.normal g) :
    ∃ p ∈ f.zipIdx, ∃ kind, r = ordered (alphabet g) (row u p kind) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,perm⟩ := row_forward view hs
  obtain ⟨p,hp,kind,rfl⟩ := row_cases ht
  exact ⟨p,hp,kind,order_congr (fun _ => perm.mem_iff)⟩

theorem ordered_row_literals {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx)
    (kind : Option Bool) (l : Lit) :
    l ∈ ordered (alphabet g) (row u p kind) ↔ l ∈ row u p kind :=
  in_ordered.trans ⟨And.right,fun used => ⟨supported view hp kind used,used⟩⟩

theorem partner_spec {g : CNF Nat} {r : Clause Nat} {l : Lit} :
    CompanionCollapse.partner (CompanionCollapse.marks g) r l = true ↔
      ∃ s ∈ g, opposite l ∈ s ∧ without (opposite l) s = without l r := by
  rw [CompanionCollapse.partner,List.contains_iff_mem]
  constructor
  · intro hit
    obtain ⟨s,hs,mark⟩ := List.mem_flatMap.mp hit
    obtain ⟨k,hk,equal⟩ := List.mem_map.mp mark
    change (without k s,k) = (without l r,opposite l) at equal
    obtain ⟨eq,rfl⟩ := Prod.mk.injEq .. |>.mp equal
    exact ⟨s,hs,hk,eq⟩
  · rintro ⟨s,hs,hk,eq⟩
    exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨opposite l,hk,by
      change (without (opposite l) s,opposite l) = (without l r,opposite l)
      rw [eq]⟩⟩

theorem partner_only_padding {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) {kind : Option Bool} {l : Lit}
    (used : l ∈ ordered (alphabet g) (row u p kind))
    (hit : CompanionCollapse.partner (CompanionCollapse.marks (FourLiteralCollapse.normal g))
      (ordered (alphabet g) (row u p kind)) l = true) :
    ∃ b, kind = some b ∧ l = padding u p b := by
  obtain ⟨s,hs,ks,eq⟩ := partner_spec.mp hit
  obtain ⟨q,hq,other,rfl⟩ := ordered_row_cases view hs
  apply paired_packet shape hp hq ((ordered_row_literals view hp kind l).mp used)
    ((ordered_row_literals view hq other _).mp ks)
  intro k
  have first : k ∈ without l (ordered (alphabet g) (row u p kind)) ↔
      k ∈ without l (row u p kind) := by
    simp only [without_mem,ordered_row_literals view hp]
  have second : k ∈ without (opposite l) (ordered (alphabet g) (row u q other)) ↔
      k ∈ without (opposite l) (row u q other) := by
    simp only [without_mem,ordered_row_literals view hq]
  exact first.symm.trans (eq ▸ second)

private theorem short_right_erase (u : Nat ↪ Nat) (p : Entry) (b : Bool) :
    without (padding u p b) (row u p (some b)) = shortRight u p := by
  have first : carrier u p (some b) ≠ padding u p b := by
    intro eq
    exact carrier_ne_padding u p p (congrArg Prod.fst eq)
  have second : external u p 2 ≠ padding u p b := by
    intro eq
    exact external_ne_padding u p p 2 (congrArg Prod.fst eq)
  have keepCarrier := bne_iff_ne.mpr first
  have keepExternal := bne_iff_ne.mpr second
  change without (padding u p b) [carrier u p (some b),external u p 2,padding u p b] =
    [carrier u p (some b),external u p 2]
  simp [without,keepCarrier,keepExternal]

theorem erase_ordered (a r : Clause Nat) (l : Lit) :
    without l (ordered a r) = ordered a (without l r) := by
  simp only [without,ordered,List.filter_filter]
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,List.contains_iff_mem,List.contains_iff_mem,List.mem_filter]
  tauto

private theorem right_partner {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (view : Arranged g ((encode f).relabel u)) (hp : p ∈ f.zipIdx) (b : Bool) :
    CompanionCollapse.partner (CompanionCollapse.marks (FourLiteralCollapse.normal g))
      (ordered (alphabet g) (row u p (some b))) (padding u p b) = true := by
  have flip : opposite (padding u p b) = padding u p (!b) := rfl
  refine partner_spec.mpr ⟨_,ordered_row_mem view hp (some (!b)),?_,?_⟩
  · rw [flip,ordered_row_literals view hp]
    simp [row]
  · rw [flip,erase_ordered,erase_ordered,short_right_erase,short_right_erase]

private theorem shorten_left {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) :
    CompanionCollapse.shorten (CompanionCollapse.marks (FourLiteralCollapse.normal g))
      (ordered (alphabet g) (row u p none)) = ordered (alphabet g) (row u p none) := by
  unfold CompanionCollapse.shorten
  have no := @partner_only_padding f g u p shape view hp none
  have missing : (ordered (alphabet g) (row u p none)).find?
      (CompanionCollapse.partner (CompanionCollapse.marks (FourLiteralCollapse.normal g))
        (ordered (alphabet g) (row u p none))) = none := by
    apply List.find?_eq_none.mpr
    intro l used hit
    obtain ⟨b,h,_⟩ := no used hit
    contradiction
  rw [missing]
  rfl

private theorem shorten_right {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) (b : Bool) :
    CompanionCollapse.shorten (CompanionCollapse.marks (FourLiteralCollapse.normal g))
      (ordered (alphabet g) (row u p (some b))) = ordered (alphabet g) (shortRight u p) := by
  unfold CompanionCollapse.shorten
  cases found : (ordered (alphabet g) (row u p (some b))).find?
      (CompanionCollapse.partner (CompanionCollapse.marks (FourLiteralCollapse.normal g))
        (ordered (alphabet g) (row u p (some b)))) with
  | none =>
    exact ((List.find?_eq_none.mp found) _ ((ordered_row_literals view hp _ _).mpr
      (by simp [row])) (right_partner view hp b)).elim
  | some l =>
    obtain ⟨c,same,del⟩ := partner_only_padding shape view hp (List.mem_of_find?_eq_some found)
      (List.find?_some found)
    cases same
    simp only [Option.elim_some,del,erase_ordered,short_right_erase]

theorem partner_exact {f g : CNF Nat} {u : Nat ↪ Nat} {p : Entry}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    (hp : p ∈ f.zipIdx) {kind : Option Bool} {l : Lit}
    (used : l ∈ ordered (alphabet g) (row u p kind)) :
    CompanionCollapse.partner (CompanionCollapse.marks (FourLiteralCollapse.normal g))
      (ordered (alphabet g) (row u p kind)) l = true ↔
    ∃ b, kind = some b ∧ l = padding u p b := by
  refine ⟨partner_only_padding shape view hp used,?_⟩
  rintro ⟨b,rfl,rfl⟩
  exact right_partner view hp b

/-- The existing collapse pass keeps the left row and merges the two right rows
of every packet, for any injective renaming and arbitrary row and literal permutations. -/
theorem collapse_rows {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : f.IsExactThreeDistinct) (view : Arranged g ((encode f).relabel u))
    {r : Clause Nat} :
    r ∈ CompanionCollapse.collapse g ↔ ∃ p ∈ f.zipIdx,
      r = ordered (alphabet g) (row u p none) ∨
      r = ordered (alphabet g) (shortRight u p) := by
  simp only [CompanionCollapse.collapse,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨p,hp,kind,rfl⟩ := ordered_row_cases view hs
    cases kind with
    | none => exact ⟨p,hp,.inl (shorten_left shape view hp)⟩
    | some b => exact ⟨p,hp,.inr (shorten_right shape view hp b)⟩
  · rintro ⟨p,hp,rfl | rfl⟩
    · exact ⟨_,ordered_row_mem view hp none,shorten_left shape view hp⟩
    · exact ⟨_,ordered_row_mem view hp (some false),shorten_right shape view hp false⟩

end CanonicalResidual.AffineEmptyThreeEncoding.OuterCompanions
