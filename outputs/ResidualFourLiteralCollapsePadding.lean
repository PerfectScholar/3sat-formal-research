import ResidualFourLiteralCollapseScope
import ResidualFourLiteralCollapsePaddingTable

/-! Every padded variable belongs to a block that leaves a wide row after the paired-pivot scan. -/
namespace CanonicalResidual.FourLiteralCollapse.Padding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open DenseLinearPadding (home localName lift)
open TwoPivotScope (Scoped Foreign ForeignPair)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

set_option maxHeartbeats 1350000

def gadget (v : Nat) : CNF Nat := PaddingTable.table.relabel (localName v)

def names (v : Nat) : Finset Nat := (Finset.range 9).image (localName v)

def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap gadget

private theorem home_inj : Function.Injective home := by intro u v h; unfold home at h; omega

private theorem local_inj (v : Nat) : Function.Injective (localName v) :=
  fun _ _ h => Nat.add_left_cancel h

private theorem different_blocks {u v : Nat} (ne : u ≠ v) {l : Nat}
    (lu : l ∈ names u) (lv : l ∈ names v) : False := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp lu
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp lv
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  unfold localName home at eq
  exact ne (by omega)

private theorem home_inside {u v : Nat} (found : home u ∈ names v) : u = v := by
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp found
  have small := Finset.mem_range.mp hk
  unfold localName home at eq
  omega

theorem gadget_scoped (v : Nat) : ∀ r ∈ gadget v,Scoped (↑(names v) : Set Nat) r := by
  intro r used l hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact Finset.mem_image.mpr ⟨p.1,Finset.mem_range.mpr (PaddingTable.range hc hp),rfl⟩

private theorem block_support {v : Nat} {r : Row} (hr : r ∈ gadget v) : support r ⊆ names v := by
  intro w h
  obtain ⟨l,hl,rfl⟩ := support_mem.mp h
  exact gadget_scoped v r hr l hl

private theorem root_support {f : CNF Nat} {r : Row} (hr : r ∈ f.relabel home) {w : Nat}
    (used : w ∈ support r) : ∃ v ∈ f.distinctVars,w = home v := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at used
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp used
  obtain ⟨⟨x,b⟩,hx,same⟩ := support_mem.mp hv
  change x = v at same
  subst x
  exact ⟨v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,b,hx⟩),rfl⟩

private theorem root_overlap {f : CNF Nat} {r : Row} (hr : r ∈ f.relabel home) (v : Nat) :
    ((support r) ∩ names v).card ≤ 1 := by
  have contain : support r ∩ names v ⊆ {home v} := by
    intro w hw
    obtain ⟨u,_,rfl⟩ := root_support hr (Finset.mem_inter.mp hw).1
    exact Finset.mem_singleton.mpr (congrArg home (home_inside (Finset.mem_inter.mp hw).2))
  simpa using Finset.card_le_card contain

theorem pad_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
  have main := relabel_linear shape home_inj
  have branch (v : Nat) : HornPair.LinearThree (gadget v) := relabel_linear PaddingTable.table_linear (local_inj v)
  have cross {v : Nat} {r s : Row} (hr : r ∈ f.relabel home) (hs : s ∈ gadget v) :
      (support r ∩ support s).card ≤ 1 :=
    (Finset.card_le_card (fun _ h => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp h).1,block_support hs (Finset.mem_inter.mp h).2⟩)).trans (root_overlap hr v)
  constructor
  · intro r used
    rcases List.mem_append.mp used with left | right
    · exact main.1 r left
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp right
      exact (branch v).1 r inside
  · intro r hr s hs different
    rcases List.mem_append.mp hr with a | a <;> rcases List.mem_append.mp hs with b | b
    · exact main.2 r a s b different
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp b
      exact cross a inside
    · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp a
      rw [Finset.inter_comm]
      exact cross b inside
    · obtain ⟨u,_,first⟩ := List.mem_flatMap.mp a
      obtain ⟨v,_,second⟩ := List.mem_flatMap.mp b
      by_cases same : u = v
      · subst v
        exact (branch u).2 r first s second different
      · have apart : Disjoint (support r) (support s) := Finset.disjoint_left.mpr fun _ p q =>
          different_blocks same (block_support first p) (block_support second q)
        simp [Finset.disjoint_iff_inter_eq_empty.mp apart]

theorem pad_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same] at good
    exact good.1
  · intro good
    have root (v : Nat) : lift a (home v) = a v := by
      have remainder : home v % 16 = 0 := by unfold home; omega
      have quotient : home v / 16 = v := by unfold home; omega
      simp [lift,remainder,quotient]
    have eq : lift a ∘ home = a := funext root
    refine ⟨lift a,eq,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,eq]
    refine ⟨good,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp inside
    rw [Clause.eval_relabel]
    have source := (CNF.eval_eq_true_iff ..).mp (PaddingTable.root_extends (a v)) c hc
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp source
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    have small := PaddingTable.range hc hl
    by_cases zero : l.1 = 0
    · simpa [Function.comp_def,localName,zero,root] using yes
    · have tag : (localName v l.1) % 16 ≠ 0 := by unfold localName home; omega
      simpa [Function.comp_def,lift,tag,zero] using yes

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,good⟩
    exact ⟨b ∘ home,(pad_pointwise f _).mp ⟨b,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,yes⟩ := (pad_pointwise f a).mpr good
    exact ⟨b,yes⟩

theorem own {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) : gadget v ⊆ pad f :=
  fun _ used => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,used⟩)

theorem name_owner {f : CNF Nat} {x : Nat} (hx : x ∈ (pad f).vars) :
    ∃ v ∈ f.distinctVars,x ∈ names v := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hx
  rcases List.mem_append.mp hr with source | extra
  · obtain ⟨v,hv,rfl⟩ := root_support source (support_mem.mpr ⟨(x,b),lit,rfl⟩)
    exact ⟨v,hv,Finset.mem_image.mpr ⟨0,by decide,by simp [localName]⟩⟩
  · obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp extra
    exact ⟨v,hv,gadget_scoped v r inside (x,b) lit⟩

private theorem foreign_pair_of_cards {S : Finset Nat} {r : Row} (wide : 3 ≤ (support r).card)
    (small : (support r ∩ S).card ≤ 1) : ForeignPair (↑S : Set Nat) r := by
  have size := Finset.card_sdiff_add_card_inter (support r) S
  have plenty : 1 < (support r \ S).card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp plenty
  obtain ⟨l,hl,eq⟩ := support_mem.mp (Finset.mem_sdiff.mp hx).1
  obtain ⟨m,hm,other⟩ := support_mem.mp (Finset.mem_sdiff.mp hy).1
  exact ⟨l,hl,m,hm,by simpa [eq] using (Finset.mem_sdiff.mp hx).2,
    by simpa [other] using (Finset.mem_sdiff.mp hy).2,fun e => ne (eq.symm.trans (e.trans other))⟩

theorem pad_separated {f : CNF Nat} (shape : HornPair.LinearThree f) (v : Nat) :
    ∀ r ∈ pad f,r ∈ gadget v ∨ ForeignPair (↑(names v) : Set Nat) r := by
  intro r used
  rcases List.mem_append.mp used with source | extra
  · have width := (relabel_linear shape home_inj).1 r source
    exact .inr (foreign_pair_of_cards width.2.ge (root_overlap source v))
  · obtain ⟨u,_,inside⟩ := List.mem_flatMap.mp extra
    by_cases same : u = v
    · subst u
      exact .inl inside
    · have cross : Disjoint (support r) (names v) := Finset.disjoint_left.mpr fun _ p q =>
        different_blocks same (block_support inside p) q
      have width := (relabel_linear PaddingTable.table_linear (local_inj u)).1 r inside
      exact .inr (foreign_pair_of_cards width.2.ge (by simp [Finset.disjoint_iff_inter_eq_empty.mp cross]))

private theorem pad_nodup {f : CNF Nat} (shape : HornPair.LinearThree f) : ∀ r ∈ pad f,r.Nodup := by
  intro r used
  obtain ⟨width,names⟩ := (pad_linear shape).1 r used
  have card : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    rw [List.length_map,width]
    exact names
  have noRepeat : (r.map Prod.fst).Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp card
  exact noRepeat.of_map _

private theorem first_witness (v : Nat) {k : Nat} (hk : k < 9) :
    ∃ r ∈ TwoPivotScope.step (localName v k) (gadget v),UniqueWidthFour (TwoPivotScope.step (localName v k) (gadget v)) r := by
  obtain ⟨r,used,width,unique⟩ := PaddingTable.one_witness hk
  have commute : TwoPivotScope.step (localName v k) (gadget v) = (TwoPivotScope.step k PaddingTable.table).relabel (localName v) :=
    TwoPivotScope.relabel_step (local_inj v) _ _
  rw [commute]
  refine ⟨r.relabel (localName v),List.mem_map_of_mem used,⟨by simpa [Clause.relabel] using width,?_⟩⟩
  intro s seen same
  obtain ⟨raw,present,rfl⟩ := List.mem_map.mp seen
  rw [support_relabel,support_relabel,Finset.image_inj (local_inj v)] at same
  rw [unique raw present same]

private theorem second_witness (v : Nat) {k j : Nat} (hk : k < 9) (hj : j < 9) (apart : k ≠ j) :
    ∃ r ∈ TwoPivotScope.step (localName v j) (TwoPivotScope.step (localName v k) (gadget v)),5 ≤ r.length := by
  obtain ⟨r,used,width⟩ := PaddingTable.twice_wide hk hj apart
  unfold gadget
  rw [TwoPivotScope.relabel_step (local_inj v),TwoPivotScope.relabel_step (local_inj v)]
  exact ⟨r.relabel (localName v),List.mem_map_of_mem used,by simpa [Clause.relabel] using width⟩

private theorem retain_scoped_width {S : Set Nat} {part whole : CNF Nat}
    (fits : ∀ r ∈ part,Scoped S r) (included : part ⊆ whole)
    (separated : ∀ r ∈ whole,r ∈ part ∨ Foreign S r)
    (clean : ∀ r ∈ whole,r.Nodup) {r : Row} (used : r ∈ part) (unique : UniqueWidthFour part r) :
    ∃ s ∈ compact whole,4 ≤ s.length := by
  have globallyUnique : UniqueWidthFour whole r := by
    refine ⟨unique.1,?_⟩
    intro s hs eq
    rcases separated s hs with inPart | extra
    · exact unique.2 s inPart eq
    · obtain ⟨l,hl,off⟩ := extra
      have inSupport : l.1 ∈ support r := eq ▸ support_mem.mpr ⟨l,hl,rfl⟩
      obtain ⟨a,ha,name⟩ := support_mem.mp inSupport
      exact (off (name ▸ fits r used a ha)).elim
  obtain ⟨s,hs,hwidth⟩ := compact_keeps_unique (included used) (clean r (included used)) globallyUnique
  exact ⟨s,hs,hwidth.ge⟩

theorem scope_wide {f localCNF : CNF Nat} {S : Set Nat} {p q : Nat} (cell : p ∈ S)
    (places : localCNF ⊆ f) (fitsLocal : ∀ r ∈ localCNF,Scoped S r)
    (separatedLocal : ∀ r ∈ f,r ∈ localCNF ∨ ForeignPair S r) (nodup : ∀ r ∈ f,r.Nodup)
    (one : ∃ r ∈ TwoPivotScope.step p localCNF,UniqueWidthFour (TwoPivotScope.step p localCNF) r)
    (two : q ∈ S → p ≠ q → ∃ r ∈ TwoPivotScope.step q (TwoPivotScope.step p localCNF),5 ≤ r.length) :
    ∃ r ∈ projected f p q,4 ≤ r.length := by
  let part := TwoPivotScope.step p localCNF
  let first := TwoPivotScope.step p f
  let whole := TwoPivotScope.step q first
  have included : part ⊆ first := TwoPivotScope.monotone places
  have fits : ∀ r ∈ part,Scoped S r := TwoPivotScope.scoped_step fitsLocal p
  have apart : ∀ r ∈ first,r ∈ part ∨ ForeignPair S r := TwoPivotScope.inside_step cell separatedLocal
  have clean : ∀ r ∈ whole,r.Nodup := TwoPivotScope.duplicate_free (TwoPivotScope.duplicate_free nodup p) q
  change ∃ r ∈ compact whole,4 ≤ r.length
  by_cases same : p = q
  · have absent : q ∉ first.vars := same ▸ BoundedPivot.output_notMem (f,p)
    obtain ⟨r,hr,witness⟩ := one
    have keep : part ⊆ whole := fun s hs => (TwoPivotScope.absent absent s).mpr (included hs)
    have separated (s : Row) (hs : s ∈ whole) : s ∈ part ∨ Foreign S s := by
      rcases apart s ((TwoPivotScope.absent absent s).mp hs) with near | ⟨l,hl,_,_,off,_,_⟩
      · exact .inl near
      · exact .inr ⟨l,hl,off⟩
    exact retain_scoped_width fits keep separated clean hr witness
  by_cases qInside : q ∈ S
  · obtain ⟨r,localWide,width⟩ := two qInside same
    have used : r ∈ whole := TwoPivotScope.monotone included localWide
    obtain ⟨s,hs,size⟩ := compact_keeps_wide used (clean r used) width
    exact ⟨s,hs,by omega⟩
  · obtain ⟨r,hr,witness⟩ := one
    have separated : ∀ r ∈ whole,r ∈ part ∨ Foreign S r := TwoPivotScope.outside_step qInside fits apart
    have keep : part ⊆ whole := fun s hs => TwoPivotScope.step_mem.mpr (.inl ⟨included hs,
      fun l hl eq => qInside (eq ▸ fits s hs l hl)⟩)
    exact retain_scoped_width fits keep separated clean hr witness

theorem pad_pair_wide {f : CNF Nat} (shape : HornPair.LinearThree f) {p q : Nat}
    (hp : p ∈ (pad f).vars) : ∃ r ∈ projected (pad f) p q,4 ≤ r.length := by
  obtain ⟨v,hv,cell⟩ := name_owner hp
  obtain ⟨k,bound,pNamed⟩ := Finset.mem_image.mp cell
  have hk := Finset.mem_range.mp bound
  apply scope_wide (S := (↑(names v) : Set Nat)) cell (own hv) (gadget_scoped v) (pad_separated shape v) (pad_nodup shape)
  · simpa only [← pNamed] using first_witness v hk
  · intro qInside different
    obtain ⟨j,boundJ,qNamed⟩ := Finset.mem_image.mp qInside
    have apart : k ≠ j := fun heq => different (pNamed.symm.trans (heq.symm ▸ qNamed))
    simpa only [pNamed,qNamed] using second_witness v hk (Finset.mem_range.mp boundJ) apart

theorem declines_of_wide {f : CNF Nat}
    (wide : ∀ p q, p ∈ f.vars → ∃ r ∈ projected f p q,4 ≤ r.length) : pick f = none := by
  cases found : pick f with
  | none => rfl
  | some candidate =>
    obtain ⟨p,q⟩ := candidate
    have tried := List.mem_of_find?_eq_some found
    obtain ⟨v,hv,right⟩ := List.mem_flatMap.mp tried
    have eq : v = p := by
      obtain ⟨w,_,eq⟩ := List.mem_map.mp right
      exact congrArg Prod.fst eq
    have hp := CNF.mem_distinctVars.mp (eq ▸ hv)
    obtain ⟨r,seen,width⟩ := wide p q hp
    have admissible := List.find?_some (p := admits f) found
    have narrow := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp admissible).2 r seen)
    omega

theorem pad_declines {f : CNF Nat} (shape : HornPair.LinearThree f) : pick (pad f) = none :=
  declines_of_wide (fun _ _ => pad_pair_wide shape)

theorem pad_fixed {f : CNF Nat} (shape : HornPair.LinearThree f) : reduce (pad f) = pad f := by
  simp only [reduce,pad_declines shape,Option.elim_none]

end CanonicalResidual.FourLiteralCollapse.Padding
