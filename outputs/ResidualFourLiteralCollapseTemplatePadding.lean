import ResidualFourLiteralCollapsePadding

/-! Reuse the placement and width argument with any locally certified nine-name block. -/
namespace CanonicalResidual.FourLiteralCollapse.TemplatePadding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open DenseLinearPadding (home localName)
open TwoPivotScope (Scoped ForeignPair)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

set_option maxHeartbeats 1350000

structure Template where
  table : CNF Nat
  value : Nat → Bool
  linear : HornPair.LinearThree table
  range : ∀ {r : Row}, r ∈ table → ∀ {l : Literal Nat}, l ∈ r → l.1 < 9
  root_extends : ∀ b : Bool, table.eval (fun v => if v = 0 then b else value v) = true
  first : ∀ {p : Nat}, p < 9 → ∃ r ∈ TwoPivotScope.step p table, UniqueWidthFour (TwoPivotScope.step p table) r
  twice : ∀ {p q : Nat}, p < 9 → q < 9 → p ≠ q →
    ∃ r ∈ TwoPivotScope.step q (TwoPivotScope.step p table),5 ≤ r.length

abbrev names := Padding.names

def gadget (T : Template) (v : Nat) : CNF Nat := T.table.relabel (localName v)

def pad (T : Template) (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap (gadget T)

def lift (T : Template) (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 16 = 0 then a (v / 16) else T.value (v % 16)

variable (T : Template)

theorem home_inj : Function.Injective home := by intro u v h; unfold home at h; omega

theorem local_inj (v : Nat) : Function.Injective (localName v) :=
  fun _ _ h => Nat.add_left_cancel h

theorem different_blocks {u v : Nat} (ne : u ≠ v) {l : Nat}
    (lu : l ∈ names u) (lv : l ∈ names v) : False := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp lu
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp lv
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  unfold localName home at eq
  exact ne (by omega)

theorem home_inside {u v : Nat} (found : home u ∈ names v) : u = v := by
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp found
  have small := Finset.mem_range.mp hk
  unfold localName home at eq
  omega

theorem gadget_scoped (v : Nat) : ∀ r ∈ gadget T v,Scoped (↑(names v) : Set Nat) r := by
  intro r used l hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact Finset.mem_image.mpr ⟨p.1,Finset.mem_range.mpr (T.range hc hp),rfl⟩

theorem block_support {v : Nat} {r : Row} (hr : r ∈ gadget T v) : support r ⊆ names v := by
  intro w h
  obtain ⟨l,hl,rfl⟩ := support_mem.mp h
  exact gadget_scoped T v r hr l hl

theorem root_support {f : CNF Nat} {r : Row} (hr : r ∈ f.relabel home) {w : Nat}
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

theorem pad_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (pad T f) := by
  have main := relabel_linear shape home_inj
  have branch (v : Nat) : HornPair.LinearThree (gadget T v) := relabel_linear T.linear (local_inj v)
  have cross {v : Nat} {r s : Row} (hr : r ∈ f.relabel home) (hs : s ∈ gadget T v) :
      (support r ∩ support s).card ≤ 1 :=
    (Finset.card_le_card (fun _ h => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp h).1,block_support T hs (Finset.mem_inter.mp h).2⟩)).trans (root_overlap hr v)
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
          different_blocks same (block_support T first p) (block_support T second q)
        simp [Finset.disjoint_iff_inter_eq_empty.mp apart]

theorem pad_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (pad T f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same] at good
    exact good.1
  · intro good
    have root (v : Nat) : lift T a (home v) = a v := by
      have remainder : home v % 16 = 0 := by unfold home; omega
      have quotient : home v / 16 = v := by unfold home; omega
      simp [lift,remainder,quotient]
    have eq : lift T a ∘ home = a := funext root
    refine ⟨lift T a,eq,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,eq]
    refine ⟨good,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp inside
    rw [Clause.eval_relabel]
    have source := (CNF.eval_eq_true_iff ..).mp (T.root_extends (a v)) c hc
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp source
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
    have small := T.range hc hl
    by_cases zero : l.1 = 0
    · simpa [Function.comp_def,localName,zero,root] using yes
    · have slot : (localName v l.1) % 16 = l.1 := by unfold localName home; omega
      simpa [Function.comp_def,lift,slot,zero] using yes

theorem pad_sat (f : CNF Nat) : (pad T f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,good⟩
    exact ⟨b ∘ home,(pad_pointwise T f _).mp ⟨b,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,yes⟩ := (pad_pointwise T f a).mpr good
    exact ⟨b,yes⟩

theorem own {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) : gadget T v ⊆ pad T f :=
  fun _ used => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,used⟩)

theorem name_owner {f : CNF Nat} {x : Nat} (hx : x ∈ (pad T f).vars) :
    ∃ v ∈ f.distinctVars,x ∈ names v := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hx
  rcases List.mem_append.mp hr with source | extra
  · obtain ⟨v,hv,rfl⟩ := root_support source (support_mem.mpr ⟨(x,b),lit,rfl⟩)
    exact ⟨v,hv,Finset.mem_image.mpr ⟨0,by decide,by simp [localName]⟩⟩
  · obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp extra
    exact ⟨v,hv,gadget_scoped T v r inside (x,b) lit⟩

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
    ∀ r ∈ pad T f,r ∈ gadget T v ∨ ForeignPair (↑(names v) : Set Nat) r := by
  intro r used
  rcases List.mem_append.mp used with source | extra
  · have width := (relabel_linear shape home_inj).1 r source
    exact .inr (foreign_pair_of_cards width.2.ge (root_overlap source v))
  · obtain ⟨u,_,inside⟩ := List.mem_flatMap.mp extra
    by_cases same : u = v
    · subst u
      exact .inl inside
    · have cross : Disjoint (support r) (names v) := Finset.disjoint_left.mpr fun _ p q =>
        different_blocks same (block_support T inside p) q
      have width := (relabel_linear T.linear (local_inj u)).1 r inside
      exact .inr (foreign_pair_of_cards width.2.ge (by simp [Finset.disjoint_iff_inter_eq_empty.mp cross]))

private theorem pad_nodup {f : CNF Nat} (shape : HornPair.LinearThree f) : ∀ r ∈ pad T f,r.Nodup := by
  intro r used
  obtain ⟨width,names⟩ := (pad_linear T shape).1 r used
  have card : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    rw [List.length_map,width]
    exact names
  have noRepeat : (r.map Prod.fst).Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp card
  exact noRepeat.of_map _

private theorem first_witness (v : Nat) {k : Nat} (hk : k < 9) :
    ∃ r ∈ TwoPivotScope.step (localName v k) (gadget T v),UniqueWidthFour (TwoPivotScope.step (localName v k) (gadget T v)) r := by
  obtain ⟨r,used,width,unique⟩ := T.first hk
  have commute : TwoPivotScope.step (localName v k) (gadget T v) = (TwoPivotScope.step k T.table).relabel (localName v) :=
    TwoPivotScope.relabel_step (local_inj v) _ _
  rw [commute]
  refine ⟨r.relabel (localName v),List.mem_map_of_mem used,⟨by simpa [Clause.relabel] using width,?_⟩⟩
  intro s seen same
  obtain ⟨raw,present,rfl⟩ := List.mem_map.mp seen
  rw [support_relabel,support_relabel,Finset.image_inj (local_inj v)] at same
  rw [unique raw present same]

private theorem second_witness (v : Nat) {k j : Nat} (hk : k < 9) (hj : j < 9) (apart : k ≠ j) :
    ∃ r ∈ TwoPivotScope.step (localName v j) (TwoPivotScope.step (localName v k) (gadget T v)),5 ≤ r.length := by
  obtain ⟨r,used,width⟩ := T.twice hk hj apart
  unfold gadget
  rw [TwoPivotScope.relabel_step (local_inj v),TwoPivotScope.relabel_step (local_inj v)]
  exact ⟨r.relabel (localName v),List.mem_map_of_mem used,by simpa [Clause.relabel] using width⟩

theorem pad_pair_wide {f : CNF Nat} (shape : HornPair.LinearThree f) {p q : Nat}
    (hp : p ∈ (pad T f).vars) : ∃ r ∈ projected (pad T f) p q,4 ≤ r.length := by
  obtain ⟨v,hv,cell⟩ := name_owner T hp
  obtain ⟨k,bound,pNamed⟩ := Finset.mem_image.mp cell
  have hk := Finset.mem_range.mp bound
  apply Padding.scope_wide (S := (↑(names v) : Set Nat)) cell (own T hv) (gadget_scoped T v) (pad_separated T shape v) (pad_nodup T shape)
  · simpa only [← pNamed] using first_witness T v hk
  · intro qInside different
    obtain ⟨j,boundJ,qNamed⟩ := Finset.mem_image.mp qInside
    have apart : k ≠ j := fun heq => different (pNamed.symm.trans (heq.symm ▸ qNamed))
    simpa only [pNamed,qNamed] using second_witness T v hk (Finset.mem_range.mp boundJ) apart

theorem pad_declines {f : CNF Nat} (shape : HornPair.LinearThree f) : pick (pad T f) = none :=
  Padding.declines_of_wide (fun _ _ => pad_pair_wide T shape)

end CanonicalResidual.FourLiteralCollapse.TemplatePadding
