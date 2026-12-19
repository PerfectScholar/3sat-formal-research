import ResidualCompanionSquarePaddingExact

namespace CanonicalResidual.CompanionSquare.InnerCollapse

open Cslib.Logic.PL
open AffineEmptyThreeEncoding (Entry visible link)
open AffineEmptyThreeEncoding.Padding (Shape fill fork padded subset_fill fill_shape)
open AffineEmptyThreeEncoding.OuterCompanions (partner_spec erase_ordered)
open ChainMatching.Layout (Arranged row_forward row_back)
open ThreeLiteralClosure (alphabet alphabet_contains ordered in_ordered)
open BoundedInputResolution (opposite without)
open CompanionCollapse (marks partner shorten collapse)

set_option maxHeartbeats 1400000
set_option maxRecDepth 19500

private abbrev Lit := Literal Nat

def sourceRow (u : Nat ↪ Nat) (r : Clause Nat) : Clause Nat := r.map (liftedLiteral u)

private def Norm (g : CNF Nat) (r : Clause Nat) : Clause Nat := ordered (alphabet g) r

private theorem norm_eq {g : CNF Nat} {r s : Clause Nat} (same : r.Perm s) :
    Norm g r = Norm g s := by
  apply List.filter_congr
  intro a _
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (same.mem_iff.trans List.contains_iff_mem.symm))

private theorem norm_contains {g : CNF Nat} {r : Clause Nat} (possible : r ⊆ alphabet g) (l : Lit) :
    l ∈ Norm g r ↔ l ∈ r :=
  in_ordered.trans ⟨And.right,fun seen => ⟨possible seen,seen⟩⟩

private theorem norm_of_row {g : CNF Nat} {r t : Clause Nat} (hr : r ∈ g) (same : r.Perm t) :
    Norm g t ∈ FourLiteralCollapse.normal g ∧ t ⊆ alphabet g :=
  ⟨List.mem_map.mpr ⟨r,hr,norm_eq same⟩,fun _ used => alphabet_contains hr (same.mem_iff.mpr used)⟩

private theorem under_norm {g : CNF Nat} {r : Clause Nat} (hr : r ∈ FourLiteralCollapse.normal g) :
    ∃ t ∈ g, r = Norm g t := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact ⟨t,ht,rfl⟩

private theorem norm_perm {g : CNF Nat} {r : Clause Nat} (possible : r ⊆ alphabet g)
    (nd : r.Nodup) : (Norm g r).Perm r := by
  have normNodup : (Norm g r).Nodup := (List.nodup_dedup _).filter _
  refine List.perm_of_nodup_nodup_toFinset_eq normNodup nd ?_
  ext l
  simpa only [List.mem_toFinset] using norm_contains possible l

private theorem vars_perm {r s : Clause Nat} (perm : r.Perm s) : support r = support s := by
  ext v
  simpa only [support,List.mem_toFinset] using (perm.map Prod.fst).mem_iff (a := v)

private theorem relabel_perm_support (u : Nat ↪ Nat) {r s : Clause Nat}
    (same : support (r.relabel u) = support (s.relabel u)) : support r = support s := by
  ext v
  rw [← relabel_support u r v,← relabel_support u s v,same]

private theorem remove_mem {r : Clause Nat} {a b : Lit} :
    a ∈ without b r ↔ a ∈ r ∧ a ≠ b := by simp [without,bne_iff_ne]

private theorem support_of_partner {r s : Clause Nat} {l : Lit}
    (hit : l ∈ r) (flip : opposite l ∈ s) (erased : without (opposite l) s = without l r) :
    support r = support s := by
  ext v
  simp only [support,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    by_cases eq : a = l
    · subst a
      exact ⟨opposite l,flip,rfl⟩
    · have seen := remove_mem.mpr ⟨ha,eq⟩
      rw [← erased] at seen
      exact ⟨a,(remove_mem.mp seen).1,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    by_cases eq : a = opposite l
    · subst a
      exact ⟨l,hit,rfl⟩
    · have seen := remove_mem.mpr ⟨ha,eq⟩
      rw [erased] at seen
      exact ⟨a,(remove_mem.mp seen).1,rfl⟩

private theorem lifted_in {u : Nat ↪ Nat} {p : Entry} {r : Clause Nat}
    (hr : r ∈ fill p) {l : Lit} (hl : l ∈ p.1) : liftedLiteral u l ∈ r.relabel u :=
  List.mem_map_of_mem (subset_fill hr (List.mem_map_of_mem hl))

private theorem relabel_name_nodup (u : Nat ↪ Nat) {r : Clause Nat}
    (nd : (r.map Prod.fst).Nodup) : ((r.relabel u).map Prod.fst).Nodup := by
  simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst] using nd.map u.injective

private theorem no_flip_of_name_distinct {r : Clause Nat} (nd : (r.map Prod.fst).Nodup)
    {l : Lit} (yes : l ∈ r) (no : opposite l ∈ r) : False := by
  have h := List.inj_on_of_nodup_map nd yes no (by rfl)
  have impossible := congrArg Prod.snd h
  rcases l with ⟨v,b⟩
  cases b <;> simp [opposite] at impossible

private theorem fill_size_cases {p : Entry} {s : Clause Nat} (room : p.1.length ≤ 3)
    (wide : 1 < p.1.length) (hs : s ∈ fill p) :
    (p.1.length = 2 ∧ ∃ b : Bool, s = (link p.2,b)::p.1.map visible) ∨
      (p.1.length = 3 ∧ s = p.1.map visible) := by
  rcases p with ⟨r,i⟩
  match r, wide, room with
  | [a,b], _, _ =>
    have options : s = (link i,true)::[visible a,visible b] ∨
      s = (link i,false)::[visible a,visible b] := by
      simpa [fill,fork] using hs
    exact .inl ⟨rfl,options.elim (fun eq => ⟨true,eq⟩) (fun eq => ⟨false,eq⟩)⟩
  | [a,b,c], _, _ => exact .inr ⟨rfl,List.mem_singleton.mp hs⟩

private theorem nonunit_has_no_cross_unit {l : Lit} {r : Clause Nat}
    (size : r.length = 3) (nd : (r.map Prod.fst).Nodup) :
    support r ≠ support [l] := by
  intro eq
  have three : (support r).card = 3 := by
    rw [support,List.toFinset_card_of_nodup nd,List.length_map,size]
  rw [eq] at three
  simp [support] at three

private inductive Image (u : Nat ↪ Nat) (f : CNF Nat) : Clause Nat → Prop
  | unit (l : Lit) (listed : [l] ∈ f) : Image u f [liftedLiteral u l]
  | filled (p : Entry) (hp : p ∈ f.zipIdx) (s : Clause Nat) (hs : s ∈ fill p)
      (wide : 1 < p.1.length) : Image u f (s.relabel u)

private theorem image_of_contracted {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f)
    (view : Arranged g ((padded f).relabel u)) {r : Clause Nat} (hr : r ∈ contract g) :
    ∃ t, Image u f t ∧ r.Perm t := by
  rcases (contract_rows_exact u shape unique view).mp hr with ⟨l,hl,rfl⟩ | ⟨_,p,hp,s,hs,perm,avoid⟩
  · exact ⟨_,.unit l hl,List.Perm.refl _⟩
  · have listed := List.fst_mem_of_mem_zipIdx hp
    have notEmpty := (shape _ listed).1
    have wide : 1 < p.1.length := by
      rcases p with ⟨q,i⟩
      cases q with
      | nil => exact (notEmpty rfl).elim
      | cons l rs =>
        cases rs with
        | nil => exact (avoid l listed (List.mem_cons_self ..)).elim
        | cons k tail => simp
    exact ⟨_,.filled p hp s hs wide,perm⟩

private theorem fill_row_shape {f : CNF Nat} (shape : Shape f) (u : Nat ↪ Nat)
    {p : Entry} (hp : p ∈ f.zipIdx) {s : Clause Nat} (hs : s ∈ fill p) :
    (s.relabel u).length = 3 ∧ ((s.relabel u).map Prod.fst).Nodup := by
  obtain ⟨ne,width,nd⟩ := shape _ (List.fst_mem_of_mem_zipIdx hp)
  have out := fill_shape ne width nd s hs
  exact ⟨by simpa [Clause.relabel] using out.1,relabel_name_nodup u out.2⟩

private theorem norm_image {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    {r : Clause Nat} (hr : r ∈ FourLiteralCollapse.normal (contract g)) :
    ∃ t, Image u f t ∧ r = Norm (contract g) t ∧
      t ⊆ alphabet (contract g) ∧ r.Perm t := by
  obtain ⟨q,hq,rfl⟩ := under_norm hr
  obtain ⟨t,ht,form⟩ := image_of_contracted shape unique view hq
  have listed := (norm_of_row hq form).2
  have nd : t.Nodup := by
    cases ht with
    | unit => simp
    | filled _ hp _ hs _ => exact (fill_row_shape shape u hp hs).2.of_map _
  exact ⟨t,ht,norm_eq form,listed,(norm_eq form).symm ▸ norm_perm listed nd⟩

private theorem represented_unit {f g : CNF Nat} {u : Nat ↪ Nat}
    (view : Arranged g ((padded f).relabel u)) {l : Lit} (hl : [l] ∈ f) :
    Norm (contract g) [liftedLiteral u l] ∈ FourLiteralCollapse.normal (contract g) ∧
      [liftedLiteral u l] ⊆ alphabet (contract g) :=
  norm_of_row (padded_unit_recovery u view hl) (List.Perm.refl _)

private theorem represented_fill {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    {p : Entry} (hp : p ∈ f.zipIdx) {s : Clause Nat} (hs : s ∈ fill p)
    (avoid : ∀ l : Lit, [l] ∈ f → l ∉ p.1) :
    Norm (contract g) (s.relabel u) ∈ FourLiteralCollapse.normal (contract g) ∧
      s.relabel u ⊆ alphabet (contract g) := by
  have whole : s.relabel u ∈ (padded f).relabel u :=
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨p,hp,hs⟩)
  obtain ⟨r,hr,perm⟩ := row_back view whole
  have kept := (contract_keeps_packet_iff u shape unique view hp hr hs perm).mpr avoid
  exact norm_of_row kept perm

/-- A complementary partner of a retained filled clause can only erase a
private literal. All original literals occur with the same signs on both sides. -/
private theorem filled_partner_outside {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    {p : Entry} (hp : p ∈ f.zipIdx) {r s : Clause Nat} (hs : s ∈ fill p)
    (form : r.Perm (s.relabel u)) {l : Lit} (used : l ∈ r)
    (hit : partner (marks (FourLiteralCollapse.normal (contract g))) r l = true) :
    l ∉ sourceRow u p.1 := by
  intro source
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp source
  obtain ⟨q,hq,flipped,same⟩ := partner_spec.mp hit
  obtain ⟨t,typed,_,_,qperm⟩ := norm_image shape unique view hq
  have equalSupports :=
    (vars_perm form).symm.trans ((support_of_partner used flipped same).trans (vars_perm qperm))
  have flipIn := qperm.mem_iff.mp flipped
  cases typed with
  | unit k listed =>
    exact nonunit_has_no_cross_unit (fill_row_shape shape u hp hs).1
      (fill_row_shape shape u hp hs).2 equalSupports
  | filled p' hp' s' hs' _ =>
    have base := relabel_perm_support u equalSupports
    have old := source_of_support shape unique hp hp' hs hs' base
    have original := lifted_in (u := u) hs' (old.mem_iff.mp hx)
    exact no_flip_of_name_distinct (fill_row_shape shape u hp' hs').2 original flipIn

private theorem units_no_partner {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    (noOpposed : ∀ l : Lit, [l] ∈ f → [opposite l] ∉ f)
    {k l : Lit} (hk : [k] ∈ f) (used : l ∈ [liftedLiteral u k]) :
    partner (marks (FourLiteralCollapse.normal (contract g))) [liftedLiteral u k] l ≠ true := by
  obtain rfl := (List.mem_singleton.mp used).symm
  intro hit
  obtain ⟨r,hr,flipped,same⟩ := partner_spec.mp hit
  obtain ⟨t,typed,_,_,form⟩ := norm_image shape unique view hr
  have supports := (support_of_partner (List.mem_singleton_self _) flipped same).trans (vars_perm form)
  cases typed with
  | unit j hj =>
    have eq : opposite (liftedLiteral u k) = liftedLiteral u j :=
      List.mem_singleton.mp (form.mem_iff.mp flipped)
    have same : opposite k = j := lifted_injective u eq
    exact noOpposed k hk (same.symm ▸ hj)
  | filled p hp s hs _ =>
    exact nonunit_has_no_cross_unit (fill_row_shape shape u hp hs).1
      (fill_row_shape shape u hp hs).2 supports.symm

private theorem unchanged {g : CNF Nat} {r : Clause Nat}
    (no : ∀ l ∈ r, partner (marks g) r l ≠ true) : shorten (marks g) r = r := by
  unfold shorten
  rw [List.find?_eq_none.mpr no]
  rfl

private theorem unit_shortens_to_self {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    (noOpposed : ∀ l : Lit, [l] ∈ f → [opposite l] ∉ f)
    {l : Lit} (hl : [l] ∈ f) :
    shorten (marks (FourLiteralCollapse.normal (contract g)))
      (Norm (contract g) [liftedLiteral u l]) = Norm (contract g) [liftedLiteral u l] := by
  have cover := (represented_unit view hl).2
  have self := List.perm_singleton.mp (norm_perm cover (List.nodup_singleton _))
  rw [self]
  exact unchanged (fun _ => units_no_partner shape unique view noOpposed hl)

private theorem relabel_sourceRow (u : Nat ↪ Nat) (r : Clause Nat) :
    Clause.relabel u (r.map visible) = sourceRow u r := by
  simp only [Clause.relabel,sourceRow,List.map_map,Function.comp_def]
  rfl

private theorem visible_name_ne_link (u : Nat ↪ Nat) (l : Lit) (i : Nat) :
    (liftedLiteral u l).1 ≠ u (link i) := by
  intro eq
  have h := u.injective eq
  change 2*l.1 = 4*i+1 at h
  omega

private theorem erase_binary_pad (u : Nat ↪ Nat) (r : Clause Nat) (i : Nat) (b : Bool) :
    without (u (link i),b) ((u (link i),b)::sourceRow u r) = sourceRow u r := by
  have all : ∀ l ∈ sourceRow u r, (l != (u (link i),b)) = true := by
    intro l used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
    exact bne_iff_ne.mpr (fun h => visible_name_ne_link u x i (congrArg (fun l : Lit => l.1) h))
  simpa [without] using (List.filter_eq_self.mpr all)

private theorem fill_binary_other {p : Entry} (size : p.1.length = 2) (b : Bool) :
    (link p.2,b)::p.1.map visible ∈ fill p := by
  rcases p with ⟨r,i⟩
  match r, size with
  | [a,c], _ => cases b <;> simp [fill,fork]

private theorem pad_hit {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    {p : Entry} (hp : p ∈ f.zipIdx) (size : p.1.length = 2)
    (avoid : ∀ l : Lit, [l] ∈ f → l ∉ p.1) (b : Bool) :
    partner (marks (FourLiteralCollapse.normal (contract g)))
      (Norm (contract g) ((u (link p.2),b)::sourceRow u p.1)) (u (link p.2),b) = true := by
  have mate := represented_fill shape unique view hp (fill_binary_other size (!b)) avoid
  have form (sign : Bool) :
      Clause.relabel u ((link p.2,sign)::p.1.map visible) = (u (link p.2),sign)::sourceRow u p.1 := by
    change (u (link p.2),sign)::Clause.relabel u (p.1.map visible) = _
    rw [relabel_sourceRow]
  rw [form] at mate
  refine partner_spec.mpr ⟨_,mate.1,(norm_contains mate.2 _).mpr (List.mem_cons_self ..),?_⟩
  change without (u (link p.2),!b) (ordered _ ((u (link p.2),!b)::sourceRow u p.1)) =
    without (u (link p.2),b) (ordered _ ((u (link p.2),b)::sourceRow u p.1))
  rw [erase_ordered,erase_ordered,erase_binary_pad,erase_binary_pad]

private theorem filled_shortens_to_source {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    {p : Entry} (hp : p ∈ f.zipIdx) {s : Clause Nat} (hs : s ∈ fill p) (wide : 1 < p.1.length)
    (avoid : ∀ l : Lit, [l] ∈ f → l ∉ p.1) :
    shorten (marks (FourLiteralCollapse.normal (contract g))) (Norm (contract g) (s.relabel u)) =
      Norm (contract g) (sourceRow u p.1) := by
  have cover := (represented_fill shape unique view hp hs avoid).2
  have perm := norm_perm cover ((fill_row_shape shape u hp hs).2.of_map _)
  have outsideSource {l : Lit} := filled_partner_outside shape unique view hp hs perm (l := l)
  have sourceRoom := (shape _ (List.fst_mem_of_mem_zipIdx hp)).2.1
  rcases fill_size_cases sourceRoom wide hs with ⟨size,b,raw⟩ | ⟨_,raw⟩
  · have known : s.relabel u = (u (link p.2),b)::sourceRow u p.1 := by
      rw [raw]
      change (u (link p.2),b)::Clause.relabel u (p.1.map visible) = _
      rw [relabel_sourceRow]
    have hit := pad_hit shape unique view hp size avoid b
    rw [known] at cover outsideSource ⊢
    unfold shorten
    cases chosen : (Norm (contract g) ((u (link p.2),b)::sourceRow u p.1)).find?
        (partner (marks (FourLiteralCollapse.normal (contract g)))
          (Norm (contract g) ((u (link p.2),b)::sourceRow u p.1))) with
    | none => exact ((List.find?_eq_none.mp chosen) _ ((norm_contains cover _).mpr
        (List.mem_cons_self ..)) hit).elim
    | some k =>
      have occurs := List.mem_of_find?_eq_some chosen
      have no := outsideSource occurs (List.find?_some chosen)
      have eq := (List.mem_cons.mp ((norm_contains cover _).mp occurs)).resolve_right no
      subst k
      change without (u (link p.2),b)
        (ordered (alphabet (contract g)) ((u (link p.2),b)::sourceRow u p.1)) = _
      rw [erase_ordered,erase_binary_pad]
      rfl
  · have known : s.relabel u = sourceRow u p.1 := by rw [raw,relabel_sourceRow]
    rw [known] at cover outsideSource ⊢
    exact unchanged (fun l used hit => outsideSource used hit ((norm_contains cover l).mp used))

private theorem fill_nonempty (p : Entry) : fill p ≠ [] := by
  rcases p with ⟨r,i⟩
  match r with
  | [] => simp [fill]
  | [_] => simp [fill,fork]
  | [_,_] => simp [fill,fork]
  | _::_::_::_ => simp [fill]

theorem collapse_contract_rows {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    (noOpposed : ∀ l : Lit, [l] ∈ f → [opposite l] ∉ f)
    (noUnitInWide : ∀ l : Lit, [l] ∈ f → ∀ r ∈ f, 1 < r.length → l ∉ r)
    {r : Clause Nat} :
    r ∈ collapse (contract g) ↔ ∃ t ∈ f, r = ordered (alphabet (contract g)) (sourceRow u t) := by
  simp only [collapse,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨s,used,rfl⟩
    obtain ⟨t,typed,rfl,_,_⟩ := norm_image shape unique view used
    cases typed with
    | unit l hl => exact ⟨[l],hl,unit_shortens_to_self shape unique view noOpposed hl⟩
    | filled p hp s hs wide =>
      have listed := List.fst_mem_of_mem_zipIdx hp
      exact ⟨p.1,listed,filled_shortens_to_source shape unique view hp hs wide
        (fun l hl => noUnitInWide l hl p.1 listed wide)⟩
  · rintro ⟨t,listed,rfl⟩
    have nonempty := (shape _ listed).1
    cases t with
    | nil => exact (nonempty rfl).elim
    | cons l tail =>
      cases tail with
      | nil => exact ⟨_,(represented_unit view listed).1,unit_shortens_to_self shape unique view noOpposed listed⟩
      | cons k more =>
        let t := l::k::more
        have wide : 1 < t.length := by simp [t]
        obtain ⟨i,look⟩ := List.mem_iff_getElem?.mp listed
        have hp : (t,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr look
        obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (fill_nonempty (t,i))
        have avoid (j : Lit) (hj : [j] ∈ f) : j ∉ (t,i).1 := noUnitInWide j hj t listed wide
        exact ⟨_,(represented_fill shape unique view hp hs avoid).1,
          filled_shortens_to_source shape unique view hp hs wide avoid⟩

private theorem source_supported {f g : CNF Nat} {u : Nat ↪ Nat}
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    (noUnitInWide : ∀ l : Lit, [l] ∈ f → ∀ r ∈ f, 1 < r.length → l ∉ r)
    {r : Clause Nat} (hr : r ∈ f) : sourceRow u r ⊆ alphabet (contract g) := by
  have ne := (shape r hr).1
  cases r with
  | nil => exact (ne rfl).elim
  | cons l rest =>
    cases rest with
    | nil => exact (represented_unit view hr).2
    | cons k tail =>
      let r := l::k::tail
      have wide : 1 < r.length := by simp [r]
      obtain ⟨i,gets⟩ := List.mem_iff_getElem?.mp hr
      have hp : (r,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr gets
      obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (fill_nonempty (r,i))
      have matchRow := represented_fill shape unique view hp hs (fun j hj => noUnitInWide j hj r hr wide)
      intro x used
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp used
      exact matchRow.2 (lifted_in (u := u) hs hy)

/-- When source row occurrences are unique up to literal permutation, the
final deduplication retains the entire source presentation. -/
theorem collapse_contract_arranged {f g : CNF Nat} (u : Nat ↪ Nat)
    (shape : Shape f) (unique : UniqueWideSupport f) (view : Arranged g ((padded f).relabel u))
    (noOpposed : ∀ l : Lit, [l] ∈ f → [opposite l] ∉ f)
    (noUnitInWide : ∀ l : Lit, [l] ∈ f → ∀ r ∈ f, 1 < r.length → l ∉ r)
    (nodup : f.Nodup)
    (orderedRows : ∀ r ∈ f, ∀ s ∈ f, r.Perm s → r = s) :
    Arranged (collapse (contract g)) (f.map (sourceRow u)) := by
  let canon := fun r => Norm (contract g) (sourceRow u r)
  have memberPerm {r : Clause Nat} (hr : r ∈ f) : (canon r).Perm (sourceRow u r) := by
    have nd := ((shape r hr).2.2.of_map Prod.fst).map (lifted_injective u)
    exact norm_perm (source_supported shape unique view noUnitInWide hr) nd
  have ndCanon : (f.map canon).Nodup := by
    apply nodup.map_on
    intro r hr s hs eq
    have same := (memberPerm hr).symm.trans (eq.symm ▸ memberPerm hs)
    apply orderedRows r hr s hs
    apply List.perm_of_nodup_nodup_toFinset_eq
      ((shape r hr).2.2.of_map Prod.fst) ((shape s hs).2.2.of_map Prod.fst)
    ext l
    have related := same.mem_iff (a := liftedLiteral u l)
    simpa only [sourceRow,List.mem_toFinset,List.mem_map_of_injective (lifted_injective u)] using related
  have perm : (collapse (contract g)).Perm (f.map canon) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_dedup _) ndCanon
    ext r
    simpa only [List.mem_toFinset,List.mem_map,eq_comm (a := r),canon,Norm,collapse] using
      (collapse_contract_rows u shape unique view noOpposed noUnitInWide (r := r))
  refine ⟨f.map canon,perm,?_⟩
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_map_right_iff.mpr
  have each (rs : CNF Nat) (sub : rs ⊆ f) :
      List.Forall₂ (fun r s => (canon r).Perm (sourceRow u s)) rs rs := by
    induction rs with
    | nil => exact .nil
    | cons r more ih =>
      exact .cons (memberPerm (sub (List.mem_cons_self ..))) (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  exact each f (fun _ h => h)

theorem clean_recovered_eq {f g : CNF Nat} (u : Nat ↪ Nat)
    (view : Arranged g (f.map (sourceRow u)))
    (noUnitInWide : ∀ l : Lit, [l] ∈ f → ∀ r ∈ f, 1 < r.length → l ∉ r) :
    ChainMatching.Layout.clean g = g := by
  apply List.filter_eq_self.mpr
  intro r hr
  by_cases short : r.length ≤ 1
  · simp [ChainMatching.Layout.keep,short]
  obtain ⟨s,hs,perm⟩ := row_forward view hr
  obtain ⟨source,listed,rfl⟩ := List.mem_map.mp hs
  have wide : 1 < source.length := by
    have length := perm.length_eq
    simp only [sourceRow,List.length_map] at length
    omega
  have dec : decide (r.length ≤ 1) = false := by simp [short]
  rw [ChainMatching.Layout.keep,dec,Bool.false_or,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hits
  obtain ⟨l,incident,marked⟩ := List.any_eq_true.mp hits
  have unit := ChainMatching.Layout.units_exact.mp (List.contains_iff_mem.mp marked)
  obtain ⟨t,ht,orientation⟩ := row_forward view unit
  obtain ⟨base,hbase,rfl⟩ := List.mem_map.mp ht
  have lone : base.length = 1 := by
    have e := orientation.length_eq.symm
    simpa only [sourceRow,List.length_map,List.length_cons,List.length_nil,Nat.zero_add] using e
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp lone
  have eq : liftedLiteral u k = l := (List.cons.inj (List.perm_singleton.mp orientation.symm)).1
  have here : liftedLiteral u k ∈ sourceRow u source := by
    rw [eq]
    exact perm.mem_iff.mp incident
  exact noUnitInWide k hbase source listed wide ((List.mem_map_of_injective (lifted_injective u)).mp here)

/-- Opposed units yield an actual empty clause during companion collapse. -/
theorem collapse_opposed_units {g : CNF Nat} {v : Nat}
    (yes : [(v,true)] ∈ g) (no : [(v,false)] ∈ g) : [] ∈ collapse g := by
  have present (b : Bool) (h : [(v,b)] ∈ g) : [(v,b)] ∈ FourLiteralCollapse.normal g := by
    have pair := norm_of_row h (List.Perm.refl _)
    have identity := List.perm_singleton.mp (norm_perm pair.2 (List.nodup_singleton _))
    exact identity ▸ pair.1
  have hit : partner (marks (FourLiteralCollapse.normal g)) [(v,true)] (v,true) = true :=
    partner_spec.mpr ⟨[(v,false)],present false no,List.mem_singleton_self _,by simp [without,opposite]⟩
  simpa [collapse,List.mem_dedup] using
    (List.mem_map.mpr ⟨[(v,true)],present true yes,by simp [shorten,hit,without]⟩ :
      [] ∈ (FourLiteralCollapse.normal g).map (shorten (marks (FourLiteralCollapse.normal g))))

end CanonicalResidual.CompanionSquare.InnerCollapse
