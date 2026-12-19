import ResidualJointBoundaryUnateFourPrivateSplits

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits

open Cslib.Logic.PL

set_option maxHeartbeats 1150000
set_option maxRecDepth 14500

def candidate (f : CNF Nat) (x : Nat) : Catalog :=
  ((extract f x).map (fun w => (x,w))).toList

def gather (f : CNF Nat) (xs : List Nat) : Catalog :=
  xs.flatMap (candidate f)

def catalog (f : CNF Nat) : Catalog := gather f f.distinctVars

theorem gather_verified (f : CNF Nat) (xs : List Nat) : Verified f (gather f xs) := by
  intro p used
  obtain ⟨x,_,seen⟩ := List.mem_flatMap.mp used
  cases h : extract f x with
  | none => simp [candidate,h] at seen
  | some w =>
    have eq : p = (x,w) := by simpa [candidate,h] using seen
    exact eq.symm ▸ h

theorem gather_pivots (f : CNF Nat) (xs : List Nat) :
    pivots (gather f xs) = xs.filter (fun x => (extract f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : gather f (x::xs) = candidate f x ++ gather f xs := rfl
    rw [eq]
    change ((candidate f x ++ gather f xs).map Prod.fst) = _
    rw [List.map_append]
    change (candidate f x).map Prod.fst ++ pivots (gather f xs) = _
    rw [ih]
    cases h : extract f x <;> simp [candidate,h]

def isolatedAgainst (ns : List Nat) (ps : Catalog) : Catalog :=
  ps.filter fun p => !IncidenceAutarky.touch ns (join p)

def isolated (ps : Catalog) : Catalog := isolatedAgainst (pivots ps) ps

theorem isolated_sublist (ps : Catalog) : (isolated ps).Sublist ps := by
  unfold isolated isolatedAgainst
  exact List.filter_sublist

theorem isolated_independent (ps : Catalog) : Independent (isolated ps) := by
  intro p hp l hl use
  have picked := (List.mem_filter.mp hp).2
  have known : l.1 ∈ pivots ps := ((isolated_sublist ps).map Prod.fst).subset use
  have hit : IncidenceAutarky.touch (pivots ps) (join p) = true :=
    List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr known⟩
  simp [hit] at picked

def neighborhood (ns : List Nat) (ps : Catalog) : Catalog :=
  ps.filter fun p => IncidenceAutarky.touch ns (join p)

def boundary (ps : Catalog) : List Nat := (board ps).vars

def around (ps : Catalog) (p : Packet) : Catalog :=
  let oneHop := neighborhood ((join p).map Prod.fst) ps
  neighborhood (boundary oneHop) ps

theorem around_sublist (ps : Catalog) (p : Packet) : (around ps p).Sublist ps := by
  unfold around neighborhood
  exact List.filter_sublist

private theorem independent_mono {xs ys : Catalog} (contained : xs.Sublist ys) (ok : Independent ys) :
    Independent xs := by
  intro p hp l hl seen
  exact ok p (contained.subset hp) l hl ((contained.map Prod.fst).subset seen)

def spliceBoard (f : CNF Nat) (ps : Catalog) : Option (CNF Nat) :=
  if 2 ≤ ps.length then
    (compileAt (selectorName f) (board ps)).map ((exterior f ps) ++ ·)
  else none

private theorem splice_result {f g : CNF Nat} {ps : Catalog} (hit : spliceBoard f ps = some g) :
    ∃ h,2 ≤ ps.length ∧ compileAt (selectorName f) (board ps) = some h ∧ g = exterior f ps ++ h := by
  unfold spliceBoard at hit
  split at hit
  · rename_i count
    obtain ⟨h,ok,same⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨h,count,ok,same.symm⟩
  · contradiction

private theorem exterior_source_names (f : CNF Nat) (ps : Catalog) :
    (exterior f ps).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,inside⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,inside⟩

private theorem keep_frame {frame body : CNF Nat} {x : Nat} (off : x ∉ frame.vars) (a : Assignment) :
    ExtendsBy (frame ++ body) {x} a ↔ frame.eval a = true ∧ ExtendsBy body {x} a := by
  have same (b : Assignment) (agrees : ∀ v ∉ ({x} : Finset Nat),b v = a v) :
      frame.eval b = frame.eval a := by
    apply CNF.eval_congr
    intro v used
    exact agrees v (by simp [show v ≠ x from fun eq => off (eq ▸ used)])
  constructor
  · rintro ⟨b,agree,yes⟩
    rw [CNF.eval_append,Bool.and_eq_true] at yes
    exact ⟨(same b agree).symm.trans yes.1,b,agree,yes.2⟩
  · rintro ⟨outer,b,agree,inner⟩
    refine ⟨b,agree,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨(same b agree).trans outer,inner⟩

theorem splice_exact {f g : CNF Nat} {ps : Catalog} (verified : Verified f ps)
    (independent : Independent ps) (hit : spliceBoard f ps = some g) (a : Assignment) :
    ExtendsBy g {selectorName f} a ↔ ExtendsBy f (pivots ps).toFinset a := by
  obtain ⟨h,_,good,rfl⟩ := splice_result hit
  have exteriorFresh : selectorName f ∉ (exterior f ps).vars :=
    fun found => selector_name_fresh f (exterior_source_names _ _ found)
  have boardFresh : selectorName f ∉ (board ps).vars :=
    fun found => selector_name_fresh f (board_source_names verified found)
  rw [keep_frame exteriorFresh,compile_at_exact good boardFresh,project_exact verified independent]

theorem splice_sat {f g : CNF Nat} {ps : Catalog} (verified : Verified f ps)
    (independent : Independent ps) (hit : spliceBoard f ps = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (splice_exact verified independent hit a).mp ⟨a,fun _ _ => rfl,model⟩
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (splice_exact verified independent hit a).mpr ⟨a,fun _ _ => rfl,model⟩
    exact ⟨b,yes⟩

theorem splice_width {f g : CNF Nat} {ps : Catalog} (hit : spliceBoard f ps = some g)
    (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,_,done,rfl⟩ := splice_result hit
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact width r (List.mem_filter.mp old).1
  · exact compile_at_width done r new

theorem splice_support {f g : CNF Nat} {ps : Catalog} (verified : Verified f ps)
    (hit : spliceBoard f ps = some g) : g.vars ⊆ selectorName f :: f.vars := by
  obtain ⟨_,_,good,rfl⟩ := splice_result hit
  intro v used
  rw [CNF.vars_append,List.mem_append] at used
  rcases used with outside | inside
  · exact List.mem_cons_of_mem _ (exterior_source_names _ _ outside)
  · rcases List.mem_cons.mp (compile_at_support good inside) with name | inBoard
    · exact List.mem_cons.mpr (Or.inl name)
    · exact List.mem_cons_of_mem _ (board_source_names verified inBoard)

theorem splice_removed {f g : CNF Nat} {ps : Catalog} (independent : Independent ps)
    (tags : pivots ps ⊆ f.vars) (hit : spliceBoard f ps = some g) :
    Disjoint g.vars.toFinset (pivots ps).toFinset := by
  obtain ⟨_,_,good,rfl⟩ := splice_result hit
  apply Finset.disjoint_left.mpr
  intro v kept removed
  have came := List.mem_toFinset.mp removed
  have listed := List.mem_toFinset.mp kept
  rw [CNF.vars_append,List.mem_append] at listed
  rcases listed with outside | inside
  · exact exterior_off outside came
  · rcases List.mem_cons.mp (compile_at_support good inside) with fresh | inBoard
    · exact selector_name_fresh f (fresh ▸ tags came)
    · exact board_off independent inBoard came

theorem splice_progress {f g : CNF Nat} {ps : Catalog} (verified : Verified f ps)
    (independent : Independent ps) (tags : pivots ps ⊆ f.vars) (noDuplicates : (pivots ps).Nodup)
    (hit : spliceBoard f ps = some g) : g.vars.toFinset.card + 1 ≤ f.vars.toFinset.card := by
  have apart := splice_removed independent tags hit
  have support := splice_support verified hit
  have includes : g.vars.toFinset ∪ (pivots ps).toFinset ⊆ insert (selectorName f) f.vars.toFinset := by
    intro v seen
    rcases Finset.mem_union.mp seen with left | right
    · simpa [Finset.mem_insert,List.mem_cons] using support (List.mem_toFinset.mp left)
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (tags (List.mem_toFinset.mp right)))
  have bound := (Finset.card_le_card includes).trans (Finset.card_insert_le ..)
  have disjointSize := Finset.card_union_of_disjoint apart
  rw [disjointSize,List.toFinset_card_of_nodup noDuplicates] at bound
  simp only [pivots,List.length_map] at bound
  obtain ⟨_,count,_,_⟩ := splice_result hit
  omega

abbrev ScanInput := CNF Nat × Catalog

def attempt (d : ScanInput) (p : Packet) : Option (CNF Nat) :=
  spliceBoard d.1 (around d.2 p)

def scan (d : ScanInput) : Option (CNF Nat) := d.2.findSome? (attempt d)

def reduce (f : CNF Nat) : Option (CNF Nat) := scan (f,isolated (catalog f))

private theorem reduction {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ ps,Verified f ps ∧ Independent ps ∧ pivots ps ⊆ f.vars ∧ (pivots ps).Nodup ∧
      spliceBoard f ps = some g := by
  obtain ⟨_,p,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  let all := catalog f
  let privateOnly := isolated all
  let ps := around privateOnly p
  have sub := around_sublist privateOnly p
  have allSub := sub.trans (isolated_sublist all)
  have names : (pivots all).Sublist f.distinctVars := by
    change (pivots (gather f f.distinctVars)).Sublist f.distinctVars
    rw [gather_pivots]
    exact List.filter_sublist
  have actual : (pivots ps).Sublist f.distinctVars := (allSub.map Prod.fst).trans names
  exact ⟨ps,fun p used => gather_verified f _ p (allSub.subset used),
    independent_mono sub (isolated_independent all),
    fun v used => CNF.mem_distinctVars.mp (actual.subset used),
    actual.nodup (CNF.nodup_distinctVars f),found⟩

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨ps,verified,independent,_,_,checked⟩ := reduction hit
  exact splice_sat verified independent checked

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,_,_,_,_,checked⟩ := reduction hit
  exact splice_width checked width

theorem reduce_progress {f g : CNF Nat} (hit : reduce f = some g) :
    g.vars.toFinset.card + 1 ≤ f.vars.toFinset.card := by
  obtain ⟨_,verified,independent,tags,nd,checked⟩ := reduction hit
  exact splice_progress verified independent tags nd checked

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits
