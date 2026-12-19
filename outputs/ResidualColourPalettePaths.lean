import ResidualColourCrownSideThresholdNative
import ResidualColourPaletteFlagsNative

namespace CanonicalResidual.ColourApexFold.PalettePaths

open SignedPairs.PaletteQuotient (Realizes realizes_split equalEdges unequalEdges)
open CrownSideThreshold (path_excludes_pair)

abbrev Trio := Nat × Nat × Nat
abbrev Setup := Graph × Trio × Trio
abbrev Hue := Fin 3

def slots (t : Trio) : List Nat := [t.1,t.2.1,t.2.2]
def slot (t : Trio) (i : Hue) : Nat := (slots t)[i.val]'i.isLt
def hue (t : Trio) (v : Nat) : Hue := if v = t.1 then 0 else if v = t.2.1 then 1 else 2

theorem slots_full {t : Trio} {v : Nat} : v ∈ slots t ↔ ∃ i : Hue,v = slot t i := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with first | rest
    · exact ⟨0,first⟩
    rcases List.mem_pair.mp rest with second | third
    · exact ⟨1,second⟩
    · exact ⟨2,third⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [slots,slot]

theorem hue_slot {t : Trio} (unique : (slots t).Nodup) (i : Hue) : hue t (slot t i) = i := by
  have distinct : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by simpa [slots,and_assoc] using unique
  fin_cases i <;> simp [hue,slot,slots,distinct.1.symm,distinct.2.1.symm,distinct.2.2.symm]

theorem slot_injective {t : Trio} (unique : (slots t).Nodup) : Function.Injective (slot t) :=
  fun a b same => (hue_slot unique a).symm.trans ((congrArg (hue t) same).trans (hue_slot unique b))

def links (p : Setup) : List Edge :=
  [(p.2.1.1,p.2.2.1),(p.2.1.2.1,p.2.2.2.1),(p.2.1.2.2,p.2.2.2.2)]

theorem link_slot (p : Setup) (i : Hue) : (slot p.2.1 i,slot p.2.2 i) ∈ links p := by
  fin_cases i <;> simp [links,slot,slots]

def others (p : Setup) : List Nat := p.1.1.dedup.filter fun v => !(slots p.2.1).contains v && !(slots p.2.2).contains v
def middles (p : Setup) : List Nat := (others p).filter fun v => (slots p.2.2).any (adjacent p.1 v)
def terminals (p : Setup) : List Nat := (others p).filter fun v => !(middles p).contains v

def near (g : Graph) (xs : List Nat) (x : Nat) : List Nat := xs.filter (adjacent g x)
def pick (g : Graph) (xs : List Nat) (v : Nat) : Nat := (xs.find? (adjacent g v)).getD v
def stemAt (p : Setup) : Nat → Nat := pick p.1 (slots p.2.2)
def mate (p : Setup) : Nat → Nat := pick p.1 (middles p)
def terminal (p : Setup) : Nat → Nat := pick p.1 (terminals p)

def shellOK (p : Setup) : Bool :=
  let as := slots p.2.1
  let ss := slots p.2.2
  let all := as ++ ss
  all.all p.1.1.contains && all.dedup.length == 6 &&
    (as.all fun u => as.all fun v => adjacent p.1 u v == (u != v)) &&
    (ss.all fun u => ss.all fun v => !adjacent p.1 u v) &&
    ((links p).all fun a => (links p).all fun b => adjacent p.1 a.2 b.1 == (a.1 != b.1)) &&
    ((others p).all fun v => as.all fun a => !adjacent p.1 v a)

def legOK (p : Setup) (v : Nat) : Bool :=
  (near p.1 (slots p.2.2) v).length == 1 && (near p.1 (middles p) v).length == 1 &&
    (near p.1 (terminals p) v).length == 1 && stemAt p v != stemAt p (mate p v)

def supplies (p : Setup) (key : Edge) (excludedColours : Edge) (w : Nat) : Bool :=
  terminal p w == key.1 && terminal p (mate p w) == key.2 &&
    stemAt p (mate p w) == excludedColours.1 && stemAt p w == excludedColours.2

def bankOK (p : Setup) (v : Nat) : Bool :=
  let ss := slots p.2.2
  let key := (terminal p v,terminal p (mate p v))
  ss.all fun s => ss.all fun t => s == t || (middles p).any (supplies p key (s,t))

def ready (p : Setup) : Bool := shellOK p && (middles p).all (legOK p) && (middles p).all (bankOK p)

structure Shell (p : Setup) : Prop where
  live : slots p.2.1 ++ slots p.2.2 ⊆ p.1.1
  unique : (slots p.2.1 ++ slots p.2.2).Nodup
  clique : ∀ u ∈ slots p.2.1,∀ v ∈ slots p.2.1,adjacent p.1 u v = (u != v)
  independent : ∀ u ∈ slots p.2.2,∀ v ∈ slots p.2.2,adjacent p.1 u v = false
  paired : ∀ a ∈ links p,∀ b ∈ links p,adjacent p.1 a.2 b.1 = (a.1 != b.1)
  outside : ∀ v ∈ others p,∀ a ∈ slots p.2.1,adjacent p.1 v a = false

theorem shell_exact {p : Setup} : shellOK p = true ↔ Shell p := by
  simp only [shellOK,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.contains_iff_mem,beq_iff_eq,and_assoc]
  have length : (slots p.2.1 ++ slots p.2.2).length = 6 := rfl
  rw [← length,← List.nodup_iff_length_dedup_eq]
  constructor
  · rintro ⟨live,unique,clique,independent,paired,outside⟩
    exact ⟨live,unique,clique,independent,paired,outside⟩
  · rintro ⟨live,unique,clique,independent,paired,outside⟩
    exact ⟨live,unique,clique,independent,paired,outside⟩

theorem leg_exact {p : Setup} {v : Nat} : legOK p v = true ↔
    (near p.1 (slots p.2.2) v).length = 1 ∧ (near p.1 (middles p) v).length = 1 ∧
    (near p.1 (terminals p) v).length = 1 ∧ stemAt p v ≠ stemAt p (mate p v) := by
  simp only [legOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]

theorem bank_exact {p : Setup} {v : Nat} : bankOK p v = true ↔
    ∀ s ∈ slots p.2.2,∀ t ∈ slots p.2.2,s ≠ t → ∃ w ∈ middles p,
      terminal p w = terminal p v ∧ terminal p (mate p w) = terminal p (mate p v) ∧
      stemAt p (mate p w) = s ∧ stemAt p w = t := by
  simp only [bankOK,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,supplies,Bool.and_eq_true,and_assoc]
  constructor
  · intro found s hs t ht off
    exact (found s hs t ht).resolve_left off
  · intro all s hs t ht
    by_cases h : s = t
    · exact .inl h
    · exact .inr (all s hs t ht h)

theorem ready_exact {p : Setup} : ready p = true ↔ Shell p ∧
    (∀ v ∈ middles p,legOK p v = true) ∧ (∀ v ∈ middles p,bankOK p v = true) := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,shell_exact,and_assoc]

theorem mem_others {p : Setup} {v : Nat} : v ∈ others p ↔ v ∈ p.1.1 ∧ v ∉ slots p.2.1 ∧ v ∉ slots p.2.2 := by
  simp only [others,List.mem_filter,List.mem_dedup,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem]

theorem mem_middles {p : Setup} {v : Nat} : v ∈ middles p ↔ v ∈ others p ∧ ∃ s ∈ slots p.2.2,adjacent p.1 v s = true := by
  simp only [middles,List.mem_filter,List.any_eq_true]

theorem mem_terminals {p : Setup} {v : Nat} : v ∈ terminals p ↔ v ∈ others p ∧ v ∉ middles p := by
  simp only [terminals,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

private theorem pick_singleton {g : Graph} {xs : List Nat} {v : Nat} (one : (near g xs v).length = 1) :
    ∀ w,w ∈ xs ∧ adjacent g v w = true ↔ w = pick g xs v := by
  cases hit : xs.find? (adjacent g v) with
  | none =>
    have empty : near g xs v = [] := List.filter_eq_nil_iff.mpr (List.find?_eq_none.mp hit)
    rw [empty] at one
    contradiction
  | some x =>
    have live := List.mem_of_find?_eq_some hit
    have good := List.find?_some (p := adjacent g v) hit
    have singleton : ∃ a,near g xs v = [a] := by
      cases ns : near g xs v with
      | nil => rw [ns] at one; contradiction
      | cons a tail =>
        have nil : tail = [] := List.length_eq_zero_iff.mp (by rw [ns] at one; simpa using one)
        exact ⟨a,by rw [nil]⟩
    obtain ⟨a,eq⟩ := singleton
    have same : x = a := List.mem_singleton.mp (eq ▸ List.mem_filter.mpr ⟨live,good⟩)
    intro w
    rw [← List.mem_filter]
    change w ∈ near g xs v ↔ w = pick g xs v
    rw [eq,List.mem_singleton,pick,hit]
    simp only [Option.getD_some,same]

theorem picks {p : Setup} {v : Nat} (ok : legOK p v = true) :
    (∀ w,w ∈ slots p.2.2 ∧ adjacent p.1 v w = true ↔ w = stemAt p v) ∧
    (∀ w,w ∈ middles p ∧ adjacent p.1 v w = true ↔ w = mate p v) ∧
    (∀ w,w ∈ terminals p ∧ adjacent p.1 v w = true ↔ w = terminal p v) := by
  obtain ⟨s,m,t,_⟩ := leg_exact.mp ok
  exact ⟨pick_singleton s,pick_singleton m,pick_singleton t⟩

theorem mate_involution {p : Setup} (ok : ∀ v ∈ middles p,legOK p v = true) {v : Nat} (hv : v ∈ middles p) :
    mate p v ∈ middles p ∧ mate p (mate p v) = v := by
  have mem := ((picks (ok v hv)).2.1 _).mpr rfl
  exact ⟨mem.1,(((picks (ok _ mem.1)).2.1 v).mp ⟨hv,(adjacent_symm ..).trans mem.2⟩).symm⟩

def constraints (p : Setup) : SignedPairs.Cover :=
  (terminals p,(middles p).map (fun v => (terminal p v,terminal p (mate p v),true)) ++
    ((induce p.1 (terminals p)).2).map (fun e => (e.1,e.2,false)))

theorem constraints_exact {p : Setup} (ok : ∀ v ∈ middles p,legOK p v = true) (a : Nat → Hue) :
    Realizes (constraints p) a ↔ Proper (induce p.1 (terminals p)) a ∧
      ∀ v ∈ middles p,a (terminal p v) = a (terminal p (mate p v)) := by
  have complete : SignedPairs.openLinks (constraints p) = (constraints p).2 := by
    unfold SignedPairs.openLinks
    apply List.filter_eq_self.mpr
    intro e used
    have both : e.1 ∈ terminals p ∧ e.2.1 ∈ terminals p := by
      rcases List.mem_append.mp used with same | diff
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp same
        exact ⟨(((picks (ok v hv)).2.2 _).mpr rfl).1,
          (((picks (ok _ (mate_involution ok hv).1)).2.2 _).mpr rfl).1⟩
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp diff
        exact OnePortPeel.induced_scope p.1 (terminals p) _ he
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr both.1,List.contains_iff_mem.mpr both.2⟩
  have arc {a b : Nat} (first : (a,b) ∈ (induce p.1 (terminals p)).2) : (a,b,false) ∈ (constraints p).2 :=
    List.mem_append_right _ (List.mem_map_of_mem first)
  simp only [Realizes,complete]
  constructor
  · intro h
    have apart {x y : Nat} (hits : (x,y) ∈ (induce p.1 (terminals p)).2) : a x ≠ a y :=
      fun same => (Bool.eq_false_iff.mp (h _ (arc hits))) (beq_iff_eq.mpr same)
    refine ⟨fun x _ y _ edge => (adjacent_iff.mp edge).elim apart (fun back => (apart back).symm),?_⟩
    intro v hv
    exact beq_iff_eq.mp (h _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
  · rintro ⟨proper,same⟩ e used
    rcases List.mem_append.mp used with merge | keep
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp merge
      exact beq_iff_eq.mpr (same v hv)
    · obtain ⟨l,listed,rfl⟩ := List.mem_map.mp keep
      obtain ⟨aLive,bLive⟩ := OnePortPeel.induced_scope p.1 (terminals p) _ listed
      exact Bool.eq_false_iff.mpr (fun hit => proper _ aLive _ bLive (adjacent_iff.mpr (.inl listed)) (beq_iff_eq.mp hit))

private theorem anchor_unique {p : Setup} (shell : Shell p) : (slots p.2.1).Nodup := (List.nodup_append.mp shell.unique).1
private theorem stem_unique {p : Setup} (shell : Shell p) : (slots p.2.2).Nodup := (List.nodup_append.mp shell.unique).2.1

private theorem separate {p : Setup} (shell : Shell p) {v : Nat} (ha : v ∈ slots p.2.1) (hs : v ∈ slots p.2.2) : False :=
  (List.nodup_append.mp shell.unique).2.2 v ha v hs rfl

private theorem anchor_paints {p : Setup} (shell : Shell p) {f : Nat → Hue} (proper : Proper p.1 f) :
    Function.Injective (f ∘ slot p.2.1) := by
  intro i j same
  by_contra different
  have left : slot p.2.1 i ∈ slots p.2.1 := slots_full.mpr ⟨i,rfl⟩
  have right : slot p.2.1 j ∈ slots p.2.1 := slots_full.mpr ⟨j,rfl⟩
  have edge := (shell.clique _ left _ right).trans (bne_iff_ne.mpr (fun same => different (slot_injective (anchor_unique shell) same)))
  exact proper _ (shell.live (List.mem_append_left _ left)) _ (shell.live (List.mem_append_left _ right)) edge same

private theorem stem_chosen_colour {p : Setup} (shell : Shell p) {f : Nat → Hue} (proper : Proper p.1 f) (i : Hue) :
    f (slot p.2.2 i) = f (slot p.2.1 i) := by
  have onto := Finite.injective_iff_surjective.mp (anchor_paints shell proper)
  obtain ⟨j,eq⟩ := onto (f (slot p.2.2 i))
  by_cases same : i = j
  · subst j
    exact eq.symm
  · have link := shell.paired _ (link_slot p i) _ (link_slot p j)
    have edge : adjacent p.1 (slot p.2.2 i) (slot p.2.1 j) = true :=
      link.trans (bne_iff_ne.mpr (fun eq => same (slot_injective (anchor_unique shell) eq)))
    have hs : slot p.2.2 i ∈ slots p.2.2 := slots_full.mpr ⟨i,rfl⟩
    have ha : slot p.2.1 j ∈ slots p.2.1 := slots_full.mpr ⟨j,rfl⟩
    exact (proper _ (shell.live (List.mem_append_right _ hs)) _ (shell.live (List.mem_append_left _ ha)) edge eq.symm).elim

private theorem stem_paints {p : Setup} (shell : Shell p) {f : Nat → Hue} (proper : Proper p.1 f) :
    Function.Injective (f ∘ slot p.2.2) := by
  intro i j eq
  change f (slot p.2.2 i) = f (slot p.2.2 j) at eq
  rw [stem_chosen_colour shell proper i,stem_chosen_colour shell proper j] at eq
  exact anchor_paints shell proper eq

private theorem bank_forces {p : Setup} {v : Nat} (shell : Shell p)
    (legs : ∀ w ∈ middles p,legOK p w = true) (bank : bankOK p v = true)
    {f : Nat → Hue} (proper : Proper p.1 f) : f (terminal p v) = f (terminal p (mate p v)) := by
  by_contra apart
  have injective := stem_paints shell proper
  have onto := Finite.injective_iff_surjective.mp injective
  obtain ⟨i,fi⟩ := onto (f (terminal p v))
  obtain ⟨j,fj⟩ := onto (f (terminal p (mate p v)))
  have off : i ≠ j := fun same => apart (fi.symm.trans (same ▸ fj))
  obtain ⟨r,ri,rj⟩ := CrownSideThreshold.rule_complete i j off
  have colors := CrownSideThreshold.rule_colours r
  let s := slot p.2.2 i
  let t := slot p.2.2 j
  let spare := slot p.2.2 (CrownSideThreshold.spare r)
  have hs : s ∈ slots p.2.2 := slots_full.mpr ⟨i,rfl⟩
  have ht : t ∈ slots p.2.2 := slots_full.mpr ⟨j,rfl⟩
  have different : s ≠ t := fun equal => off (slot_injective (stem_unique shell) equal)
  obtain ⟨w,hw,endL,endR,stemR,stemL⟩ := bank_exact.mp bank _ hs _ ht different
  have other := (mate_involution legs hw).1
  have h₁ := ((picks (legs w hw)).1 _).mpr rfl
  have h₂ := ((picks (legs (mate p w) other)).1 _).mpr rfl
  have h₃ := ((picks (legs w hw)).2.1 _).mpr rfl
  have h₄ := ((picks (legs w hw)).2.2 _).mpr rfl
  have h₅ := ((picks (legs (mate p w) other)).2.2 _).mpr rfl
  have midLive {u : Nat} (hu : u ∈ middles p) : u ∈ p.1.1 := (mem_others.mp (mem_middles.mp hu).1).1
  have terminalLive {u : Nat} (hu : u ∈ terminals p) : u ∈ p.1.1 := (mem_others.mp (mem_terminals.mp hu).1).1
  have no₁ := proper _ (midLive hw) _ (shell.live (List.mem_append_right _ h₁.1)) h₁.2
  have no₂ := proper _ (midLive other) _ (shell.live (List.mem_append_right _ h₂.1)) h₂.2
  have cross := proper _ (midLive hw) _ (midLive other) h₃.2
  have left := proper _ (midLive hw) _ (terminalLive h₄.1) h₄.2
  have right := proper _ (midLive other) _ (terminalLive h₅.1) h₅.2
  rw [stemL] at no₁
  rw [stemR] at no₂
  have ban := (path_excludes_pair (c := f spare) (fun eq => off (injective eq))
    (fun eq => colors.2.1 (ri.trans (injective eq)))
    (fun eq => colors.2.2 (rj.trans (injective eq)))).mp ⟨_,_,no₁,no₂,left.symm,cross,right⟩
  exact ban ⟨(congrArg f endL).trans fi.symm,(congrArg f endR).trans fj.symm⟩

private def fill (own other outer : Hue) : Hue := if outer = other then -(own + other) else other

private theorem fill_exact (own other outer : Hue) (apart : own ≠ other) :
    fill own other outer ≠ own ∧ fill own other outer ≠ outer ∧ fill own other outer ≠ fill other own outer :=
  (by decide +kernel : ∀ a b c : Hue,a ≠ b → fill a b c ≠ a ∧ fill a b c ≠ c ∧ fill a b c ≠ fill b a c) own other outer apart

private def extend (p : Setup) (a : Nat → Hue) (v : Nat) : Hue :=
  if v ∈ slots p.2.1 then hue p.2.1 v else if v ∈ slots p.2.2 then hue p.2.2 v
  else if v ∈ middles p then fill (hue p.2.2 (stemAt p v)) (hue p.2.2 (stemAt p (mate p v))) (a (terminal p v)) else a v

private theorem extension {p : Setup} (shell : Shell p) (ok : ∀ v ∈ middles p,legOK p v = true)
    {f : Nat → Hue} (proper : Proper (induce p.1 (terminals p)) f)
    (same : ∀ v ∈ middles p,f (terminal p v) = f (terminal p (mate p v))) : Proper p.1 (extend p f) := by
  let h := extend p f
  have anchored {v : Nat} (hv : v ∈ slots p.2.1) : h v = hue p.2.1 v := by simp [h,extend,hv]
  have stemmed {v : Nat} (hv : v ∈ slots p.2.2) : h v = hue p.2.2 v := by
    have no : v ∉ slots p.2.1 := fun ha => separate shell ha hv
    simp [h,extend,hv,no]
  have terminally {v : Nat} (hv : v ∈ terminals p) : h v = f v := by
    obtain ⟨where_,none⟩ := mem_terminals.mp hv
    obtain ⟨_,ha,hs⟩ := mem_others.mp where_
    simp [h,extend,ha,hs,none]
  have middle {v : Nat} (hv : v ∈ middles p) :
      h v = fill (hue p.2.2 (stemAt p v)) (hue p.2.2 (stemAt p (mate p v))) (f (terminal p v)) := by
    obtain ⟨_,ha,hs⟩ := mem_others.mp (mem_middles.mp hv).1
    simp [h,extend,ha,hs,hv]
  have fills {v : Nat} (hv : v ∈ middles p) :
      let own := hue p.2.2 (stemAt p v)
      let other := hue p.2.2 (stemAt p (mate p v))
      let color := f (terminal p v)
      fill own other color ≠ own ∧ fill own other color ≠ color ∧ fill own other color ≠ fill other own color := by
    have mateIn := (mate_involution ok hv).1
    obtain ⟨i,eqI⟩ := slots_full.mp (((picks (ok v hv)).1 _).mpr rfl).1
    obtain ⟨j,eqJ⟩ := slots_full.mp (((picks (ok _ mateIn)).1 _).mpr rfl).1
    have unequal := (leg_exact.mp (ok v hv)).2.2.2
    have apart : hue p.2.2 (stemAt p v) ≠ hue p.2.2 (stemAt p (mate p v)) := by
      rw [eqI,eqJ,hue_slot (stem_unique shell),hue_slot (stem_unique shell)]
      intro bad
      exact unequal (eqI.trans ((congrArg (slot p.2.2) bad).trans eqJ.symm))
    exact fill_exact _ _ (f (terminal p v)) apart
  have anchorEdge {x y : Nat} (hx : x ∈ slots p.2.1) (hy : y ∈ p.1.1) (edge : adjacent p.1 x y = true) : h x ≠ h y := by
    obtain ⟨i,rfl⟩ := slots_full.mp hx
    by_cases ya : y ∈ slots p.2.1
    · obtain ⟨j,rfl⟩ := slots_full.mp ya
      have d := bne_iff_ne.mp ((shell.clique _ hx _ ya).symm.trans edge)
      rw [anchored hx,anchored ya,hue_slot (anchor_unique shell),hue_slot (anchor_unique shell)]
      exact fun same => d (congrArg (slot p.2.1) same)
    · by_cases ys : y ∈ slots p.2.2
      · obtain ⟨j,rfl⟩ := slots_full.mp ys
        have pattern := shell.paired _ (link_slot p j) _ (link_slot p i)
        have hit : adjacent p.1 (slot p.2.2 j) (slot p.2.1 i) = true := (adjacent_symm ..).trans edge
        have d := bne_iff_ne.mp (pattern.symm.trans hit)
        rw [anchored hx,stemmed ys,hue_slot (anchor_unique shell),hue_slot (stem_unique shell)]
        exact fun same => d (congrArg (slot p.2.1) same.symm)
      · exact (Bool.false_ne_true ((shell.outside _ (mem_others.mpr ⟨hy,ya,ys⟩) _ hx).symm.trans
          ((adjacent_symm ..).trans edge))).elim
  have stemEdge {x y : Nat} (hx : x ∈ slots p.2.2) (hy : y ∈ p.1.1) (edge : adjacent p.1 x y = true) : h x ≠ h y := by
    by_cases ya : y ∈ slots p.2.1
    · exact (anchorEdge ya (shell.live (List.mem_append_right _ hx)) ((adjacent_symm ..).trans edge)).symm
    · by_cases ys : y ∈ slots p.2.2
      · exact (Bool.false_ne_true ((shell.independent _ hx _ ys).symm.trans edge)).elim
      · have ym := mem_middles.mpr ⟨mem_others.mpr ⟨hy,ya,ys⟩,x,hx,(adjacent_symm ..).trans edge⟩
        have ref := ((picks (ok _ ym)).1 x).mp ⟨hx,(adjacent_symm ..).trans edge⟩
        rw [stemmed hx,middle ym,ref]
        exact (fills ym).1.symm
  intro x hx y hy edge
  change h x ≠ h y
  by_cases xa : x ∈ slots p.2.1
  · exact anchorEdge xa hy edge
  by_cases xs : x ∈ slots p.2.2
  · exact stemEdge xs hy edge
  by_cases ya : y ∈ slots p.2.1
  · exact (anchorEdge ya hx ((adjacent_symm ..).trans edge)).symm
  by_cases ys : y ∈ slots p.2.2
  · exact (stemEdge ys hx ((adjacent_symm ..).trans edge)).symm
  have xo := mem_others.mpr ⟨hx,xa,xs⟩
  have yo := mem_others.mpr ⟨hy,ya,ys⟩
  by_cases xm : x ∈ middles p
  · by_cases ym : y ∈ middles p
    · have eq := ((picks (ok _ xm)).2.1 y).mp ⟨ym,edge⟩
      subst y
      rw [middle xm,middle ym,(mate_involution ok xm).2,← same x xm]
      exact (fills xm).2.2
    · have yt := mem_terminals.mpr ⟨yo,ym⟩
      rw [middle xm,terminally yt,((picks (ok _ xm)).2.2 y).mp ⟨yt,edge⟩]
      exact (fills xm).2.1
  · have xt := mem_terminals.mpr ⟨xo,xm⟩
    by_cases ym : y ∈ middles p
    · rw [terminally xt,middle ym,((picks (ok _ ym)).2.2 x).mp ⟨xt,(adjacent_symm ..).trans edge⟩]
      exact (fills ym).2.1.symm
    · have yt := mem_terminals.mpr ⟨yo,ym⟩
      rw [terminally xt,terminally yt]
      exact proper _ xt _ yt ((induced_adjacent xt yt).trans edge)

def reduced (p : Setup) : Graph := SignedPairs.PaletteQuotient.graph (constraints p)

theorem reduced_exact {p : Setup} (good : ready p = true) : Colourable (reduced p) 3 ↔ Colourable p.1 3 := by
  obtain ⟨shell,legs,banks⟩ := ready_exact.mp good
  rw [reduced,SignedPairs.PaletteQuotient.colourable_exact]
  constructor
  · rintro ⟨f,fit⟩
    obtain ⟨proper,same⟩ := (constraints_exact legs f).mp fit
    exact ⟨extend p f,extension shell legs proper same⟩
  · rintro ⟨f,proper⟩
    apply Exists.intro f
    apply (constraints_exact legs f).mpr
    exact ⟨fun x hx y hy edge => proper _ (mem_others.mp (mem_terminals.mp hx).1).1
      _ (mem_others.mp (mem_terminals.mp hy).1).1 ((induced_adjacent hx hy).symm.trans edge),
      fun v hv => bank_forces shell legs (banks v hv) proper⟩

end CanonicalResidual.ColourApexFold.PalettePaths
