import ResidualPhaseChoiceTernaryDenialPairAbsorption

/-! Denials (a,b,c) with the same (a,b) share a witness row. Its third
option requires every recorded third offer to be absent. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Factoring

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Ternary (Entry)

abbrev Group := Edge × List Choice
abbrev Book := List (Group × Nat)

def groupKey (t : Entry) : Edge := (t.1,t.2.1)

def thirds (xs : List Entry) (k : Edge) : List Choice :=
  ((xs.filter (fun t => groupKey t == k)).map (fun t => t.2.2)).dedup

def groups (xs : List Entry) : List Group :=
  ((xs.map groupKey).dedup).map fun k => (k,thirds xs k)

def representative (g : Group) : Entry := (g.1.1,g.1.2,g.2.headD (0,0,true))

def prototypes (xs : List Entry) : List Entry := (groups xs).map representative

def book (ds : List Domain) (xs : List Entry) : Book := (groups xs).zipIdx (cutoff ds)

def tailsAt (b : Book) (i : Nat) : List Choice :=
  ((b.find? (fun g => g.2 == i)).map (fun g => g.1.2)).getD []

def excludes (b : Book) (a c : Choice) : Bool :=
  a.2 == (2,true) && (tailsAt b a.1).contains c

def retains (b : Book) (e : Edge) : Bool :=
  !(excludes b e.1 e.2 || excludes b e.2 e.1)

def compileFactored (s : State) (xs : List Entry) : State :=
  let core := compile s (prototypes xs)
  (core.1,core.2.filter (retains (book s.1 xs)))

set_option maxHeartbeats 4100000
set_option maxRecDepth 11000

theorem group_entry {xs : List Entry} {g : Group} (grouped : g ∈ groups xs) {c : Choice} (hc : c ∈ g.2) :
    (g.1.1,g.1.2,c) ∈ xs := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp grouped
  obtain ⟨t,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hc)
  obtain ⟨found,equal⟩ := List.mem_filter.mp seen
  have eq := beq_iff_eq.mp equal
  change groupKey t = k at eq
  subst k
  exact found

theorem entry_group {xs : List Entry} {t : Entry} (live : t ∈ xs) :
    ∃ g ∈ groups xs, g.1 = groupKey t ∧ t.2.2 ∈ g.2 := by
  refine ⟨(groupKey t,thirds xs (groupKey t)),?_ ,rfl,?_⟩
  · exact List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem live))
  · exact List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨live,by simp⟩))

theorem group_nonempty {xs : List Entry} {g : Group} (grouped : g ∈ groups xs) : g.2 ≠ [] := by
  obtain ⟨k,used,rfl⟩ := List.mem_map.mp grouped
  obtain ⟨t,live,key⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  have has : t.2.2 ∈ thirds xs k := List.mem_dedup.mpr
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨live,beq_iff_eq.mpr key⟩))
  exact List.ne_nil_of_mem has

theorem prototype_mem {xs : List Entry} {g : Group} (grouped : g ∈ groups xs) :
    representative g ∈ xs := by
  apply group_entry grouped
  cases h : g.2 with
  | nil => exact (group_nonempty grouped h).elim
  | cons c cs => simp

theorem group_projection {xs : List Entry} {w : Nat → Lit} :
    (∀ t ∈ xs, Avoids w t) ↔
      ∀ g ∈ groups xs, w g.1.1.1 ≠ g.1.1.2 ∨ w g.1.2.1 ≠ g.1.2.2 ∨
        ∀ c ∈ g.2, w c.1 ≠ c.2 := by
  constructor
  · intro safe g hg
    by_cases a : w g.1.1.1 = g.1.1.2
    · by_cases b : w g.1.2.1 = g.1.2.2
      · exact Or.inr (Or.inr (fun c hc => by
          have h := safe _ (group_entry hg hc)
          simpa [Avoids,a,b] using h))
      · exact Or.inr (Or.inl b)
    · exact Or.inl a
  · intro all t ht
    obtain ⟨g,hg,k,suffix⟩ := entry_group ht
    have h := all g hg
    rw [k] at h
    rcases h with a | b | third
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (third _ suffix))

theorem factored_row_count (s : State) (xs : List Entry) :
    (compileFactored s xs).1.length = s.1.length + ((xs.map groupKey).dedup).length := by
  change (compile s (prototypes xs)).1.length = _
  rw [JointClosure.Absorption.compiled_row_count]
  simp [prototypes,groups]

theorem factored_unique {s : State} (unique : Unique s) (xs : List Entry) :
    Unique (compileFactored s xs) := compile_unique unique _

theorem shares_row {s : State} {xs : List Entry} {a b : Entry} (ha : a ∈ xs) (hb : b ∈ xs)
    (distinct : a ≠ b) (same : groupKey a = groupKey b) :
    (compileFactored s xs).1.length < (compile s xs).1.length := by
  rw [factored_row_count,JointClosure.Absorption.compiled_row_count]
  apply Nat.add_lt_add_left
  have bounded : ((xs.map groupKey).dedup).length ≤ xs.length := by
    simpa only [List.length_map] using (List.dedup_sublist (xs.map groupKey)).length_le
  apply lt_of_le_of_ne bounded
  intro eq
  have sameList : (xs.map groupKey).dedup = xs.map groupKey :=
    (List.dedup_sublist _).eq_of_length (by simpa only [List.length_map] using eq)
  have noDup : (xs.map groupKey).Nodup := sameList ▸ List.nodup_dedup _
  exact distinct (List.inj_on_of_nodup_map noDup ha hb same)

private theorem book_index {ds : List Domain} {xs : List Entry} {g : Group × Nat}
    (seen : g ∈ book ds xs) : cutoff ds ≤ g.2 := by
  have id := List.mem_map_of_mem (f := Prod.snd) seen
  rw [book,List.zipIdx_map_snd] at id
  obtain ⟨i,_,eq⟩ := List.mem_range'.mp id
  omega

private theorem book_group {ds : List Domain} {xs : List Entry} {g : Group × Nat}
    (seen : g ∈ book ds xs) : g.1 ∈ groups xs := by
  simpa [book] using List.mem_map_of_mem (f := Prod.fst) seen

private theorem book_numbered (ds : List Domain) (xs : List Entry) :
    numbered ds (prototypes xs) = (book ds xs).map (Prod.map representative id) := by
  unfold numbered prototypes book
  rw [List.zipIdx_map]

private theorem numbered_prototype {ds : List Domain} {xs : List Entry} {g : Group × Nat}
    (seen : g ∈ book ds xs) : (representative g.1,g.2) ∈ numbered ds (prototypes xs) := by
  rw [book_numbered]
  exact List.mem_map_of_mem seen

private theorem tails_owner {ds : List Domain} {xs : List Entry} {g : Group × Nat}
    (seen : g ∈ book ds xs) : tailsAt (book ds xs) g.2 = g.1.2 := by
  unfold tailsAt
  cases h : (book ds xs).find? (fun a => a.2 == g.2) with
  | none => exact ((List.find?_eq_none.mp h) g seen (by simp)).elim
  | some a =>
    have noDuplicates : ((book ds xs).map Prod.snd).Nodup := by
      rw [book,List.zipIdx_map_snd]
      exact List.nodup_range' _
    have same := beq_iff_eq.mp (List.find?_some (p := fun a : Group × Nat => a.2 == g.2) h)
    have eq := List.inj_on_of_nodup_map noDuplicates (List.mem_of_find?_eq_some h) seen same
    simp [eq]

private theorem tails_old {ds : List Domain} {xs : List Entry} {d : Domain} (live : d ∈ ds) :
    tailsAt (book ds xs) d.2 = [] := by
  unfold tailsAt
  have absent : (book ds xs).find? (fun a => a.2 == d.2) = none := by
    apply List.find?_eq_none.mpr
    intro a found equal
    have id : a.2 = d.2 := beq_iff_eq.mp equal
    have upper := old_below live
    have lower := book_index found
    omega
  simp [absent]

private theorem representative_offered {s : State} {xs : List Entry} (offered : ∀ t ∈ xs, Offered s t)
    {t : Entry} (prototype : t ∈ prototypes xs) : Offered s t := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp prototype
  exact offered _ (prototype_mem hg)

private theorem pick_third {w : Nat → Lit} {t : Entry} (selected : pick w t = (2,true)) :
    w t.1.1 = t.1.2 ∧ w t.2.1.1 = t.2.1.2 := by
  unfold pick at selected
  split at selected
  · contradiction
  · rename_i a
    split at selected
    · contradiction
    · rename_i b
      exact ⟨by simpa [bne_iff_ne] using a,by simpa [bne_iff_ne] using b⟩

private theorem filtered_fits {s : State} {xs : List Entry} {w : Nat → Lit} (fit : Fits (compileFactored s xs) w) :
    Fits (compile s (prototypes xs)) w := by
  refine ⟨fit.1,?_⟩
  intro d hd e he apart
  exact allowed_sublist List.filter_sublist (fit.2 d hd e he apart)

private theorem at_offer {s : State} {a : Choice} (live : a ∈ options s.1) {w : Nat → Lit} (chosen : w a.1 = a.2) :
    ∃ d ∈ s.1, offer d (w d.2) = a := by
  obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp live
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨d,hd,by rw [show w d.2 = x from chosen]⟩

private theorem prototype_excludes {s : State} {xs : List Entry} {v : Nat → Lit}
    (fit : Fits (compile s (prototypes xs)) v) {g : Group × Nat} (hg : g ∈ book s.1 xs)
    {a : Choice} (live : a ∈ options s.1) (selected : v a.1 = a.2)
    (atTarget : target (representative g.1) (v g.2) = a) : False := by
  obtain ⟨d,hd,same⟩ := at_offer live selected
  let wRow : Domain := (selector,g.2)
  have existing : d ∈ (compile s (prototypes xs)).1 := List.mem_append_left _ hd
  have fresh : wRow ∈ (compile s (prototypes xs)).1 :=
    List.mem_append_right _ (List.mem_map_of_mem (numbered_prototype hg))
  have apart : wRow.2 ≠ d.2 := Nat.ne_of_gt ((old_below hd).trans_le (book_index hg))
  have pair := (allowed_build (offer_mem fresh (fit.1 wRow fresh)) (offer_mem existing (fit.1 d existing))).mp
    (fit.2 wRow fresh d existing apart)
  have auxRead := lookup_owner (numbered_prototype hg)
  have oldRead := lookup_old (prototypes xs) hd
  have yes : (offer d (v d.2) != target (representative g.1) (v g.2)) = true := by
    simpa only [permits,offer,wRow,auxRead,oldRead] using pair
  exact (bne_iff_ne.mp yes) (same.trans atTarget.symm)

theorem restrict_factored_witness {s : State} {xs : List Entry} (offered : ∀ t ∈ xs, Offered s t)
    {v : Nat → Lit} (fit : Fits (compileFactored s xs) v) : Fits s v ∧ ∀ t ∈ xs, Avoids v t := by
  have raw := filtered_fits fit
  have original := (restrict_witness (fun _ h => representative_offered offered h) raw).1
  refine ⟨original,?_⟩
  apply group_projection.mpr
  intro g hg
  by_cases a : v g.1.1.1 = g.1.1.2
  · by_cases b : v g.1.2.1 = g.1.2.2
    · right
      right
      obtain ⟨slot,live,sameGroup⟩ : ∃ slot ∈ book s.1 xs, slot.1 = g := by
        exact List.mem_map.mp (by simpa [book] using hg)
      let fresh : Domain := (selector,slot.2)
      have hFresh : fresh ∈ (compileFactored s xs).1 :=
        List.mem_append_right _ (List.mem_map_of_mem (numbered_prototype live))
      have firstLive := (offered _ (prototype_mem hg)).1
      have secondLive := (offered _ (prototype_mem hg)).2.1
      have pickSlot : v slot.2 = (2,true) := by
        have offeredSelect := fit.1 fresh hFresh
        change v slot.2 ∈ selector at offeredSelect
        simp only [selector,List.mem_cons,List.not_mem_nil,or_false] at offeredSelect
        rcases offeredSelect with first | second | third
        · have eq : target (representative slot.1) (v slot.2) = g.1.1 := by simp [target,representative,first,sameGroup]
          exact (prototype_excludes raw live firstLive a eq).elim
        · have eq : target (representative slot.1) (v slot.2) = g.1.2 := by simp [target,representative,second,sameGroup]
          exact (prototype_excludes raw live secondLive b eq).elim
        · exact third
      intro c hc selected
      have thirdLive := (offered _ (group_entry hg hc)).2.2
      obtain ⟨d,hd,read⟩ := at_offer thirdLive selected
      have existing : d ∈ (compileFactored s xs).1 := List.mem_append_left _ hd
      have apart : fresh.2 ≠ d.2 := Nat.ne_of_gt ((old_below hd).trans_le (book_index live))
      have yes := (Bool.and_eq_true_iff.mp (fit.2 fresh hFresh d existing apart)).1
      have kept : retains (book s.1 xs) (offer fresh (v fresh.2),offer d (v d.2)) = true :=
        (List.mem_filter.mp (List.contains_iff_mem.mp yes)).2
      have rejected : excludes (book s.1 xs) (offer fresh (v fresh.2)) (offer d (v d.2)) = true := by
        have inTails : c ∈ tailsAt (book s.1 xs) slot.2 := by rw [tails_owner live,sameGroup]; exact hc
        simp [excludes,offer,fresh,pickSlot,show (d.2,v d.2) = c from read,inTails]
      simp [retains,rejected] at kept
    · exact Or.inr (Or.inl b)
  · exact Or.inl a

theorem extend_factored_witness {s : State} {xs : List Entry} (offered : ∀ t ∈ xs, Offered s t)
    {w : Nat → Lit} (base : Fits s w) (avoids : ∀ t ∈ xs, Avoids w t) :
    ∃ v, Fits (compileFactored s xs) v ∧ ∀ d ∈ s.1, v d.2 = w d.2 := by
  let v := extendValue s (prototypes xs) w
  have raw : Fits (compile s (prototypes xs)) v := extend_value_fits base (fun t h => by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    exact avoids _ (prototype_mem hg))
  have retained {d e : Domain} (hd : d ∈ (compileFactored s xs).1) (he : e ∈ (compileFactored s xs).1) :
      excludes (book s.1 xs) (offer d (v d.2)) (offer e (v e.2)) = false := by
    rcases List.mem_append.mp hd with old | aux
    · have none := tails_old (xs := xs) old
      simp [excludes,offer,none]
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp aux
      rw [book_numbered] at ht
      obtain ⟨slot,live,rfl⟩ := List.mem_map.mp ht
      have grouped := book_group live
      have auxRead : v slot.2 = pick w (representative slot.1) := extend_value_numbered w (numbered_prototype live)
      apply Bool.eq_false_iff.mpr
      intro hit
      have pairs := Bool.and_eq_true_iff.mp hit
      have selected : v slot.2 = (2,true) := beq_iff_eq.mp pairs.1
      have contains : offer e (v e.2) ∈ slot.1.2 := by
        have h := List.contains_iff_mem.mp pairs.2
        change offer e (v e.2) ∈ tailsAt (book s.1 xs) slot.2 at h
        simpa only [tails_owner live] using h
      have h := group_projection.mp avoids slot.1 grouped
      have ⟨a,b⟩ := pick_third (auxRead.symm.trans selected)
      have aa : w slot.1.1.1.1 = slot.1.1.1.2 := a
      have bb : w slot.1.1.2.1 = slot.1.1.2.2 := b
      have all : ∀ c ∈ slot.1.2, w c.1 ≠ c.2 := by simpa [aa,bb] using h
      have liveChoice := (offered _ (group_entry grouped contains)).2.2
      obtain ⟨r,hr,seen⟩ := List.mem_flatMap.mp liveChoice
      obtain ⟨x,_,same⟩ := List.mem_map.mp seen
      have id : r.2 = e.2 := congrArg Prod.fst same
      have reverse : lookup (numbered s.1 (prototypes xs)) e.2 = none := by
        rw [← id]
        exact lookup_old _ hr
      have stays : v e.2 = w e.2 := by simp [v,extendValue,reverse]
      exact all _ contains stays.symm
  refine ⟨v,⟨raw.1,?_⟩,fun _ hd => extend_value_old w hd⟩
  intro d hd e he apart
  have prior := Bool.and_eq_true_iff.mp (raw.2 d hd e he apart)
  have a := retained hd he
  have b := retained he hd
  have keepA : retains (book s.1 xs) (offer d (v d.2),offer e (v e.2)) = true := by simp [retains,a,b]
  have keepB : retains (book s.1 xs) (offer e (v e.2),offer d (v d.2)) = true := by simp [retains,a,b]
  exact Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp prior.1,keepA⟩),
     List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp prior.2,keepB⟩)⟩

theorem compile_factored_exact {s : State} {xs : List Entry} (offered : ∀ t ∈ xs, Offered s t) :
    Model (compileFactored s xs) ↔ Model (compile s xs) := by
  rw [compile_exact offered]
  constructor
  · rintro ⟨v,entries,links⟩
    exact ⟨v,restrict_factored_witness offered ⟨entries,links⟩⟩
  · rintro ⟨w,fit,avoids⟩
    obtain ⟨v,⟨entries,links⟩,_⟩ := extend_factored_witness offered fit avoids
    exact ⟨v,entries,links⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Factoring
