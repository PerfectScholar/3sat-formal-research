import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWord
import Mathlib.Data.List.Sublists

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

abbrev Anchors := Nat × Nat
abbrev Slot := Word × Bool
abbrev Card := Nat × List Slot
abbrev Selection := Nat × Slot

def orient (w : Word) (flip : Bool) : Word :=
  tabulate fun a b => signedValue (readBit w a b) flip

theorem read_orient (w : Word) (flip a b : Bool) :
    readBit (orient w flip) a b = signedValue (readBit w a b) flip := read_tabulate ..

def keys : List Word := words.filter fun w => !readBit w false false

theorem keys_count : keys.length = 8 := by decide +kernel

theorem key_complete (w : Word) : ∃ k ∈ keys,∃ flip,orient k flip = w := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := w
  cases a
  · exact ⟨((false,b),(c,d)),by simp [keys,all_words,readBit],false,rfl⟩
  · exact ⟨((false,!b),(!c,!d)),by simp [keys,all_words,readBit],true,by
      simp [orient,tabulate,readBit,signedValue]⟩

theorem key_unique {a b : Word} (left : a ∈ keys) (right : b ∈ keys) {flip : Bool}
    (same : orient a flip = b) : a = b ∧ flip = false := by
  have hl : readBit a false false = false := by simpa only [keys,List.mem_filter,
    Bool.not_eq_true'] using (List.mem_filter.mp left).2
  have hr : readBit b false false = false := by simpa only [keys,List.mem_filter,
    Bool.not_eq_true'] using (List.mem_filter.mp right).2
  have h := congrArg (fun w => readBit w false false) same
  simp only [read_orient,hl,hr] at h
  have pos : flip = false := by cases flip <;> simp [signedValue] at h ⊢
  refine ⟨?_,pos⟩
  subst flip
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := a
  exact same

def offer (m : Masks) (key : Word) : Option Slot :=
  if fits m key then some (key,false)
  else if fits m (orient key true) then some (key,true) else none

def options (known : List Report) (pair : Anchors) (v : Nat) : List Slot :=
  if admissible (v,pair) then
    let required := masks known (v,pair)
    keys.filterMap (offer required)
  else []

def cards (known : List Report) (names : List Nat) (pair : Anchors) : List Card :=
  (names.map fun v => (v,options known pair v)).filter fun r => !r.2.isEmpty

theorem offer_sound {m : Masks} {key : Word} {s : Slot} (hit : offer m key = some s) :
    s.1 = key ∧ fits m (orient s.1 s.2) = true := by
  unfold offer at hit
  split at hit
  · next ready =>
    cases hit
    exact ⟨rfl,by obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := key; exact ready⟩
  · split at hit
    · next ready =>
      cases hit
      exact ⟨rfl,ready⟩
    · cases hit

theorem offer_complete {m : Masks} {key : Word} {flip : Bool}
    (hit : fits m (orient key flip) = true) : ∃ s, offer m key = some s := by
  have noFlip : orient key false = key := by obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := key; rfl
  by_cases pos : fits m key = true
  · exact ⟨(key,false),by simp [offer,pos]⟩
  · cases flip
    · exact False.elim (pos (by simpa only [noFlip] using hit))
    · exact ⟨(key,true),by simp [offer,pos,hit]⟩

theorem options_sound {known : List Report} {pair : Anchors} {v : Nat} {s : Slot}
    (found : s ∈ options known pair v) :
    admissible (v,pair) = true ∧ s.1 ∈ keys ∧ fits (masks known (v,pair)) (orient s.1 s.2) = true := by
  unfold options at found
  split at found
  · next legal =>
    obtain ⟨key,inKeys,hit⟩ := List.mem_filterMap.mp found
    obtain ⟨same,ok⟩ := offer_sound hit
    exact ⟨legal,same ▸ inKeys,ok⟩
  · simp at found

theorem options_complete_at_key {known : List Report} {pair : Anchors} {v : Nat} {key : Word}
    {flip : Bool} (legal : admissible (v,pair) = true) (inKeys : key ∈ keys)
    (good : fits (masks known (v,pair)) (orient key flip) = true) :
    ∃ s ∈ options known pair v,s.1 = key := by
  obtain ⟨s,h⟩ := offer_complete good
  refine ⟨s,?_,(offer_sound h).1⟩
  simp only [options,legal,ite_true,List.mem_filterMap]
  exact ⟨key,inKeys,h⟩

theorem options_complete {known : List Report} {pair : Anchors} {v : Nat} {w : Word}
    (legal : admissible (v,pair) = true) (good : fits (masks known (v,pair)) w = true) :
    ∃ s ∈ options known pair v,∃ flip,orient s.1 flip = w := by
  obtain ⟨key,inKeys,flip,e⟩ := key_complete w
  obtain ⟨s,hs,same⟩ := options_complete_at_key legal inKeys (e ▸ good)
  exact ⟨s,hs,flip,same ▸ e⟩

theorem cards_member {known : List Report} {names : List Nat} {pair : Anchors} {r : Card}
    (hr : r ∈ cards known names pair) :
    r.1 ∈ names ∧ r.2 = options known pair r.1 ∧ r.2 ≠ [] := by
  obtain ⟨raw,nonempty⟩ := List.mem_filter.mp hr
  obtain ⟨n,live,rfl⟩ := List.mem_map.mp raw
  exact ⟨live,rfl,by simpa using nonempty⟩

theorem cards_names_nodup {known : List Report} {names : List Nat} {pair : Anchors}
    (nd : names.Nodup) : ((cards known names pair).map Prod.fst).Nodup := by
  have sub := List.filter_sublist (p := fun (r : Card) => !r.2.isEmpty)
    (l := names.map fun v => (v,options known pair v))
  have order : ((cards known names pair).map Prod.fst).Sublist names := by
    simpa [cards,List.map_map,Function.comp_def] using sub.map Prod.fst
  exact order.nodup nd

def covers (board : List Card) (chosen : List Word) : Bool :=
  board.all fun r => r.2.any fun s => chosen.contains s.1

theorem covers_exact {board : List Card} {chosen : List Word} :
    covers board chosen = true ↔ ∀ r ∈ board,∃ s ∈ r.2,s.1 ∈ chosen := by
  simp only [covers,List.all_eq_true,List.any_eq_true,List.contains_iff_mem]

theorem cards_covered (known : List Report) (names : List Nat) (pair : Anchors) :
    covers (cards known names pair) keys = true := by
  apply covers_exact.mpr
  intro r used
  obtain ⟨_,same,ne⟩ := cards_member used
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨s,hs,(options_sound (same ▸ hs)).2.1⟩

theorem covers_fits {known : List Report} {names : List Nat} {pair : Anchors} {palette : List Word}
    (valid : palette ⊆ keys) :
    covers (cards known names pair) palette = true ↔
      ∀ v ∈ names,options known pair v ≠ [] →
        ∃ k ∈ palette,∃ flip,fits (masks known (v,pair)) (orient k flip) = true := by
  constructor
  · intro covered v live eligible
    have hr : (v,options known pair v) ∈ cards known names pair := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,live,rfl⟩,by simpa using eligible⟩
    obtain ⟨s,hs,key⟩ := covers_exact.mp covered _ hr
    exact ⟨s.1,key,s.2,(options_sound hs).2.2⟩
  · intro every
    apply covers_exact.mpr
    intro r found
    obtain ⟨live,h,nonempty⟩ := cards_member found
    rw [h] at nonempty ⊢
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ nonempty
    have admission := (options_sound hs).1
    obtain ⟨k,hk,flip,fit⟩ := every r.1 live nonempty
    obtain ⟨slot,used,key⟩ := options_complete_at_key admission (valid hk) fit
    exact ⟨slot,used,key ▸ hk⟩

def catalogue : List (List Word) := keys.sublists.insertionSort (fun l r => l.length ≤ r.length)

theorem catalogue_count : catalogue.length = 256 := by decide +kernel

theorem mem_catalogue {l : List Word} : l ∈ catalogue ↔ l.Sublist keys := by
  simp only [catalogue,List.mem_insertionSort,List.mem_sublists]

def minimum (board : List Card) : List Word :=
  (catalogue.find? (covers board)).getD keys

private theorem min_find {board : List Card} (ready : covers board keys = true) :
    ∃ ks,catalogue.find? (covers board) = some ks := by
  cases h : catalogue.find? (covers board) with
  | some ks => exact ⟨ks,rfl⟩
  | none => exact False.elim ((List.find?_eq_none.mp h keys (mem_catalogue.mpr (.refl _))) ready)

theorem minimum_sound {board : List Card} (ready : covers board keys = true) :
    (minimum board).Sublist keys ∧ covers board (minimum board) = true := by
  obtain ⟨ks,hs⟩ := min_find ready
  simpa [minimum,hs] using And.intro
    (mem_catalogue.mp (List.mem_of_find?_eq_some hs)) (List.find?_some hs)

theorem minimum_optimal {board : List Card} {other : List Word}
    (ready : covers board keys = true) (h : covers board other = true)
    (valid : other ⊆ keys) : (minimum board).length ≤ other.length := by
  let normalized := keys.filter (fun k => other.contains k)
  have sub : normalized.Sublist keys := List.filter_sublist
  have hit : covers board normalized = true := by
    apply covers_exact.mpr
    intro r hr
    obtain ⟨s,hs,chosen⟩ := covers_exact.mp h r hr
    exact ⟨s,hs,List.mem_filter.mpr ⟨valid chosen,List.contains_iff_mem.mpr chosen⟩⟩
  have nd : keys.Nodup := by decide +kernel
  have size : normalized.length ≤ other.length :=
    (sub.nodup nd).length_le_of_subset (fun _ hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2)
  obtain ⟨ks,chosen⟩ := min_find ready
  obtain ⟨_,pre,post,sorted,no⟩ := List.find?_eq_some_iff_append.mp chosen
  have rank : catalogue.Pairwise (fun l r => l.length ≤ r.length) := by
    let r (x y : List Word) := x.length ≤ y.length
    let : IsTrans (List Word) r := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
    let : Std.Total r := ⟨fun x y => Nat.le_total x.length y.length⟩
    exact List.pairwise_insertionSort r _
  have old : normalized ∈ catalogue := mem_catalogue.mpr sub
  rw [sorted,List.mem_append] at old
  rcases old with before | after
  · have impossible := no normalized before
    rw [hit] at impossible
    cases impossible
  · rcases List.mem_cons.mp after with same | tail
    · simpa [minimum,chosen,same] using size
    · rw [sorted,List.pairwise_append,List.pairwise_cons] at rank
      have shorter : ks.length ≤ normalized.length := rank.2.1.1 normalized tail
      simpa [minimum,chosen] using shorter.trans size

def select (chosen : List Word) (r : Card) : Option Selection :=
  (r.2.find? fun s => chosen.contains s.1).map (r.1,·)

def assign (board : List Card) (chosen : List Word) : List Selection :=
  board.filterMap (select chosen)

theorem assign_member {board : List Card} {chosen : List Word} {s : Selection}
    (used : s ∈ assign board chosen) :
    ∃ r ∈ board,s.1 = r.1 ∧ s.2 ∈ r.2 ∧ s.2.1 ∈ chosen := by
  obtain ⟨r,hr,seen⟩ := List.mem_filterMap.mp used
  unfold select at seen
  cases h : r.2.find? (fun a => chosen.contains a.1) with
  | none => rw [h] at seen; cases seen
  | some t =>
    have same : (r.1,t) = s := by simpa only [h,Option.map_some,Option.some.injEq] using seen
    subst s
    exact ⟨r,hr,rfl,List.mem_of_find?_eq_some h,List.contains_iff_mem.mp (List.find?_some (p := fun a : Slot => chosen.contains a.1) h)⟩

theorem assign_names {board : List Card} {chosen : List Word}
    (good : covers board chosen = true) :
    (assign board chosen).map Prod.fst = board.map Prod.fst := by
  induction board with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨t,ht,key⟩ := covers_exact.mp good r (by simp)
    cases found : r.2.find? (fun s => chosen.contains s.1) with
    | none => exact False.elim ((List.find?_eq_none.mp found t ht) (List.contains_iff_mem.mpr key))
    | some s =>
      have sub : covers rest chosen = true := covers_exact.mpr
        (fun x hx => covers_exact.mp good x (List.mem_cons_of_mem _ hx))
      simp only [assign,List.filterMap_cons,select,found,Option.map_some,List.map_cons]
      exact congrArg (r.1 :: ·) (ih sub)

#print axioms keys_count
#print axioms key_complete
#print axioms key_unique
#print axioms options_complete
#print axioms covers_fits
#print axioms catalogue_count
#print axioms minimum_sound
#print axioms minimum_optimal
#print axioms assign_names

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover
