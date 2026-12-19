import ResidualPhaseGuardCover
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

namespace CanonicalResidual.ProjectionWidth.GuardCover

open Cslib.Logic.PL Turing.MultiTapeTM
open BinarySubstitution (encCNF)
open WideAuxiliary.JointBoundary.GuardTable (Guard active)

noncomputable def demands {cut : Finset Nat} (f : Context cut → Key) : Key := by
  classical
  exact Finset.univ.biUnion fun b => minimal (f b)

theorem mem_demands {cut : Finset Nat} {f : Context cut → Key} {r : Row} :
    r ∈ demands f ↔ ∃ b, r ∈ minimal (f b) := by
  classical
  simp [demands]

def signalGuard {cut : Finset Nat} (signal : ↥cut → Option Bool) : Guard cut :=
  (Finset.univ : Finset ↥cut).biUnion fun v =>
    match signal v with
    | some s => {(v,s)}
    | none => ∅

theorem mem_signalGuard {cut : Finset Nat} {signal : ↥cut → Option Bool} {l : ↥cut × Bool} :
    l ∈ signalGuard signal ↔ signal l.1 = some l.2 := by
  rcases l with ⟨v,s⟩
  rw [signalGuard,Finset.mem_biUnion]
  constructor
  · rintro ⟨w,_,used⟩
    split at used
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp used)
      assumption
    · exact (Finset.notMem_empty _ used).elim
  · intro agrees
    exact ⟨v,Finset.mem_univ _,by simp [agrees]⟩

def guardUniverse (cut : Finset Nat) : Finset (Guard cut) := Finset.univ.image signalGuard

theorem guardUniverse_count (cut : Finset Nat) : (guardUniverse cut).card ≤ 3 ^ cut.card := by
  classical
  apply (Finset.card_image_le).trans
  simp

theorem active_guard_mem {cut : Finset Nat} {g : Guard cut} {b : Context cut} (on : active g b) :
    g ∈ guardUniverse cut := by
  let signal (v : ↥cut) : Option Bool := if (v,!b v) ∈ g then some (!b v) else none
  refine Finset.mem_image.mpr ⟨signal,Finset.mem_univ _,?_⟩
  ext l
  rw [mem_signalGuard]
  constructor
  · intro h
    dsimp only [signal] at h
    split at h
    · have same := Option.some.inj h
      have mem : (l.1,!b l.1) ∈ g := by assumption
      exact (Prod.ext rfl same : (l.1,!b l.1) = l) ▸ mem
    · cases h
  · intro used
    have off : l.2 = !b l.1 := by
      have distinct := on l used
      change b l.1 ≠ l.2 at distinct
      cases hs : l.2 <;> cases hb : b l.1 <;> simp_all
    have mem : (l.1,!b l.1) ∈ g := by simpa only [← off,Prod.mk.eta] using used
    simp [signal,mem,off]

def LocalCover {cut : Finset Nat} (f : Context cut → Key) (r : Row) (guards : Finset (Guard cut)) : Prop :=
  (∀ g ∈ guards, Legal f ⟨r,g⟩) ∧
    ∀ b, r ∈ minimal (f b) → ∃ g ∈ guards, active g b

noncomputable def candidates {cut : Finset Nat} (f : Context cut → Key) (cap : Nat) (r : Row) :
    Finset (Guard cut) := by
  classical
  exact (guardUniverse cut).filter (fun g => Legal f ⟨r,g⟩ ∧ (rowOf ⟨r,g⟩).card ≤ cap)

noncomputable def coversFor {cut : Finset Nat} (f : Context cut → Key) (cap : Nat) (r : Row) :
    Finset (Finset (Guard cut)) := by
  classical
  exact (candidates f cap r).powerset.filter (LocalCover f r)

theorem mem_coversFor {cut : Finset Nat} {f : Context cut → Key} {cap : Nat} {r : Row}
    {gs : Finset (Guard cut)} :
    gs ∈ coversFor f cap r ↔ gs ⊆ candidates f cap r ∧ LocalCover f r gs := by
  classical
  simp only [coversFor,Finset.mem_filter,Finset.mem_powerset]

theorem cover_search_bound {cut : Finset Nat} (f : Context cut → Key) (cap : Nat) (r : Row) :
    (candidates f cap r).powerset.card ≤ 2 ^ (3 ^ cut.card) := by
  classical
  rw [Finset.card_powerset]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Finset.card_filter_le _ _).trans (guardUniverse_count cut)

noncomputable def guardsAt {cut : Finset Nat} (es : List (Piece cut)) (r : Row) : Finset (Guard cut) := by
  classical
  exact ((es.filter (fun e => decide (e.body = r))).map Piece.guard).toFinset

theorem mem_guardsAt {cut : Finset Nat} {es : List (Piece cut)} {r : Row} {g : Guard cut} :
    g ∈ guardsAt es r ↔ ∃ e ∈ es, e.body = r ∧ e.guard = g := by
  classical
  simp only [guardsAt,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq, and_assoc]

theorem guardsAt_valid {cut : Finset Nat} {f : Context cut → Key} {cap : Nat}
    {es : List (Piece cut)} (valid : ∀ e ∈ es, Legal f e ∧ (rowOf e).card ≤ cap ∧ ∃ b, active e.guard b)
    (cover : Covers f es) (r : Row) : guardsAt es r ∈ coversFor f cap r := by
  classical
  refine mem_coversFor.mpr ⟨?_,?_,?_⟩
  · intro gd hgd
    obtain ⟨e,he,same,tag⟩ := mem_guardsAt.mp hgd
    have asPair : e = ⟨r,gd⟩ := by cases e; cases same; cases tag; rfl
    subst e
    obtain ⟨legal,bound,b,on⟩ := valid _ he
    exact Finset.mem_filter.mpr ⟨active_guard_mem on,legal,bound⟩
  · intro gd hgd
    obtain ⟨e,he,same,tag⟩ := mem_guardsAt.mp hgd
    have asPair : e = ⟨r,gd⟩ := by cases e; cases same; cases tag; rfl
    exact asPair ▸ (valid e he).1
  · intro b hr
    obtain ⟨e,he,same,on⟩ := cover b r hr
    exact ⟨e.guard,mem_guardsAt.mpr ⟨e,he,same,rfl⟩,on⟩

noncomputable def assemble {cut : Finset Nat} (f : Context cut → Key)
    (choose : Row → Finset (Guard cut)) : List (Piece cut) :=
  (demands f).toList.flatMap fun r => (choose r).toList.map (Piece.mk r)

theorem mem_assemble {cut : Finset Nat} {f : Context cut → Key} {choose : Row → Finset (Guard cut)}
    {e : Piece cut} : e ∈ assemble f choose ↔ e.body ∈ demands f ∧ e.guard ∈ choose e.body := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    exact ⟨Finset.mem_toList.mp hr,Finset.mem_toList.mp hg⟩
  · obtain ⟨r,g⟩ := e
    rintro ⟨hr,hg⟩
    exact List.mem_flatMap.mpr ⟨r,Finset.mem_toList.mpr hr,List.mem_map_of_mem (Finset.mem_toList.mpr hg)⟩

theorem covers_assemble {cut : Finset Nat} {f : Context cut → Key} {cap : Nat}
    {choose : Row → Finset (Guard cut)}
    (valid : ∀ r ∈ demands f, choose r ∈ coversFor f cap r) :
    (∀ e ∈ assemble f choose, Legal f e ∧ (rowOf e).card ≤ cap) ∧ Covers f (assemble f choose) := by
  classical
  constructor
  · intro e he
    obtain ⟨hr,hg⟩ := mem_assemble.mp he
    have options := (mem_coversFor.mp (valid e.body hr)).1 hg
    exact (Finset.mem_filter.mp options).2
  · intro b r hr
    have need := mem_demands.mpr ⟨b,hr⟩
    obtain ⟨g,hg,on⟩ := (mem_coversFor.mp (valid r need)).2.2 b hr
    exact ⟨⟨r,g⟩,mem_assemble.mpr ⟨need,hg⟩,rfl,on⟩

theorem width_iff_local_covers {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) (cap : Nat) :
    (∃ g : CNF Nat, (∀ a, g.eval a = true ↔ Model f a) ∧ (∀ c ∈ g, c.length ≤ cap)) ↔
      ∀ r ∈ demands f, (coversFor f cap r).Nonempty := by
  classical
  constructor
  · rintro ⟨g,exactRep,wide⟩ r _
    obtain ⟨es,valid,cover,_,_,fits⟩ := normalize stable exactRep
    refine ⟨guardsAt es r,guardsAt_valid ?_ cover r⟩
    · intro e he
      obtain ⟨c,hc,_,bound⟩ := fits e he
      obtain ⟨legal,b,_,on⟩ := valid e he
      exact ⟨legal,bound.trans (wide c hc),b,on⟩
  · intro existsLocal
    let choose (r : Row) : Finset (Guard cut) :=
      if hr : r ∈ demands f then (existsLocal r hr).choose else ∅
    have valid (r : Row) (hr : r ∈ demands f) : choose r ∈ coversFor f cap r := by
      simpa only [choose,dite_eq_left hr] using (existsLocal r hr).choose_spec
    obtain ⟨legal,cover⟩ := covers_assemble valid
    refine ⟨compile (assemble f choose),compile_exact (fun e he => (legal e he).1) cover,?_⟩
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    simpa only [Finset.length_toList] using (legal e he).2

def charge {cut : Finset Nat} (weight : Piece cut → Nat) (es : List (Piece cut)) : Nat :=
  (es.map weight).sum

noncomputable def bitWeight {cut : Finset Nat} (e : Piece cut) : Nat :=
  (frame (BatchBinary.encRow (rowOf e).toList)).length

theorem charge_encoding {cut : Finset Nat} (es : List (Piece cut)) :
    (encCNF (compile es)).length = charge bitWeight es := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    simp only [compile,List.map_cons,encCNF,encList_cons,List.length_append,charge,List.sum_cons,
      bitWeight] at ih ⊢
    rw [ih]

noncomputable def replaceBody {cut : Finset Nat} (es : List (Piece cut)) (r : Row)
    (guards : Finset (Guard cut)) : List (Piece cut) :=
  (es.filter (fun e => decide (e.body ≠ r))) ++ guards.toList.map (Piece.mk r)

theorem replace_exact {cut : Finset Nat} {f : Context cut → Key} {es : List (Piece cut)}
    (legal : ∀ e ∈ es, Legal f e) (cover : Covers f es)
    {r : Row} {guards : Finset (Guard cut)} (localCover : LocalCover f r guards) (a : Nat → Bool) :
    (compile (replaceBody es r guards)).eval a = true ↔ Model f a := by
  apply compile_exact
  · intro e he
    rcases List.mem_append.mp he with old | new
    · exact legal e (List.mem_filter.mp old).1
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp new
      exact localCover.1 g (Finset.mem_toList.mp hg)
  · intro b s hs
    by_cases same : s = r
    · subst s
      obtain ⟨g,hg,on⟩ := localCover.2 b hs
      exact ⟨⟨r,g⟩,List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hg)),rfl,on⟩
    · obtain ⟨e,he,body,on⟩ := cover b s hs
      exact ⟨e,List.mem_append_left _ (List.mem_filter.mpr ⟨he,decide_eq_true (body ▸ same)⟩),body,on⟩

theorem charge_partition {cut : Finset Nat} (weight : Piece cut → Nat) (es : List (Piece cut)) (r : Row) :
    charge weight es =
      charge weight (es.filter (fun e => decide (e.body ≠ r))) +
      charge weight (es.filter (fun e => decide (e.body = r))) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.body = r <;> simp [charge,h] at ih ⊢ <;> omega

theorem replace_charge {cut : Finset Nat} (weight : Piece cut → Nat) (es : List (Piece cut)) (r : Row)
    (guards : Finset (Guard cut)) :
    charge weight (replaceBody es r guards) =
      charge weight (es.filter (fun e => decide (e.body ≠ r))) +
      charge weight (guards.toList.map (Piece.mk r)) := by
  simp only [replaceBody,charge,List.map_append,List.sum_append]

end CanonicalResidual.ProjectionWidth.GuardCover
