import ResidualContextualBinaryFixedHardness

namespace CanonicalResidual.ContextualBinaryPivot.Padding

open Cslib.Logic.PL DistinctSupports
open GuardSupport (prepare alternatives)

def Autarkic {V : Type} (f : CNF V) (ls : List (Literal V)) : Prop :=
  ∀ r ∈ f, (∃ l ∈ r, l.1 ∈ ls.map Prod.fst) → ∃ l ∈ r, l ∈ ls

def autarkicCheck {V : Type} [DecidableEq V] (f : CNF V) (ls : List (Literal V)) : Bool :=
  f.all fun r => !(r.any fun l => (ls.map Prod.fst).contains l.1) || (r.any ls.contains)

theorem autarkicCheck_exact {V : Type} [DecidableEq V] {f : CNF V} {ls : List (Literal V)} :
    autarkicCheck f ls = true ↔ Autarkic f ls := by
  have touch (r : Clause V) : (r.any fun l => (ls.map Prod.fst).contains l.1) = true ↔
      ∃ l ∈ r, l.1 ∈ ls.map Prod.fst := by simp [List.any_eq_true]
  simp only [autarkicCheck,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,touch,List.any_eq_true,List.contains_iff_mem,Autarkic]
  constructor
  · intro h r hr used
    exact (h r hr).resolve_left (fun no => no used)
  · intro h r hr
    by_cases used : ∃ l ∈ r, l.1 ∈ ls.map Prod.fst
    · exact Or.inr (h r hr used)
    · exact Or.inl used

theorem alternative_name {l : Literal Nat} {v : Nat} : l ∈ alternatives v ↔ l.1 = v := by
  obtain ⟨u,b⟩ := l
  cases b <;> simp [alternatives]

private theorem guard_used {f : CNF Nat} {v : Nat} (h : v ∈ f.vars) : alternatives v ∈ (prepare f).1 :=
  List.mem_append_left _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr h))

private theorem cleared_row {f : CNF Nat} {ps : List (GuardSupport.Packing.Pick (Literal Nat))}
    (valid : GuardSupport.Packing.Valid (prepare f).1 ps) {p : GuardSupport.Packing.Pick (Literal Nat)}
    (hp : p ∈ ps) {r : Clause Nat} (hr : r ∈ (prepare f).1) {l : Literal Nat}
    (left : l ∈ p.1) (right : l ∈ r) : ∃ q ∈ ps, q.2 ∈ r := by
  have touch : GuardSupport.Packing.touches ps r = true :=
    List.any_eq_true.mpr ⟨p,hp,(GuardSupport.Packing.overlaps_iff ..).mpr ⟨l,left,right⟩⟩
  have yes : GuardSupport.Packing.hits ps r = true := by
    have test := List.all_eq_true.mp valid.clearsAll r hr
    simpa [touch] using test
  obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp yes
  exact ⟨q,hq,of_decide_eq_true hit⟩

theorem small_picks_are_guards {f : CNF Nat} (shape : DistinctThree f)
    {ps : List (GuardSupport.Packing.Pick (Literal Nat))} (valid : GuardSupport.Packing.Valid (prepare f).1 ps)
    (size : ps.length ≤ 2) {p : GuardSupport.Packing.Pick (Literal Nat)} (hp : p ∈ ps) :
    p.1 = alternatives p.2.1 := by
  obtain ⟨row,sign⟩ := valid.inFormula p hp
  rcases List.mem_append.mp row with old | raw
  · obtain ⟨v,_,eq⟩ := List.mem_map.mp old
    have name := alternative_name.mp (eq.symm ▸ sign)
    exact eq.symm.trans (congrArg alternatives name.symm)
  · let names := (ps.map fun q => q.2.1).toFinset
    have sub : support p.1 ⊆ names := by
      intro v hv
      obtain ⟨l,hl,eq⟩ := support_mem.mp hv
      have used : v ∈ f.vars := CNF.mem_vars.mpr ⟨p.1,raw,l.2,by simpa [← eq] using hl⟩
      have inGuard : l ∈ alternatives v := alternative_name.mpr eq
      obtain ⟨q,hq,hit⟩ := cleared_row valid hp (guard_used used) hl inGuard
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,alternative_name.mp hit⟩)
    have cap : names.card ≤ 2 := (List.toFinset_card_le _).trans (by simpa using size)
    have lower := (shape.1 p.1 raw).2
    have high := Finset.card_le_card sub
    omega

theorem small_batch_autarkic {f : CNF Nat} (shape : DistinctThree f)
    {ps : List (GuardSupport.Packing.Pick (Literal Nat))} (valid : GuardSupport.Packing.Valid (prepare f).1 ps)
    (size : ps.length ≤ 2) : Autarkic f (ps.map Prod.snd) := by
  intro r hr used
  obtain ⟨l,hl,hit⟩ := used
  obtain ⟨m,hm,me⟩ := List.mem_map.mp hit
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  have left : l ∈ p.1 := by rw [small_picks_are_guards shape valid size hp]; exact alternative_name.mpr me.symm
  obtain ⟨q,hq,hit⟩ := cleared_row valid hp (List.mem_append_right _ hr) left hl
  exact ⟨q.2,hit,List.mem_map_of_mem hq⟩

theorem small_batch_distinct_names {f : CNF Nat} (shape : DistinctThree f)
    {ps : List (GuardSupport.Packing.Pick (Literal Nat))} (valid : GuardSupport.Packing.Valid (prepare f).1 ps)
    (size : ps.length ≤ 2) : ((ps.map Prod.snd).map Prod.fst).Nodup := by
  rw [List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply valid.apart.imp_of_mem
  intro p q hp hq disjoint same
  have left := (valid.inFormula p hp).2
  have right : p.2 ∈ q.1 := by
    rw [small_picks_are_guards shape valid size hq]
    exact alternative_name.mpr same
  exact disjoint p.2 left right

theorem small_autarky_impossible {ls : List (Literal (Fin 7))} (used : ls ≠ []) (small : ls.length ≤ 2)
    (distinct : (ls.map Prod.fst).Nodup) :
    ¬ Autarkic template ls := by
  have one : ∀ l : Literal (Fin 7), autarkicCheck template [l] = false := by decide +kernel
  have pair : ∀ l m : Literal (Fin 7), l.1 ≠ m.1 → autarkicCheck template [l,m] = false := by
    decide +kernel
  cases ls with
  | nil => exact (used rfl).elim
  | cons l rest =>
    cases rest with
    | nil => simp [← autarkicCheck_exact,one]
    | cons m rest =>
      have empty : rest = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at small
        omega
      subst rest
      have different : l.1 ≠ m.1 := by simpa using distinct
      simp [← autarkicCheck_exact,pair l m different]

private def inside (v : Nat) (ls : List (Literal Nat)) : List (Literal (Fin 7)) :=
  (ls.filter fun l => l.1 / 7 == v).map fun l => (Fin.ofNat 7 l.1,l.2)

private theorem inside_mem {v : Nat} {ls : List (Literal Nat)} {l : Literal (Fin 7)} :
    l ∈ inside v ls ↔ (address v l.1,l.2) ∈ ls := by
  constructor
  · intro used
    obtain ⟨n,hn,same⟩ := List.mem_map.mp used
    obtain ⟨hls,owner⟩ := List.mem_filter.mp hn
    replace owner := beq_iff_eq.mp owner
    have part : n.1 % 7 = l.1.val := congrArg (fun p : Literal (Fin 7) => p.1.val) same
    have label : n.1 = address v l.1 := by unfold address; omega
    have name : n = (address v l.1,l.2) := Prod.ext label (congrArg (fun p : Literal (Fin 7) => p.2) same)
    exact name ▸ hls
  · intro used
    apply List.mem_map.mpr
    refine ⟨(address v l.1,l.2),List.mem_filter.mpr ⟨used,by simp⟩,?_⟩
    exact Prod.ext (address_mod ..) rfl

private theorem inside_distinct {v : Nat} {ls : List (Literal Nat)} (h : (ls.map Prod.fst).Nodup) :
    ((inside v ls).map Prod.fst).Nodup := by
  rw [inside,List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  apply (h.filter _).imp_of_mem
  intro l m hl hm ne same
  have left := beq_iff_eq.mp (List.mem_filter.mp hl).2
  have right := beq_iff_eq.mp (List.mem_filter.mp hm).2
  have modEq : l.1 % 7 = m.1 % 7 := congrArg Fin.val same
  exact ne (by omega)

theorem autarkic_block {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) {ls : List (Literal Nat)}
    (ok : Autarkic (attach f) ls) : Autarkic template (inside v ls) := by
  intro r hr used
  obtain ⟨l,hl,hit⟩ := used
  obtain ⟨m,hm,me⟩ := List.mem_map.mp hit
  have inBlock : r.relabel (address v) ∈ block v := List.mem_map_of_mem hr
  have marker : (address v l.1,l.2) ∈ r.relabel (address v) := List.mem_map_of_mem hl
  have name : address v l.1 ∈ ls.map Prod.fst := List.mem_map.mpr
    ⟨(address v m.1,m.2),inside_mem.mp hm,congrArg (address v) me⟩
  obtain ⟨k,hk,selected⟩ := ok _ (attached_block hv inBlock) ⟨_,marker,name⟩
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hk
  exact ⟨n,hn,inside_mem.mpr selected⟩

theorem packing_stops {f : CNF Nat} (shape : DistinctThree f) :
    GuardSupport.Packing.choose (prepare (attach f)).1 = none := by
  cases found : GuardSupport.Packing.choose (prepare (attach f)).1 with
  | none => rfl
  | some ps =>
    have ok := GuardSupport.Packing.choose_valid found
    have bound := GuardSupport.Packing.choose_length_le_two found
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ ok.nonempty
    have marked : p.2.1 ∈ (attach f).vars := by
      obtain ⟨old,lit⟩ := ok.inFormula p hp
      rcases List.mem_append.mp old with guard | raw
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp guard
        have name := alternative_name.mp (eq.symm ▸ lit)
        exact name.symm ▸ CNF.mem_distinctVars.mp hx
      · exact CNF.mem_vars.mpr ⟨p.1,raw,p.2.2,lit⟩
    obtain ⟨v,hv,i,same⟩ := vars_address marked
    let ls := ps.map Prod.snd
    have contains : (i,p.2.2) ∈ inside v ls := inside_mem.mpr (by
      rw [← same]
      exact List.mem_map_of_mem hp)
    have nonempty : inside v ls ≠ [] := by intro h; simp [h] at contains
    have cap : (inside v ls).length ≤ 2 := by
      simpa [inside,ls] using (List.length_filter_le (fun l : Literal Nat => l.1 / 7 == v) ls).trans
        (show ls.length ≤ 2 by simpa [ls] using bound)
    exact (small_autarky_impossible nonempty cap (inside_distinct (small_batch_distinct_names (attach_distinct shape) ok bound))
      (autarkic_block hv (small_batch_autarkic (attach_distinct shape) ok bound))).elim

end CanonicalResidual.ContextualBinaryPivot.Padding

#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.small_picks_are_guards
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.packing_stops
