import ResidualThreePortEdges

namespace CanonicalResidual.ThreePortEdges

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open GuardedCoreProjection (Projects)

def boundary (g : CNF Nat) (inside : Names) : Names := g.distinctVars.filter fun v => !inside.contains v

def asPorts (ns : Names) : Option Ports :=
  if ns.length == 3 then some (ns.getD 0 0,ns.getD 1 0,ns.getD 2 0) else none

def rejected (g : CNF Nat) (e : Ports) : Table :=
  phases.filter fun p => Probe.scan 3 (g.restrictList (pins e p))

def check (g : CNF Nat) (e : Ports) : Option (CNF Nat) :=
  let bad := rejected g e
  if covers bad then some (summary e bad) else none

def rowInside (f : CNF Nat) (r : Clause Nat) : Names :=
  let support := r.map Prod.fst
  f.distinctVars.filter support.contains

def candidates (f : CNF Nat) : List Names :=
  ((f.map (rowInside f)).filter fun ns => ns.length == 3).dedup

abbrev Offer := Names × CNF Nat

def offer (f : CNF Nat) (inside : Names) : Option Offer :=
  let g := localRows f inside
  (asPorts (boundary g inside)).bind fun e => (check g e).map fun s => (inside,s)

def proposals (f : CNF Nat) : List Offer := (candidates f).flatMap fun i => (offer f i).toList

def first (f : CNF Nat) : Option Offer := (proposals f).head?

theorem candidate_count (f : CNF Nat) : (candidates f).length ≤ f.length := by
  exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans_eq (List.length_map _))

theorem candidate_spec {f : CNF Nat} {inside : Names} (h : inside ∈ candidates f) :
    inside.length = 3 ∧ inside ⊆ f.distinctVars := by
  obtain ⟨inMap,fit⟩ := List.mem_filter.mp (List.mem_dedup.mp h)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inMap
  exact ⟨beq_iff_eq.mp fit,fun _ hv => (List.mem_filter.mp hv).1⟩

theorem rowInside_complete {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {v : Nat} :
    v ∈ rowInside f r ↔ v ∈ r.map Prod.fst := by
  refine ⟨fun live => List.contains_iff_mem.mp (List.mem_filter.mp live).2,?_⟩
  intro seen
  obtain ⟨⟨w,b⟩,hl,eq⟩ := List.mem_map.mp seen
  change w = v at eq
  subst w
  exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩),List.contains_iff_mem.mpr seen⟩

theorem mem_boundary {g : CNF Nat} {inside : Names} {v : Nat} :
    v ∈ boundary g inside ↔ v ∈ g.vars ∧ v ∉ inside := by
  simp [boundary,CNF.mem_distinctVars]

theorem asPorts_spec {ns : Names} {e : Ports} (h : asPorts ns = some e) : names e = ns := by
  have size : ns.length = 3 := by
    by_contra no
    simp [asPorts,no] at h
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩ <;> simp at size
  subst tail
  simp [asPorts,List.getD] at h
  rw [← h]
  rfl

private theorem agrees_view {e : Ports} {a b : Nat → Bool} :
    view e a = view e b ↔ ∀ v ∈ names e, a v = b v := by
  simp [view,names,Prod.mk.injEq]

theorem rejected_exact {g : CNF Nat} {inside : Names} {e : Ports}
    (ports : names e = boundary g inside) (small : inside.length ≤ 3) (a : Nat → Bool) :
    view e a ∉ rejected g e ↔ Projects g (names e) a := by
  have unique : (names e).Nodup := ports ▸ (CNF.nodup_distinctVars g).filter _
  let p := view e a
  let bound := pins e p
  have pinNames : bound.map Prod.fst = names e := rfl
  have cap : (g.restrictList bound).numVars ≤ 3 := by
    have sub : (g.restrictList bound).vars.toFinset ⊆ inside.toFinset := by
      intro v hv
      obtain ⟨live,notPin⟩ := Finset.mem_sdiff.mp (CNF.vars_restrictList_subset g bound hv)
      apply List.mem_toFinset.mpr
      by_contra off
      apply notPin
      rw [pinNames,ports]
      exact List.mem_toFinset.mpr (mem_boundary.mpr ⟨List.mem_toFinset.mp live,off⟩)
    change (g.restrictList bound).vars.toFinset.card ≤ 3
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le inside).trans small)
  have tests : p ∈ rejected g e ↔ Probe.scan 3 (g.restrictList bound) = true := by
    simp [rejected,p,bound,phases_complete]
  change (p ∉ rejected g e) ↔ _
  have no : (¬ Probe.scan 3 (g.restrictList bound) = true) ↔ Probe.scan 3 (g.restrictList bound) = false := by
    cases Probe.scan 3 (g.restrictList bound) <;> simp
  rw [tests,no,TwoTerminal.scan_false_iff_sat cap]
  constructor
  · rintro ⟨w,hw⟩
    rw [CNF.eval_restrictList] at hw
    exact ⟨_,hw,agrees_view.mp (view_applyPins unique p w)⟩
  · rintro ⟨w,hw,agrees⟩
    have same : CNF.applyAssignList bound w = w := by
      funext v
      by_cases included : v ∈ names e
      · have viewEq := (view_applyPins unique p w).trans (agrees_view.mpr agrees).symm
        exact agrees_view.mp viewEq v included
      · exact applyPins_away e p w included
    exact ⟨w,by rw [CNF.eval_restrictList,same]; exact hw⟩

theorem check_exact {g : CNF Nat} {inside : Names} {e : Ports} {s : CNF Nat}
    (ports : names e = boundary g inside) (small : inside.length ≤ 3)
    (hit : check g e = some s) (a : Nat → Bool) :
    s.eval a = true ↔ Projects g (names e) a := by
  by_cases passed : covers (rejected g e) = true
  · simp [check,passed] at hit
    rw [← hit,summary_exact passed,rejected_exact ports small]
  · simp [check,passed] at hit

theorem check_declines_no_binary {g : CNF Nat} {inside : Names} {e : Ports}
    (ports : names e = boundary g inside) (small : inside.length ≤ 3) (fails : check g e = none)
    (binary : CNF Nat) (width : ∀ r ∈ binary, r.length ≤ 2) :
    ¬ ∀ a, Projects binary (names e) a ↔ Projects g (names e) a := by
  have failed : covers (rejected g e) = false := by
    cases h : covers (rejected g e) <;> simp_all [check]
  have unique : (names e).Nodup := ports ▸ (CNF.nodup_distinctVars g).filter _
  exact fun equiv => failure_no_binary unique failed binary width (fun a => (equiv a).trans (rejected_exact ports small a).symm)

theorem project_full_outside {g : CNF Nat} {inside : Names} {e : Ports}
    (ports : names e = boundary g inside) (a : Nat → Bool) :
    Projects g (names e) a ↔ ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ g.eval b = true := by
  constructor
  · rintro ⟨w,hw,agree⟩
    let b (v : Nat) := if v ∈ inside then w v else a v
    refine ⟨b,fun _ hv => ite_eq_right hv,?_⟩
    have same : g.eval b = g.eval w := by
      apply CNF.eval_congr
      intro v hv
      by_cases used : v ∈ inside
      · exact ite_eq_left used
      · exact (ite_eq_right used).trans (agree v (ports.symm ▸ mem_boundary.mpr ⟨hv,used⟩)).symm
    exact same.trans hw
  · rintro ⟨b,agree,hb⟩
    exact ⟨b,hb,fun v hv => agree v (mem_boundary.mp (ports ▸ hv)).2⟩

private theorem check_shape {g : CNF Nat} {e : Ports} {s : CNF Nat} (hit : check g e = some s) :
    s.length ≤ 12 ∧ ∀ r ∈ s, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ names e := by
  by_cases passed : covers (rejected g e) = true
  · simp [check,passed] at hit
    rw [← hit]
    exact ⟨summary_count ..,fun _ h => summary_shape h⟩
  · simp [check,passed] at hit

theorem first_spec {f : CNF Nat} {o : Offer} (hit : first f = some o) :
    o.1.length = 3 ∧ o.1 ⊆ f.distinctVars ∧ o.2.length ≤ 12 ∧
    (∀ r ∈ o.2, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ f.distinctVars ∧ l.1 ∉ o.1) ∧
    ∀ a, o.2.eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ o.1, b v = a v) ∧ (localRows f o.1).eval b = true := by
  have listed : o ∈ proposals f := by
    cases h : proposals f with
    | nil => simp [first,h] at hit
    | cons x xs =>
      have same : x = o := by simpa [first,h] using hit
      simp [← same]
  obtain ⟨i,hi,filled⟩ := List.mem_flatMap.mp listed
  have got : offer f i = some o := Option.mem_toList.mp filled
  obtain ⟨size,active⟩ := candidate_spec hi
  let g := localRows f i
  cases h : asPorts (boundary g i) with
  | none => simp [offer,g,h] at got
  | some e =>
    have ports := asPorts_spec h
    cases checked : check g e with
    | none => simp [offer,g,h,checked] at got
    | some s =>
      have heq : (i,s) = o := by simpa [offer,g,h,checked] using got
      subst o
      obtain ⟨count,shape⟩ := check_shape checked
      refine ⟨size,active,count,?_,fun a => (check_exact ports (le_of_eq size) checked a).trans (project_full_outside ports a)⟩
      intro r hr
      obtain ⟨short,scope⟩ := shape r hr
      refine ⟨short,fun l hl => ?_⟩
      have border := mem_boundary.mp (ports ▸ scope l hl)
      obtain ⟨q,hq,b,hL⟩ := CNF.mem_vars.mp border.1
      exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,(mem_local.mp hq).1,b,hL⟩),border.2⟩

def replace (f : CNF Nat) (o : Offer) : CNF Nat := outsideRows f o.1 ++ o.2

theorem replace_exact {f : CNF Nat} {o : Offer} (hit : first f = some o) (a : Nat → Bool) :
    (replace f o).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ o.1, b v = a v) ∧ f.eval b = true :=
  TwoTerminal.combine_exact a ((first_spec hit).2.2.2.2 a)

theorem replace_vars {f : CNF Nat} {o : Offer} (hit : first f = some o) {v : Nat}
    (hv : v ∈ (replace f o).distinctVars) : v ∈ f.distinctVars ∧ v ∉ o.1 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with old | new
  · exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,b,hl⟩),
      (mem_outside.mp old).2 _ hl⟩
  · exact ((first_spec hit).2.2.2.1 r new).2 _ hl

end CanonicalResidual.ThreePortEdges
