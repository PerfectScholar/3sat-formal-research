import ResidualBinaryTorsoArticulationNative

/-! Replace every decided private region at one boundary by its unary
projection, retaining unresolved regions. -/
namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)

abbrev Entry := Names × Bool × Bool
abbrev Certified := Query × List Entry

def pack (s : Names) (p : Profile) : Option Entry :=
  match p with
  | (some a,some b) => some (s,a,b)
  | _ => none

def selected (q : Query) : List Entry :=
  (regions q).filterMap fun s => pack s (localProfile (localRows q.1 s,q.2))

def removed (ps : List Entry) : Names := (ps.map Prod.fst).flatten

def admitsValue (p : Entry) (b : Bool) : Bool := if b then p.2.2 else p.2.1

def boundaryRows (root : Nat) (zero one : Bool) : CNF Nat :=
  if zero then (if one then [] else [[(root,false)]])
  else if one then [[(root,true)]] else [[]]

def replace (p : Certified) : CNF Nat :=
  boundaryRows p.1.2 (p.2.all (·.2.1)) (p.2.all (·.2.2)) ++ outsideRows p.1.1 (removed p.2)

def contract (q : Query) : CNF Nat := replace (q,selected q)

def ValidEntries (q : Query) (ps : List Entry) : Prop :=
  ∀ p ∈ ps, p.1 ∈ regions q ∧ ∀ b, admitsValue p b = true ↔ admits (localRows q.1 p.1,q.2) b

theorem selected_valid (q : Query) : ValidEntries q (selected q) := by
  intro e he
  obtain ⟨s,hs,hit⟩ := List.mem_filterMap.mp he
  cases h : localProfile (localRows q.1 s,q.2) with
  | mk lo hi =>
    cases lo with
    | none => simp [pack,h] at hit
    | some a =>
      cases hi with
      | none => simp [pack,h] at hit
      | some c =>
        have eq : (s,a,c) = e := by simpa [pack,h] using hit
        subst e
        refine ⟨hs,fun b => ?_⟩
        cases b
        · exact localProfile_exact (q := (localRows q.1 s,q.2)) (b := false)
            (by rw [h]; rfl)
        · exact localProfile_exact (q := (localRows q.1 s,q.2)) (b := true)
            (by rw [h]; rfl)

theorem boundaryRows_exact (root : Nat) (zero one : Bool) (a : Nat → Bool) :
    (boundaryRows root zero one).eval a = (if a root then one else zero) := by
  cases zero <;> cases one <;> cases val : a root <;>
    simp [boundaryRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,val]

private theorem boundaryAll_exact (q : Query) (ps : List Entry) (a : Nat → Bool) :
    (boundaryRows q.2 (ps.all (·.2.1)) (ps.all (·.2.2))).eval a = true ↔
      ∀ p ∈ ps, admitsValue p (a q.2) = true := by
  rw [boundaryRows_exact]
  cases h : a q.2 <;> simp [admitsValue,List.all_eq_true]

private theorem frame_agree {q : Query} {ps : List Entry} {a b : Nat → Bool}
    (agree : ∀ v ∉ removed ps,b v = a v) :
    (outsideRows q.1 (removed ps)).eval b = (outsideRows q.1 (removed ps)).eval a := by
  apply CNF.eval_congr
  intro v used
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp used
  exact agree _ ((mem_outside.mp hr).2 (v,s) hs)

theorem replace_exact {q : Query} {ps : List Entry} (ok : ValidEntries q ps) (a : Nat → Bool) :
    (replace (q,ps)).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ removed ps,b v = a v) ∧ q.1.eval b = true := by
  classical
  let located (v : Nat) := ∃ s ∈ ps.map Prod.fst,v ∈ s
  have located_iff (v : Nat) : located v ↔ v ∈ removed ps := List.mem_flatten.symm
  have rootOutside : q.2 ∉ removed ps := by
    intro near
    obtain ⟨s,hs,hit⟩ := (located_iff q.2).mpr near
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact region_excludes (ok p hp).1 hit
  rw [replace,CNF.eval_append,Bool.and_eq_true,boundaryAll_exact]
  constructor
  · rintro ⟨permits,kept⟩
    have someModel (s : Names) (hs : s ∈ ps.map Prod.fst) :
        admits (localRows q.1 s,q.2) (a q.2) := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      exact ((ok p hp).2 _).mp (permits p hp)
    let localModel (s : Names) (hs : s ∈ ps.map Prod.fst) := (someModel s hs).choose
    let stitched (v : Nat) : Bool :=
      if h : located v then localModel h.choose h.choose_spec.1 v else a v
    have off (v : Nat) (hv : v ∉ removed ps) : stitched v = a v :=
      dite_eq_right (fun h => hv ((located_iff v).mp h))
    have regionUsed (s : Names) (hs : s ∈ ps.map Prod.fst) : s ∈ regions q := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      exact (ok p hp).1
    have agree (s : Names) (hs : s ∈ ps.map Prod.fst) {v : Nat} (hv : v ∈ s) :
        stitched v = localModel s hs v := by
      have found : located v := ⟨s,hs,hv⟩
      have eq : found.choose = s :=
        regions_agree (regionUsed _ found.choose_spec.1) (regionUsed s hs) found.choose_spec.2 hv
      change (if h : located v then localModel h.choose h.choose_spec.1 v else a v) = _
      rw [dite_eq_left found]
      simp only [eq]
    refine ⟨stitched,off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases hit : ∃ l ∈ r,l.1 ∈ removed ps
    · obtain ⟨l,hl,live⟩ := hit
      obtain ⟨s,hs,used⟩ := (located_iff l.1).mpr live
      have here := mem_local.mpr ⟨hr,l,hl,used⟩
      have sat := (someModel s hs).choose_spec.1
      have model := (CNF.eval_eq_true_iff ..).mp sat r here
      obtain ⟨l',hl',yes⟩ := (Clause.eval_eq_true_iff ..).mp model
      have same : stitched l'.1 = localModel s hs l'.1 := by
        by_cases eq : l'.1 = q.2
        · have rootPin : localModel s hs q.2 = a q.2 := (someModel s hs).choose_spec.2
          simpa only [eq,off q.2 rootOutside] using rootPin.symm
        · exact agree s hs (region_closed (regionUsed s hs) here hl' eq)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l',hl',same.trans yes⟩
    · have here : r ∈ outsideRows q.1 (removed ps) := mem_outside.mpr
        ⟨hr,fun l hl near => hit ⟨l,hl,near⟩⟩
      exact (CNF.eval_eq_true_iff ..).mp ((frame_agree off).trans kept) r here
  · rintro ⟨b,agree,model⟩
    refine ⟨?_,(frame_agree agree).symm.trans ((CNF.eval_eq_true_iff ..).mpr ?_)⟩
    · intro p used
      apply ((ok p used).2 _).mpr
      exact ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1),agree q.2 rootOutside⟩
    · intro r hr
      exact (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1

theorem contract_exact (q : Query) (a : Nat → Bool) :
    (contract q).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ removed (selected q),b v = a v) ∧ q.1.eval b = true :=
  replace_exact (selected_valid q) a

theorem contract_sat (q : Query) : (contract q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (contract_exact q a).mp h
    exact ⟨b,yes⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(contract_exact q a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

theorem boundaryRows_width {root : Nat} {x y : Bool} {r : Clause Nat}
    (used : r ∈ boundaryRows root x y) : r.length ≤ 1 := by
  cases x <;> cases y <;> simp [boundaryRows] at used <;> subst r <;> simp

theorem contract_width {q : Query} (width : ∀ r ∈ q.1,r.length ≤ 3) :
    ∀ r ∈ contract q,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with guard | hr
  · exact (boundaryRows_width guard).trans (by decide)
  · exact width r (mem_outside.mp hr).1

private theorem boundaryRows_name {root : Nat} {x y : Bool} {r : Clause Nat} {v : Nat} {b : Bool}
    (h : r ∈ boundaryRows root x y) (used : (v,b) ∈ r) : v = root := by
  cases x <;> cases y <;> simp [boundaryRows] at h <;> subst r <;> simp_all

theorem contract_absent {q : Query} {v : Nat} (gone : v ∈ removed (selected q)) :
    v ∉ (contract q).vars := by
  obtain ⟨s,hs,inside⟩ := List.mem_flatten.mp gone
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have off : v ≠ q.2 := fun e => region_excludes ((selected_valid q) p hp).1 (e ▸ inside)
  intro active
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp active
  rcases List.mem_append.mp hr with head | frame
  · exact off (boundaryRows_name head hb)
  · exact (mem_outside.mp frame).2 (v,b) hb gone

theorem contract_vars {q : Query} (root : q.2 ∈ q.1.vars) : (contract q).vars ⊆ q.1.vars := by
  intro v used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with head | frame
  · exact (boundaryRows_name head hb).symm ▸ root
  · exact CNF.mem_vars.mpr ⟨r,(mem_outside.mp frame).1,b,hb⟩

private theorem removed_live (q : Query) (work : selected q ≠ []) :
    ∃ v ∈ q.1.vars,v ∈ removed (selected q) := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ work
  have h := discover_mem.mp ((selected_valid q) p hp).1
  obtain ⟨v,active,eq⟩ := Blocks.block_cases h
  have inRegion : v ∈ p.1 := eq ▸ seed_hit active
  have gone : v ∈ removed (selected q) := List.mem_flatten.mpr
    ⟨p.1,List.mem_map_of_mem hp,inRegion⟩
  have live : v ∈ q.1.vars := CNF.mem_distinctVars.mp ((active_iff q v).mp active).1
  exact ⟨v,live,gone⟩

theorem contract_unchanged {q : Query} (no : selected q = []) : contract q = q.1 := by
  simp [contract,replace,no,boundaryRows,removed,outsideRows,TwoTerminal.touches]

theorem contract_rows (q : Query) : (contract q).length ≤ q.1.length := by
  by_cases empty : selected q = []
  · exact (congrArg List.length (contract_unchanged empty)).le
  · obtain ⟨v,live,gone⟩ := removed_live q empty
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
    have touch := (TwoTerminal.touches_iff ..).mpr ⟨(v,b),hb,gone⟩
    have short : (outsideRows q.1 (removed (selected q))).length < q.1.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨r,hr,by simp [touch]⟩
    have tiny (x y : Bool) : (boundaryRows q.2 x y).length ≤ 1 := by
      cases x <;> cases y <;> simp [boundaryRows]
    simp only [contract,replace,List.length_append]
    have h := tiny ((selected q).all (·.2.1)) ((selected q).all (·.2.2))
    omega

theorem contract_decreases {q : Query} (root : q.2 ∈ q.1.vars) (work : selected q ≠ []) :
    (contract q).numVars < q.1.numVars := by
  obtain ⟨v,live,gone⟩ := removed_live q work
  have subset : (contract q).vars.toFinset ⊆ q.1.vars.toFinset :=
    fun _ hit => List.mem_toFinset.mpr (contract_vars root (List.mem_toFinset.mp hit))
  have strict : (contract q).vars.toFinset ⊂ q.1.vars.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun eq => ?_⟩
    have before : v ∈ q.1.vars.toFinset := List.mem_toFinset.mpr live
    exact contract_absent gone (List.mem_toFinset.mp (eq.symm ▸ before))
  exact Finset.card_lt_card strict

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction
