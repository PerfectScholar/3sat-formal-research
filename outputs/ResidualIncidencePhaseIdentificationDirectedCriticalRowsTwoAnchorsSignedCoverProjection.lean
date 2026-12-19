import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCover

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000

def slots (chosen : List Selection) (v : Nat) : Option Selection :=
  chosen.find? fun s => s.1 == v

def leader (chosen : List Selection) (key : Word) : Option Selection :=
  chosen.find? fun s => s.2.1 == key

def address (chosen : List Selection) (s : Selection) : Literal Nat :=
  ((leader chosen s.2.1).map fun r => (r.1,r.2.2 ^^ s.2.2)).getD (s.1,false)

def table (chosen : List Selection) : List Directed.Rule :=
  chosen.map fun s => (s.1,address chosen s)

def rewrite (f : Rows) (chosen : List Selection) : Rows :=
  SignedPropagationSubstitution.rewrite (Directed.lookup (table chosen)) f

def normalize (pair : Anchors) (chosen : List Selection) (a : Nat → Bool) (v : Nat) : Bool :=
  match slots chosen v with
  | some s => signedValue (readBit s.2.1 (a pair.1) (a pair.2)) s.2.2
  | none => a v

private theorem find_key {α : Type} {ss : List α} {s : α} {key : α → Nat}
    (nd : (ss.map key).Nodup) (used : s ∈ ss) :
    ss.find? (fun r => key r == key s) = some s := by
  cases h : ss.find? (fun r => key r == key s) with
  | none =>
    have impossible := List.find?_eq_none.mp h s used
    simp at impossible
  | some r =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun r : α => key r == key s) h)
    rw [List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some h) used same]

theorem slots_at {chosen : List Selection} {s : Selection} (nd : (chosen.map Prod.fst).Nodup)
    (used : s ∈ chosen) : slots chosen s.1 = some s := find_key nd used

theorem slots_off {chosen : List Selection} {v : Nat} (out : v ∉ chosen.map Prod.fst) :
    slots chosen v = none := by
  apply List.find?_eq_none.mpr
  intro s used yes
  exact out (List.mem_map.mpr ⟨s,used,beq_iff_eq.mp yes⟩)

theorem leader_at {chosen : List Selection} {s : Selection} (used : s ∈ chosen) :
    ∃ r ∈ chosen,leader chosen s.2.1 = some r ∧ r.2.1 = s.2.1 := by
  unfold leader
  cases hit : chosen.find? (fun r => r.2.1 == s.2.1) with
  | none =>
    have impossible := List.find?_eq_none.mp hit s used
    simp at impossible
  | some r =>
    exact ⟨r,List.mem_of_find?_eq_some hit,rfl,beq_iff_eq.mp
      (List.find?_some (p := fun t : Selection => t.2.1 == s.2.1) hit)⟩

theorem lookup_slot (chosen : List Selection) (v : Nat) :
    Directed.lookup (table chosen) v = ((slots chosen v).map (address chosen)).getD (v,false) := by
  unfold Directed.lookup table slots
  rw [List.find?_map]
  change (((chosen.find? (fun r => r.1 == v)).map (fun s => (s.1,address chosen s))).map Prod.snd).getD
    (v,false) = ((chosen.find? (fun r => r.1 == v)).map (address chosen)).getD (v,false)
  cases chosen.find? (fun r => r.1 == v) <;> rfl

theorem normal_off {a : Nat → Bool} {pair : Anchors} {chosen : List Selection} {v : Nat}
    (away : v ∉ chosen.map Prod.fst) : normalize pair chosen a v = a v := by
  simp only [normalize,slots_off away]

def Valid (f : Rows) (pair : Anchors) (chosen : List Selection) : Prop :=
  ∀ s ∈ chosen,s.1 ∈ f.vars ∧ (pair.1 ≠ s.1 ∧ pair.2 ≠ s.1) ∧ Safe f ((s.1,pair),orient s.2.1 s.2.2)

theorem normalize_safe {f : Rows} {pair : Anchors} {chosen : List Selection}
    (legal : Valid f pair chosen) {a : Nat → Bool} (yes : f.eval a = true) :
    f.eval (normalize pair chosen a) = true := by
  induction chosen with
  | nil => exact yes
  | cons s ss ih =>
    have tail : Valid f pair ss := fun r hr => legal r (List.mem_cons_of_mem _ hr)
    have keep (v : Nat) (hv : v = pair.1 ∨ v = pair.2) : v ∉ ss.map Prod.fst := by
      intro used
      obtain ⟨r,hr,e⟩ := List.mem_map.mp used
      have apart := (tail r hr).2.1
      exact hv.elim (fun h => apart.1 (h.symm.trans e.symm)) (fun h => apart.2 (h.symm.trans e.symm))
    have freshLeft := normal_off (a := a) (pair := pair) (keep pair.1 (.inl rfl))
    have freshRight := normal_off (a := a) (pair := pair) (keep pair.2 (.inr rfl))
    have step := (legal s (by simp)).2.2 (normalize pair ss a) (ih tail)
    have same : restore ((s.1,pair),orient s.2.1 s.2.2) (normalize pair ss a) =
        normalize pair (s::ss) a := by
      funext v
      have val : chooseValue ((s.1,pair),orient s.2.1 s.2.2) (normalize pair ss a) =
          signedValue (readBit s.2.1 (a pair.1) (a pair.2)) s.2.2 := by
        simp only [chooseValue,freshLeft,freshRight,read_orient]
      rw [restore,val]
      by_cases hv : v = s.1
      · subst v
        simp [normalize,slots]
      · have flip : s.1 ≠ v := Ne.symm hv
        have atTail : slots (s::ss) v = slots ss v := by simp [slots,flip]
        rw [Function.update_of_ne hv]
        simp only [normalize,atTail]
    exact same ▸ step

private theorem signed_pos (b : Bool) : signedValue b false = b := rfl

private theorem sign_composition (b s r : Bool) :
    signedValue (signedValue b r) (r ^^ s) = signedValue b s := by
  cases b <;> cases s <;> cases r <;> rfl

theorem lift_normalize {pair : Anchors} {chosen : List Selection}
    (nd : (chosen.map Prod.fst).Nodup) (a : Nat → Bool) :
    SignedPropagationSubstitution.restore (Directed.lookup (table chosen)) (normalize pair chosen a) =
      normalize pair chosen a := by
  funext v
  by_cases out : v ∈ chosen.map Prod.fst
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp out
    obtain ⟨r,hr,found,key⟩ := leader_at hs
    have rs := slots_at nd hr
    have ss := slots_at nd hs
    simp only [SignedPropagationSubstitution.restore,lookup_slot,ss,Option.map_some,Option.getD_some,
      address,found,normalize,rs,key,sign_composition]
  · simp only [SignedPropagationSubstitution.restore,lookup_slot,slots_off out,
      Option.map_none,Option.getD_none,signed_pos]

theorem rewrite_projects {f : Rows} {pair : Anchors} {chosen : List Selection}
    (nd : (chosen.map Prod.fst).Nodup) (valid : Valid f pair chosen) (a : Nat → Bool) :
    (∃ b,(rewrite f chosen).eval b = true ∧ ∀ v, v ∉ chosen.map Prod.fst → b v = a v) ↔
      ∃ b,f.eval b = true ∧ ∀ v, v ∉ chosen.map Prod.fst → b v = a v := by
  constructor
  · rintro ⟨b,h,agree⟩
    rw [rewrite,SignedPropagationSubstitution.rewrite_eval] at h
    refine ⟨_,h,?_⟩
    intro v out
    simpa only [SignedPropagationSubstitution.restore,lookup_slot,slots_off out,Option.map_none,
      Option.getD_none,signed_pos] using agree v out
  · rintro ⟨b,h,agree⟩
    refine ⟨normalize pair chosen b,?_,?_⟩
    · rw [rewrite,SignedPropagationSubstitution.rewrite_eval,lift_normalize nd]
      exact normalize_safe valid h
    · intro v out
      rw [normal_off out,agree v out]

theorem rewrite_width {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (chosen : List Selection) :
    ∀ r ∈ rewrite f chosen,r.length ≤ 3 :=
  SignedPropagationSubstitution.rewrite_width _ _ _ width

def representatives (chosen : List Selection) (palette : List Word) : List Nat :=
  palette.filterMap fun key => (leader chosen key).map Prod.fst

theorem representatives_bound (chosen : List Selection) (palette : List Word) :
    (representatives chosen palette).length ≤ palette.length := List.length_filterMap_le ..

private theorem representative_count (chosen : List Selection) (palette : List Word) :
    (representatives chosen palette).length =
      (palette.filter (fun k => (leader chosen k).isSome)).length := by
  induction palette with
  | nil => rfl
  | cons k rest ih =>
    unfold representatives at ih
    cases h : leader chosen k <;> simp [representatives,h,ih]

theorem minimum_representatives_exact {board : List Card} (ready : covers board keys = true) :
    let palette := minimum board
    (representatives (assign board palette) palette).length = palette.length := by
  dsimp only
  let palette := minimum board
  let chosen := assign board palette
  let used := palette.filter (fun k => (leader chosen k).isSome)
  have cover := (minimum_sound ready).2
  have every : covers board used = true := by
    apply covers_exact.mpr
    intro r hr
    obtain ⟨s,inside,yes⟩ := covers_exact.mp cover r hr
    cases hit : r.2.find? (fun t => palette.contains t.1) with
    | none =>
      exact False.elim ((List.find?_eq_none.mp hit s inside) (List.contains_iff_mem.mpr yes))
    | some t =>
      have chosenAt : (r.1,t) ∈ chosen := List.mem_filterMap.mpr ⟨r,hr,by
        simp only [select,hit,Option.map_some]⟩
      obtain ⟨q,_,root,_⟩ := leader_at chosenAt
      exact ⟨t,List.mem_of_find?_eq_some hit,List.mem_filter.mpr
        ⟨List.contains_iff_mem.mp (List.find?_some (p := fun t : Slot => palette.contains t.1) hit),
         by simp only [root,Option.isSome_some]⟩⟩
  have subset : used ⊆ keys := fun _ hv =>
    (minimum_sound ready).1.subset (List.mem_filter.mp hv).1
  have lower := minimum_optimal ready every subset
  have upper : used.length ≤ palette.length := (List.filter_sublist (l := palette)).length_le
  change (representatives chosen palette).length = palette.length
  exact (representative_count ..).trans (Nat.le_antisymm upper lower)

theorem rewrite_support {f : Rows} {chosen : List Selection} {palette : List Word} {v : Nat}
    (legal : ∀ s ∈ chosen,s.1 ∈ f.vars ∧ s.2.1 ∈ palette)
    (used : v ∈ (rewrite f chosen).vars) :
    v ∈ f.vars ∧ (v ∉ chosen.map Prod.fst ∨ v ∈ representatives chosen palette) := by
  obtain ⟨r,hr,sg,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨old,inside,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  obtain ⟨l,there,eq⟩ := List.mem_map.mp hl
  have key := congrArg Prod.fst eq
  change (Directed.lookup (table chosen) l.1).1 = v at key
  rw [lookup_slot] at key
  cases hit : slots chosen l.1 with
  | none =>
    have out : l.1 ∉ chosen.map Prod.fst := by
      rintro mem
      obtain ⟨s,hs,same⟩ := List.mem_map.mp mem
      exact (List.find?_eq_none.mp hit s hs) (beq_iff_eq.mpr same)
    have same : l.1 = v := by simpa only [hit,Option.map_none,Option.getD_none] using key
    have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨old,inside,l.2,by simpa only [Prod.mk.eta] using there⟩
    exact same ▸ ⟨live,.inl out⟩
  | some s =>
    have hs := List.mem_of_find?_eq_some hit
    obtain ⟨rep,hrep,look,_⟩ := leader_at hs
    have same : rep.1 = v := by
      simpa only [hit,Option.map_some,Option.getD_some,address,look] using key
    have used : rep.1 ∈ representatives chosen palette := List.mem_filterMap.mpr
      ⟨s.2.1,(legal s hs).2,by simp only [look,Option.map_some]⟩
    exact same ▸ ⟨(legal rep hrep).1,.inr used⟩

#print axioms normalize_safe
#print axioms lift_normalize
#print axioms rewrite_projects
#print axioms representatives_bound
#print axioms minimum_representatives_exact
#print axioms rewrite_support

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover
