import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SharedWord

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000

abbrev Scope := (Nat × Nat) × Word
abbrev Plan := Scope × (Nat × List Nat)

def members (known : List Report) (names : List Nat) (q : Scope) : List Nat :=
  names.filter fun v => admissible (v,q.1) && fits (masks known (v,q.1)) q.2

def route (keep : Nat) (moved : List Nat) (v : Nat) : Nat :=
  if moved.contains v then keep else v

def identify (f : Rows) (keep : Nat) (moved : List Nat) : Rows :=
  f.map fun r => r.map fun l => (route keep moved l.1,l.2)

def paint (q : Scope) (names : List Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if names.contains v then readBit q.2 (a q.1.1) (a q.1.2) else a v

theorem member_exact {known : List Report} {names : List Nat} {q : Scope} {v : Nat} :
    v ∈ members known names q ↔ v ∈ names ∧ admissible (v,q.1) = true ∧
      fits (masks known (v,q.1)) q.2 = true := by
  simp [members,List.mem_filter]

theorem members_maximum {known : List Report} {names eligible : List Nat} {q : Scope}
    (distinct : eligible.Nodup)
    (valid : ∀ v ∈ eligible,v ∈ names ∧ admissible (v,q.1) = true ∧ fits (masks known (v,q.1)) q.2 = true) :
    eligible.length ≤ (members known names q).length :=
  distinct.length_le_of_subset (fun _ h => member_exact.mpr (valid _ h))

theorem paint_safe {f : Rows} {q : Scope} {names : List Nat}
    (away : ∀ v ∈ names,q.1.1 ≠ v ∧ q.1.2 ≠ v)
    (checked : ∀ v ∈ names,Safe f ((v,q.1),q.2))
    (a : Nat → Bool) (model : f.eval a = true) : f.eval (paint q names a) = true := by
  induction names with
  | nil => exact model
  | cons v vs ih =>
    have tail := ih (fun x hx => away x (List.mem_cons_of_mem _ hx))
      (fun x hx => checked x (List.mem_cons_of_mem _ hx))
    have fresh (x : Nat) (hx : x = q.1.1 ∨ x = q.1.2) : x ∉ vs := by
      intro used
      have both := away x (List.mem_cons_of_mem _ used)
      exact hx.elim (fun h => both.1 h.symm) (fun h => both.2 h.symm)
    have left := fresh _ (.inl rfl)
    have right := fresh _ (.inr rfl)
    have stable : restore ((v,q.1),q.2) (paint q vs a) = paint q (v::vs) a := by
      funext x
      have val : chooseValue ((v,q.1),q.2) (paint q vs a) = readBit q.2 (a q.1.1) (a q.1.2) := by
        simp [chooseValue,paint,left,right]
      rw [restore,val]
      by_cases h : x = v
      · subst x
        simp [paint]
      · simp [paint,h]
    rw [← stable]
    exact checked v (by simp) _ tail

theorem identify_eval (f : Rows) (keep : Nat) (moved : List Nat) (a : Nat → Bool) :
    (identify f keep moved).eval a = true ↔ f.eval (fun v => a (route keep moved v)) = true := by
  simp only [identify,CNF.eval_eq_true_iff,List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro every r hr
    have good := every _ r hr rfl
    simp only [Clause.eval_eq_true_iff,List.mem_map] at good ⊢
    rcases good with ⟨l,⟨m,used,rfl⟩,bit⟩
    exact ⟨m,used,bit⟩
  · rintro every _ r hr rfl
    simp only [Clause.eval_eq_true_iff,List.mem_map] at *
    rcases every r hr with ⟨l,used,bit⟩
    exact ⟨_,⟨l,used,rfl⟩,bit⟩

theorem identify_projects {f : Rows} {q : Scope} {keep : Nat} {moved : List Nat}
    (away : ∀ v ∈ keep::moved,q.1.1 ≠ v ∧ q.1.2 ≠ v)
    (checked : ∀ v ∈ keep::moved,Safe f ((v,q.1),q.2)) (a : Nat → Bool) :
    (∃ c,(identify f keep moved).eval (Function.update a keep c) = true) ↔
      ∃ b,f.eval b = true ∧ ∀ v, v ∉ keep::moved → b v = a v := by
  constructor
  · rintro ⟨c,yes⟩
    refine ⟨fun v => Function.update a keep c (route keep moved v),(identify_eval ..).mp yes,?_⟩
    intro v off
    have apart : v ≠ keep := fun e => off (by simp [e])
    have skip : v ∉ moved := fun h => off (List.mem_cons_of_mem _ h)
    simp [route,skip,Function.update_of_ne apart]
  · rintro ⟨b,yes,agree⟩
    let c := readBit q.2 (b q.1.1) (b q.1.2)
    refine ⟨c,(identify_eval ..).mpr ?_⟩
    have normalize : (fun v => Function.update a keep c (route keep moved v)) = paint q (keep::moved) b := by
      funext v
      by_cases hm : v ∈ moved
      · simp [route,paint,c,hm]
      · by_cases hk : v = keep
        · subst v
          simp [route,paint,c,hm]
        · have out : v ∉ keep::moved := by simp [hk,hm]
          simp [route,paint,hm,hk,agree v out]
    rw [normalize]
    exact paint_safe away checked b yes

theorem identify_size (f : Rows) (keep : Nat) (moved : List Nat) :
    (identify f keep moved).length = f.length ∧
      ((identify f keep moved).map List.length) = f.map List.length := by
  simp [identify,List.map_map,Function.comp_def]

theorem identify_width {f : Rows} {keep : Nat} {moved : List Nat}
    (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ identify f keep moved,r.length ≤ 3 := by
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  simpa only [List.length_map] using width c hc

theorem identify_support {f : Rows} {keep : Nat} {moved : List Nat}
    (live : keep ∈ f.vars) (fresh : keep ∉ moved)
    {v : Nat} (used : v ∈ (identify f keep moved).vars) : v ∈ f.vars ∧ v ∉ moved := by
  obtain ⟨r,hr,sg,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨old,inside,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,there,eq⟩ := List.mem_map.mp hl
  have key := congrArg Prod.fst eq
  change route keep moved l.1 = v at key
  by_cases reloc : l.1 ∈ moved
  · have same : keep = v := by simpa [route,reloc] using key
    exact same ▸ ⟨live,fresh⟩
  · have same : l.1 = v := by simpa [route,reloc] using key
    exact same ▸ ⟨CNF.mem_vars.mpr ⟨old,inside,l.2,by simpa only [Prod.mk.eta] using there⟩,reloc⟩

def trials (names : List Nat) : List Scope :=
  names.flatMap fun x => names.flatMap fun z => words.map fun word => ((x,z),word)

def trial (known : List Report) (names : List Nat) (q : Scope) : Option Plan :=
  match members known names q with
  | keep::v::rest => some (q,keep,v::rest)
  | _ => none

def discover (f : Rows) : Option Plan :=
  let names := pivots f
  (trials names).findSome? (trial (reports f) names)

def solve (f : Rows) : Option Bool :=
  (TwoAnchors.solve f).orElse fun _ =>
    if narrow f then
      (discover f).bind fun p => TwoAnchors.solve (identify f p.2.1 p.2.2)
    else none

theorem trial_spec {known : List Report} {names : List Nat} {q : Scope} {p : Plan}
    (hit : trial known names q = some p) :
    q = p.1 ∧ members known names q = p.2.1 :: p.2.2 ∧ p.2.2 ≠ [] := by
  cases h : members known names q with
  | nil => simp [trial,h] at hit
  | cons keep tail =>
    cases tail with
    | nil => simp [trial,h] at hit
    | cons v rest =>
      simp only [trial,h,Option.some.injEq] at hit
      subst p
      exact ⟨rfl,rfl,by simp⟩

theorem trial_complete {known : List Report} {names : List Nat} {q : Scope}
    (enough : 2 ≤ (members known names q).length) : (trial known names q).isSome = true := by
  cases h : members known names q with
  | nil => simp [h] at enough
  | cons k rest =>
    cases rest with
    | nil => simp [h] at enough
    | cons r rest => simp [trial,h]

theorem discover_complete {f : Rows} {q : Scope} (x : q.1.1 ∈ f.vars) (z : q.1.2 ∈ f.vars)
    (enough : 2 ≤ (members (reports f) (pivots f) q).length) : (discover f).isSome = true := by
  cases h : discover f with
  | some _ => rfl
  | none =>
    have used : q ∈ trials (pivots f) :=
      List.mem_flatMap.mpr ⟨q.1.1,List.mem_dedup.mpr x,List.mem_flatMap.mpr
        ⟨q.1.2,List.mem_dedup.mpr z,List.mem_map.mpr ⟨q.2,all_words _,rfl⟩⟩⟩
    have missed := List.findSome?_eq_none_iff.mp h q used
    have yes := trial_complete enough
    rw [missed] at yes
    contradiction

theorem discover_spec {f : Rows} {p : Plan} (hit : discover f = some p) :
    0 < p.2.2.length ∧ (p.2.1::p.2.2).Nodup ∧
      ∀ v ∈ p.2.1::p.2.2,v ∈ f.vars ∧ (p.1.1.1 ≠ v ∧ p.1.1.2 ≠ v) ∧ Safe f ((v,p.1.1),p.1.2) := by
  obtain ⟨_,q,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨rfl,group,nonempty⟩ := trial_spec found
  have nd : (members (reports f) (pivots f) p.1).Nodup := (List.nodup_dedup _).filter _
  refine ⟨List.length_pos_iff.mpr nonempty,group ▸ nd,?_⟩
  intro v hv
  rw [← group] at hv
  obtain ⟨live,allowed,safe⟩ := member_exact.mp hv
  have good : (p.1.1.1 ≠ v ∧ p.1.1.2 ≠ v) ∧ p.1.1.1 ≠ p.1.1.2 := by
    simpa only [admissible,Bool.and_eq_true_iff,bne_iff_ne] using allowed
  exact ⟨List.mem_dedup.mp live,good.1,fits_safe safe⟩

theorem discover_reduces_names {f : Rows} {p : Plan} (hit : discover f = some p) :
    (identify f p.2.1 p.2.2).vars.toFinset.card + p.2.2.length ≤ f.vars.toFinset.card := by
  obtain ⟨_,nd,valid⟩ := discover_spec hit
  have keep := (valid p.2.1 (by simp)).1
  have fresh := (List.nodup_cons.mp nd).1
  have allLive : p.2.2.toFinset ⊆ f.vars.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (valid v (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv))).1
  have subset : (identify f p.2.1 p.2.2).vars.toFinset ⊆ f.vars.toFinset \ p.2.2.toFinset := by
    intro v hv
    obtain ⟨y,n⟩ := identify_support keep fresh (List.mem_toFinset.mp hv)
    simpa only [Finset.mem_sdiff,List.mem_toFinset] using And.intro y n
  have total := (Finset.card_sdiff_add_card_eq_card allLive).le
  have count := Nat.add_le_add_right (Finset.card_le_card subset) p.2.2.toFinset.card
  have len := List.toFinset_card_of_nodup (List.nodup_cons.mp nd).2
  rw [len] at count total
  exact count.trans total

theorem discover_projects {f : Rows} {p : Plan} (hit : discover f = some p) (a : Nat → Bool) :
    (∃ c,(identify f p.2.1 p.2.2).eval (Function.update a p.2.1 c) = true) ↔
      ∃ b,f.eval b = true ∧ ∀ v, v ∉ p.2.1::p.2.2 → b v = a v :=
  let valid := (discover_spec hit).2.2
  identify_projects (fun v h => (valid v h).2.1) (fun v h => (valid v h).2.2) a

theorem discover_exact {f : Rows} {p : Plan} (width : ∀ r ∈ f,r.length ≤ 3) (hit : discover f = some p) :
    identify f p.2.1 p.2.2 ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ identify f p.2.1 p.2.2,r.length ≤ 3) ∧ (identify f p.2.1 p.2.2).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right (identify_width width),and_iff_right width]
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,bm,_⟩ := (discover_projects hit a).mp ⟨a p.2.1,by rwa [Function.update_eq_self]⟩
    exact ⟨b,bm⟩
  · rintro ⟨a,yes⟩
    obtain ⟨c,cm⟩ := (discover_projects hit a).mpr ⟨a,yes,fun _ _ => rfl⟩
    exact ⟨Function.update a p.2.1 c,cm⟩

theorem keeps_verdict {f : Rows} {b : Bool} (hit : TwoAnchors.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : TwoAnchors.solve f with
  | some value =>
    have same : value = b := by simpa [solve,old] using hit
    exact same ▸ TwoAnchors.solve_exact old
  | none =>
    by_cases width : narrow f = true
    · cases moved : discover f with
      | none => simp [solve,old,width,moved] at hit
      | some p =>
        have answer : TwoAnchors.solve (identify f p.2.1 p.2.2) = some b := by
          simpa [solve,old,width,moved] using hit
        exact (TwoAnchors.solve_exact answer).trans (discover_exact ((narrow_exact _).mp width) moved)
    · simp [solve,old,width] at hit

#print axioms members_maximum
#print axioms paint_safe
#print axioms identify_projects
#print axioms identify_size
#print axioms discover_complete
#print axioms discover_reduces_names
#print axioms discover_projects
#print axioms keeps_verdict
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SharedWord
