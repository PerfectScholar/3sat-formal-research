import ResidualNAEQuadraticPaidCoreTrace

namespace CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore

open Cslib.Logic.PL Cslib.Complexity
open ParityCore (Pin badPin without initial)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)

set_option maxHeartbeats 1900000

def invert (p : Pin) : Pin := (p.1,!p.2)

def choose (ps : Pins) (p : Pin) : Pins := invert p :: without ps p

def agrees (base group : Pins) (p : Pin) (other : Pins) : Bool :=
  other.any (fun q => XORSAT.solve (equations (choose group p ++ choose other q ++ base)))

def supports (base : Pins) (groups : List Pins) (ps : Pins) : Pins :=
  ps.filter (fun p => groups.all (agrees base ps p))

def offers (base : Pins) (groups : List Pins) : List (Pins × Pins) :=
  groups.map (fun ps => (ps,supports base groups ps))

def extract (o : Pins × Pins) : Pins :=
  let ruledOut := o.1.filter (fun p => !(o.2.contains p))
  if o.2.length == 1 then invert (o.2.headD ((0,0),false)) :: ruledOut else ruledOut

def learn (base : Pins) (groups : List Pins) : Option Pins :=
  let verdicts := offers base groups
  if verdicts.any (fun o => o.2.isEmpty) then none else some (verdicts.flatMap extract)

def feedback (e : Energy) : Option Pins :=
  let r := record (initial e.2)
  let gap := ParityCore.remainingSlack e r.1
  let base := ParityCore.pinsAt gap r.1.2
  let groups := (tight gap r.2).map Prod.snd
  (learn base groups).map (base ++ ·)

def Honors (a : Nat → Bool) (ps : Pins) : Prop := ∀ p ∈ ps, edgeBit a p.1 = p.2

private theorem honors_iff (a : Nat → Bool) (ps : Pins) : Honors a ps ↔ (equations ps).Holds a :=
  (pins_hold _ _).symm

private theorem honors_append {a : Nat → Bool} {ps qs : Pins}
    (one : Honors a ps) (two : Honors a qs) : Honors a (ps++qs) :=
  fun p hp => (List.mem_append.mp hp).elim (one p) (two p)

private theorem inverted_fits {a : Nat → Bool} {p : Pin} (bad : badPin a p = true) :
    edgeBit a (invert p).1 = (invert p).2 := by
  obtain ⟨key,bit⟩ := p
  cases t : edgeBit a key <;> cases bit <;> simp [badPin,invert,t] at bad ⊢

private theorem choose_fit {a : Nat → Bool} {ps : Pins} {p : Pin}
    (hit : badPin a p = true) (rest : ∀ q ∈ ps, q ≠ p → badPin a q = false) :
    Honors a (choose ps p) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | tail
  · exact inverted_fits hit
  · obtain ⟨inside,aside⟩ := List.mem_filter.mp tail
    have yes := rest q inside (bne_iff_ne.mp aside)
    simpa [badPin] using yes

private theorem sole_compatible {a : Nat → Bool} {base ps : Pins} {groups : List Pins} {p : Pin}
    (holds : Honors a base)
    (available : ∀ qs ∈ groups, ∃ q ∈ qs, badPin a q = true ∧ ∀ r ∈ qs, r ≠ q → badPin a r = false)
    (inside : p ∈ ps) (wrong : badPin a p = true)
    (alone : ∀ q ∈ ps, q ≠ p → badPin a q = false) : p ∈ supports base groups ps := by
  apply List.mem_filter.mpr
  refine ⟨inside,List.all_eq_true.mpr ?_⟩
  intro qs hqs
  obtain ⟨q,hq,hit,rest⟩ := available qs hqs
  apply List.any_eq_true.mpr
  refine ⟨q,hq,(XORSAT.solve_eq_true_iff _).mpr ⟨a,?_⟩⟩
  exact (honors_iff _ _).mp (honors_append (honors_append (choose_fit wrong alone) (choose_fit hit rest)) holds)

private theorem extract_source {base ps : Pins} {groups : List Pins} {p : Pin}
    (h : p ∈ extract (ps,supports base groups ps)) : ∃ q ∈ ps, p.1 = q.1 := by
  cases eq : supports base groups ps with
  | nil =>
    have hit : p ∈ ps.filter (fun q => !([] : Pins).contains q) := by
      simpa only [extract,eq,List.length_nil,show (0 == 1) = false from rfl,Bool.false_eq_true,ite_false] using h
    exact ⟨p,(List.mem_filter.mp hit).1,rfl⟩
  | cons q qs =>
    have baseMem : q ∈ ps := (List.mem_filter.mp (show q ∈ supports base groups ps by rw [eq]; simp)).1
    by_cases len : (q::qs).length == 1
    · have next : p ∈ invert q :: ps.filter (fun r => ! (q::qs).contains r) := by
        simpa only [extract,eq,len,ite_true,List.headD_cons] using h
      rcases List.mem_cons.mp next with rfl | tail
      · exact ⟨q,baseMem,rfl⟩
      · exact ⟨p,(List.mem_filter.mp tail).1,rfl⟩
    · have next : p ∈ ps.filter (fun r => !(q::qs).contains r) := by
        simpa only [extract,eq,len,Bool.false_eq_true,ite_false] using h
      exact ⟨p,(List.mem_filter.mp next).1,rfl⟩

private theorem extract_fit {a : Nat → Bool} {base group : Pins} {groups : List Pins} {p : Pin}
    (member : p ∈ supports base groups group) (bad : badPin a p = true)
    (unique : ∀ q ∈ group, q ≠ p → badPin a q = false) :
    Honors a (extract (group,supports base groups group)) := by
  let viable := supports base groups group
  have rejected : Honors a (group.filter (fun q => !viable.contains q)) := by
    intro q hq
    obtain ⟨inside,absent⟩ := List.mem_filter.mp hq
    have different : q ≠ p := by
      intro eq
      subst q
      have present : viable.contains p = true := List.contains_iff_mem.mpr member
      rw [present] at absent
      contradiction
    have good := unique q inside different
    simpa [badPin] using good
  by_cases singleton : viable.length == 1
  · have lengthOne := beq_iff_eq.mp singleton
    obtain ⟨q,eq⟩ := List.length_eq_one_iff.mp lengthOne
    have same : q = p := by
      have mp : p ∈ viable := member
      rw [eq] at mp
      exact (List.mem_singleton.mp mp).symm
    have hv : viable.headD ((0,0),false) = p := by rw [eq,same]; rfl
    have result : extract (group,viable) = invert p :: group.filter (fun q => !viable.contains q) := by
      simp only [extract,singleton,ite_true,hv]
    change Honors a (extract (group,viable))
    rw [result]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | other
    · exact inverted_fits bad
    · exact rejected q other
  · change Honors a (extract (group,viable))
    have result : extract (group,viable) = group.filter (fun q => !viable.contains q) := by
      simp only [extract,singleton,Bool.false_eq_true,ite_false]
    rw [result]
    exact rejected

theorem learn_models {a : Nat → Bool} {base : Pins} {groups : List Pins}
    (holds : Honors a base)
    (available : ∀ qs ∈ groups, ∃ q ∈ qs, badPin a q = true ∧ ∀ r ∈ qs, r ≠ q → badPin a r = false) :
    ∃ learned, learn base groups = some learned ∧ Honors a learned := by
  have noEmpty : (offers base groups).any (fun o => o.2.isEmpty) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨offer,inside,empty⟩ := List.any_eq_true.mp yes
    obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp inside
    obtain ⟨p,hp,hit,rest⟩ := available ps hps
    have found := sole_compatible holds available hp hit rest
    cases eq : supports base groups ps <;> simp [eq] at found empty
  refine ⟨(offers base groups).flatMap extract,by simp only [learn,noEmpty,Bool.false_eq_true,ite_false],?_⟩
  intro p hp
  obtain ⟨o,seen,extracted⟩ := List.mem_flatMap.mp hp
  obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp seen
  obtain ⟨q,hq,hit,rest⟩ := available ps hps
  exact extract_fit (sole_compatible holds available hq hit rest) hit rest p extracted

theorem feedback_models {e : Energy} {a : Nat → Bool} (feasible : energyCost a e.2 ≤ (e.1 : ℚ)) :
    ∃ ps, feedback e = some ps ∧ (equations ps).Holds a := by
  let r := record (initial e.2)
  let gap := ParityCore.remainingSlack e r.1
  let base := ParityCore.pinsAt gap r.1.2
  let active := tight gap r.2
  have same : r.1 = ParityCore.account e := record_account _
  have baseSame : base = ParityCore.pins e := by simp only [base,gap,same,ParityCore.pins]
  have holds : Honors a base := (honors_iff _ _).mpr (baseSame.symm ▸ ParityCore.pins_fit feasible)
  have models (ps : Pins) (h : ps ∈ active.map Prod.snd) :
      ∃ q ∈ ps, badPin a q = true ∧ ∀ r ∈ ps, r ≠ q → badPin a r = false := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have ready : t ∈ tight (ParityCore.remainingSlack e (ParityCore.account e)) (record (initial e.2)).2 := by
      simpa only [active,gap,same,r] using ht
    exact original_model_unique feasible ready
  obtain ⟨learned,eq,fit⟩ := learn_models holds models
  refine ⟨base++learned,?_,(honors_iff _ _).mp (honors_append holds fit)⟩
  change (learn base (active.map Prod.snd)).map (base ++ ·) = _
  rw [eq]
  rfl

theorem feedback_sources {e : Energy} {ps : Pins} (ready : feedback e = some ps)
    {p : Pin} (used : p ∈ ps) :
    ∃ r ∈ e.2, r.1.1 ≠ r.1.2 ∧ p.1 = r.1 := by
  let r := record (initial e.2)
  let active := tight (ParityCore.remainingSlack e r.1) r.2
  let base := ParityCore.pinsAt (ParityCore.remainingSlack e r.1) r.1.2
  let groups := active.map Prod.snd
  let xs := offers base groups
  have same : r.1 = ParityCore.account e := record_account _
  have shape : ∃ ys, ps = base++ys ∧ ys = xs.flatMap extract := by
    change (learn base groups).map (base ++ ·) = some ps at ready
    cases eq : xs.any (fun o => o.2.isEmpty)
    · have found : learn base groups = some (xs.flatMap extract) := by
        change (if xs.any (fun o => o.2.isEmpty) then none else some (xs.flatMap extract)) = _
        simp [eq]
      rw [found] at ready
      exact ⟨_,(Option.some.inj ready).symm,rfl⟩
    · have denied : learn base groups = none := by
        change (if xs.any (fun o => o.2.isEmpty) then none else some (xs.flatMap extract)) = _
        simp [eq]
      rw [denied] at ready
      cases ready
  obtain ⟨ys,rfl,rfl⟩ := shape
  rcases List.mem_append.mp used with direct | inferred
  · have inBase : p ∈ ParityCore.pins e := by simpa only [base,same,ParityCore.pins] using direct
    obtain ⟨q,hq,_,eq⟩ := ParityCore.pins_source inBase
    obtain ⟨x,hx,off,origin⟩ := ParityCore.starting_source
      (ParityCore.account_source e (List.mem_map_of_mem hq))
    exact ⟨x,hx,off,congrArg Prod.fst (eq.symm.trans origin)⟩
  · obtain ⟨o,seen,extracted⟩ := List.mem_flatMap.mp inferred
    obtain ⟨group,listed,rfl⟩ := List.mem_map.mp seen
    obtain ⟨q,hq,eq⟩ := extract_source extracted
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp listed
    have onTrail := (List.mem_filter.mp ht).1
    have source := (record_ticket_data (initial e.2) onTrail).1 hq
    obtain ⟨x,hx,off,origin⟩ := ParityCore.starting_source source
    exact ⟨x,hx,off,eq.trans (congrArg Prod.fst origin)⟩

#print axioms learn_models
#print axioms feedback_models
#print axioms feedback_sources

end CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore
