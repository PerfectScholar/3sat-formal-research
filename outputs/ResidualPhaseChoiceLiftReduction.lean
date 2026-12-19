import ResidualPhaseChoiceLiftEncoding

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

open Cslib.Logic.PL
open ChoicePair (Domain allowed offer others)
open BinaryAffine (Lit)

def guardSelection (f : CNF Nat) (w : Nat → Lit) : Prop :=
  (∀ d ∈ survivors (body f), w d.2 ∈ d.1) ∧
  ∀ d ∈ survivors (body f), ∀ e ∈ survivors (body f), d.2 ≠ e.2 →
    allowed (query f).2 (offer d (w d.2)) (offer e (w e.2)) = true

theorem projected_selection (f : CNF Nat) (w : Nat → Lit) :
    Selects (project (query f) pivot) w ↔ guardSelection f w := by
  let rel := (query f).2
  let ds := survivors (body f)
  let keep := ChoicePair.restrict rel pivot
  have act : (project (query f) pivot).1 = ds.map keep := by
    change ((others (build (body f)).1 pivot).map keep) = _
    rw [others_eq]
  constructor
  · intro h
    refine ⟨fun d hd => (List.mem_filter.mp (h.1 (keep d) (by rw [act]; exact List.mem_map_of_mem hd))).1,?_⟩
    intro d hd e he diff
    have dp : keep d ∈ (project (query f) pivot).1 := by rw [act]; exact List.mem_map_of_mem hd
    have ep : keep e ∈ (project (query f) pivot).1 := by rw [act]; exact List.mem_map_of_mem he
    exact ChoicePair.allowed_sublist (constrain_sublist rel pivot) (h.2 (keep d) dp (keep e) ep diff)
  · rintro ⟨inRow,coherent⟩
    have joint (d : Domain) (hd : d ∈ ds) (e : Domain) (he : e ∈ ds) :
        ChoicePair.joint rel pivot (offer d (w d.2)) (offer e (w e.2)) = true := by
      obtain ⟨i,first,second⟩ := avoid_two (penalty (offer d (w d.2))) (penalty (offer e (w e.2)))
      have mem := pivot_lit i
      exact List.any_eq_true.mpr ⟨(i.val,true),mem,Bool.and_eq_true_iff.mpr
        ⟨(pivot_rule hd (inRow d hd) mem).mpr first,(pivot_rule he (inRow e he) mem).mpr second⟩⟩
    constructor
    · intro p hp
      rw [act] at hp
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      obtain ⟨x,hx,test⟩ := List.any_eq_true.mp (joint d hd d hd)
      exact List.mem_filter.mpr ⟨inRow d hd,List.any_eq_true.mpr ⟨x,hx,(Bool.and_eq_true_iff.mp test).1⟩⟩
    · intro p hp q hq diff
      rw [act] at hp hq
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
      exact (allowed_constrain ..).mpr ⟨coherent d hd e he diff,joint d hd e he⟩

def truth (f : CNF Nat) (w : Nat → Lit) (n : Nat) : Bool :=
  (survivors (body f)).any (fun d => w d.2 == (n,true))

theorem truth_selected {f : CNF Nat} {w : Nat → Lit} (valid : guardSelection f w) {d : Domain}
    (hd : d ∈ survivors (body f)) : truth f w (w d.2).1 = (w d.2).2 := by
  rcases hval : w d.2 with ⟨n,b⟩
  cases b
  · apply Bool.eq_false_iff.mpr
    intro clash
    obtain ⟨e,he,yes⟩ := List.any_eq_true.mp clash
    have pos : w e.2 = (n,true) := beq_iff_eq.mp yes
    by_cases same : d.2 = e.2
    · rw [same,pos] at hval
      exact Bool.false_ne_true (congrArg Prod.snd hval).symm
    · have rule := (allowed_rule (survivor_orig hd) (survivor_orig he) (valid.1 d hd) (valid.1 e he)).mp
        (valid.2 d hd e he same)
      simp [permits,consistent,offer,hval,pos] at rule
  · exact List.any_eq_true.mpr ⟨d,hd,beq_iff_eq.mpr hval⟩

theorem truth_body {f : CNF Nat} {w : Nat → Lit} (valid : guardSelection f w) :
    (body f).eval (truth f w) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨d,hd,eq⟩ := data_domain hr
  have member := is_survivor.mpr (Or.inr (Or.inr (Or.inr (Or.inr hd))))
  rw [← eq]
  exact (Clause.eval_eq_true_iff ..).mpr ⟨w d.2,valid.1 d member,truth_selected valid member⟩

private theorem selected_bit {n : Nat} {a : Nat → Bool} {l : Lit} (hl : l ∈ bitRow n) (selected : a l.1 = l.2) :
    l = (n,a n) := by
  rcases List.mem_cons.mp hl with rfl | later
  · simp [selected]
  · cases List.mem_singleton.mp later
    simp [selected]

theorem choose_survivors {f : CNF Nat} {a : Nat → Bool}
    (model : (body f).eval a = true) (hubOn : a 5 = true) :
    ∃ w, guardSelection f w ∧ ∀ d ∈ survivors (body f), a (w d.2).1 = (w d.2).2 := by
  classical
  let ds := survivors (body f)
  have binaryChoice (n : Nat) : ∃ l ∈ bitRow n, a l.1 = l.2 := by
    refine ⟨(n,a n),?_,rfl⟩
    cases a n <;> simp [bitRow]
  have read (d : Domain) (hd : d ∈ ds) : ∃ l ∈ d.1, a l.1 = l.2 := by
    rcases is_survivor.mp hd with rfl | rfl | rfl | rfl | source
    · exact binaryChoice 9
    · exact binaryChoice 3
    · exact binaryChoice 4
    · exact binaryChoice 5
    · exact (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ (data_clause source))
  have choose (i : Nat) : ∃ l : Lit, ∀ d ∈ ds, d.2 = i → l ∈ d.1 ∧ a l.1 = l.2 := by
    by_cases used : ∃ d ∈ ds, d.2 = i
    · obtain ⟨d,hd,eq⟩ := used
      obtain ⟨l,hl,yes⟩ := read d hd
      refine ⟨l,fun p hp pi => ?_⟩
      have same : p = d := ChoicePair.eq_of_id (state_unique (body f)) (survivor_orig hp) (survivor_orig hd) (pi.trans eq.symm)
      exact ⟨same.symm ▸ hl,yes⟩
    · exact ⟨(0,false),fun d hd eq => (used ⟨d,hd,eq⟩).elim⟩
  let w (i : Nat) := Classical.choose (choose i)
  have used (d : Domain) (hd : d ∈ ds) : w d.2 ∈ d.1 ∧ a (w d.2).1 = (w d.2).2 :=
    Classical.choose_spec (choose d.2) d hd rfl
  have on (d : Domain) (hd : d ∈ ds) (e : Domain) :
      oriented (body f) (offer d (w d.2)) (offer e (w e.2)) = true := by
    have pos : d.2 ≠ 0 := Nat.ne_of_gt (survivor_positive hd)
    by_cases atHub : d.2 = 4
    · have eq : d = hub := ChoicePair.eq_of_id (state_unique (body f)) (survivor_orig hd)
        (survivor_orig (is_survivor.mpr (by simp))) atHub
      have sign : (w d.2).2 = true := by
        rw [eq] at hd ⊢
        have chosen := used hub hd
        rw [selected_bit chosen.1 chosen.2,hubOn]
      have signAt : (w 4).2 = true := atHub ▸ sign
      simp [oriented,offer,atHub,signAt]
    · simp [oriented,offer,pos,atHub]
  refine ⟨w,⟨fun d hd => (used d hd).1,?_⟩,fun d hd => (used d hd).2⟩
  intro d hd e he _
  apply (allowed_rule (survivor_orig hd) (survivor_orig he) (used d hd).1 (used e he).1).mpr
  have both : consistent (offer d (w d.2)) (offer e (w e.2)) = true := by
    by_cases eq : (w d.2).1 = (w e.2).1
    · have same : (w d.2).2 = (w e.2).2 := (used d hd).2.symm.trans (eq ▸ (used e he).2)
      simp [consistent,offer,eq,same]
    · simp [consistent,offer,eq]
  simp [permits,both,on d hd e,on e he d]

def liftWorld (v : Nat → Bool) (safe : Bool) (n : Nat) : Bool :=
  if n < 8 then (n == 5) || ((n == 4) && safe) else v (n-8)

private theorem world_body {f : CNF Nat} {v : Nat → Bool} (model : (AffinePeriodHardness.query f).eval v = true) (safe : Bool) :
    (body f).eval (liftWorld v safe) = true := by
  rw [body_eval]
  have keep : liftWorld v safe ∘ shift = v := by
    funext i
    have ge : ¬i+8 < 8 := by omega
    simp [shift,liftWorld,ge]
  rw [keep]
  exact model

theorem original_always_satisfiable (f : CNF Nat) : ChoicePair.Model (query f) := by
  obtain ⟨v,hv⟩ := AffinePeriodHardness.query_sat f
  obtain ⟨w,yes,fit⟩ := choose_survivors (world_body hv true) (by simp [liftWorld])
  have after := (projected_selection f w).mpr yes
  have extends_ : Witness (query f) pivot w := by
    refine ⟨(2,true),by decide,fun d hd => ?_⟩
    have stable : others (query f).1 pivot = survivors (body f) := others_eq _
    rw [stable] at hd
    apply (pivot_rule hd (yes.1 d hd) (by decide : (2,true) ∈ pivot.1)).mpr
    by_cases atC : d.2 = 3
    · have eq : d = secondTest := ChoicePair.eq_of_id (state_unique (body f)) (survivor_orig hd)
        (survivor_orig (is_survivor.mpr (by simp))) atC
      subst d
      have chosen := selected_bit (yes.1 secondTest hd) (fit secondTest hd)
      have bit : liftWorld v true 4 = true := by simp [liftWorld]
      change w 3 = (4,liftWorld v true 4) at chosen
      simp [offer,secondTest,penalty,chosen,bit]
    · have tag : (offer d (w d.2)).1 ≠ 3 := atC
      simp [penalty,tag]
      split
      · decide
      · split <;> decide
  obtain ⟨a,orig,_⟩ := (extension_iff_witness (state_unique _) (pivot_member _) after).mpr extends_
  exact ⟨a,orig⟩

theorem extension_exact_iff_unsat (f : CNF Nat) :
    ExtensionExact (query f) pivot ↔ ¬ f.Satisfiable := by
  have gateOn : guardRow ∈ survivors (body f) := by simp [survivors]
  have bIn : firstTest ∈ survivors (body f) := by simp [survivors]
  have cIn : secondTest ∈ survivors (body f) := by simp [survivors]
  have rest : others (build (body f)).1 pivot = survivors (body f) := others_eq _
  constructor
  · rintro lift ⟨a,ma⟩
    obtain ⟨v,hv,on⟩ := (AffinePeriodHardness.query_guard_true_iff f).mpr ⟨a,ma⟩
    obtain ⟨w,yes,fit⟩ := choose_survivors (world_body hv false) (by simp [liftWorld])
    have after := (projected_selection f w).mpr yes
    obtain ⟨p,available,all⟩ := (extension_iff_witness (state_unique _) (pivot_member _) after).mp (lift _ after)
    have guardPick : w 1 = (9,true) := by
      have h := selected_bit (yes.1 guardRow gateOn) (fit guardRow gateOn)
      change w 1 = (9,liftWorld v false 9) at h
      have bit : liftWorld v false 9 = true := by simpa [liftWorld] using on
      simpa only [bit] using h
    have bPick : w 2 = (3,false) := by
      have h := selected_bit (yes.1 firstTest bIn) (fit firstTest bIn)
      change w 2 = (3,liftWorld v false 3) at h
      simpa [liftWorld] using h
    have cPick : w 3 = (4,false) := by
      have h := selected_bit (yes.1 secondTest cIn) (fit secondTest cIn)
      change w 3 = (4,liftWorld v false 4) at h
      simpa [liftWorld] using h
    have permitted (d : Domain) (hd : d ∈ survivors (body f)) : penalty (offer d (w d.2)) ≠ some p.1 :=
      (pivot_rule hd (yes.1 d hd) available).mp (all d (by rwa [rest]))
    have deniedZero := permitted firstTest bIn
    have deniedOne := permitted guardRow gateOn
    have deniedTwo := permitted secondTest cIn
    simp only [pivot,List.mem_cons,List.not_mem_nil,or_false] at available
    rcases available with rfl | rfl | rfl
    · exact deniedZero (by simp [offer,firstTest,bPick,penalty])
    · exact deniedOne (by simp [offer,guardRow,guardPick,penalty])
    · exact deniedTwo (by simp [offer,secondTest,cPick,penalty])
  · intro unsat w after
    have selected := (projected_selection f w).mp after
    have on : w 1 ≠ (9,true) := by
      intro pos
      have atGate := truth_selected selected gateOn
      change truth f w (w 1).1 = (w 1).2 at atGate
      rw [pos] at atGate
      have sat : (AffinePeriodHardness.query f).eval (truth f w ∘ shift) = true :=
        (body_eval f _).symm ▸ truth_body selected
      exact unsat ((AffinePeriodHardness.query_guard_true_iff f).mp ⟨_,sat,atGate⟩)
    have off : (w 1).2 = false := by
      have which := selected.1 guardRow gateOn
      change w 1 ∈ [(9,false),(9,true)] at which
      rcases List.mem_cons.mp which with eq | eq
      · rw [eq]
      · exact (on (List.mem_singleton.mp eq)).elim
    apply (extension_iff_witness (state_unique _) (pivot_member _) after).mpr
    refine ⟨(1,true),by decide,fun d hd => ?_⟩
    rw [rest] at hd
    apply (pivot_rule hd (selected.1 d hd) (by decide : (1,true) ∈ pivot.1)).mpr
    have noGuard : ((offer d (w d.2)).1 == 1 && (offer d (w d.2)).2.2) = false := by
      by_cases eq : d.2 = 1 <;> simp [offer,eq,off]
    unfold penalty
    rw [noGuard]
    simp only [Bool.false_eq_true,ite_false]
    split
    · decide
    · split <;> decide

end CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.original_always_satisfiable
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.extension_exact_iff_unsat
