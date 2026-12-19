import ResidualNAEQuadraticParityCoreSignedCliqueInvoiceNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Constraint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
open Trace (badCount selectedPins Domain Domains HoldsDomains domain)
open Invoice (Event State)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Balances := List Vertices
abbrev Config := List Pin×(Domains×Balances)

def HoldsBalances (a : Nat→Bool) (rs : Balances) : Prop := ∀ r∈rs,|tally a r|≤1

def Models (c : Config) (a : Nat→Bool) : Prop :=
  (equations c.1).Holds a ∧ HoldsDomains a c.2.1 ∧ HoldsBalances a c.2.2

def Supported (e : Event) : Prop :=
  ∀ ls,e.2.2=some ls→0<ls.length ∧ (cliquePins ls).Nodup ∧ cliquePins ls⊆e.2.1

theorem selected_contains {cs : Capacities} {ps : List Pin} (sub : ps⊆cs.map Prod.fst) :
    ps⊆selectedPins cs ps := by
  intro p pm
  obtain ⟨r,rm,eq⟩ := List.mem_map.mp (sub pm)
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨rm,by simp [eq,pm]⟩,eq⟩

theorem record_supported (s : State) (h : ∀ e∈s.2,Supported e) :
    ∀ e∈(Invoice.record s).2,Supported e := by
  cases pick : choose (s.1.2.map Prod.fst) with
  | some ls =>
    obtain ⟨width,nd,sub⟩ := choose_data pick
    intro e em
    simp only [Invoice.record,pick] at em
    rcases List.mem_cons.mp em with rfl | tail
    · intro qs eq
      have same : ls=qs := Option.some.inj eq
      subst qs
      exact ⟨by omega,nd,selected_contains sub⟩
    · exact h e tail
  | none =>
    cases eq : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
    | true => simpa [Invoice.record,pick,eq] using h
    | false =>
      intro e em
      simp only [Invoice.record,pick,eq,Bool.false_eq_true,ite_false] at em
      rcases List.mem_cons.mp em with rfl | tail
      · intro ls eq
        contradiction
      · exact h e tail

theorem run_supported (cs : Capacities) : ∀ e∈(Invoice.run cs).2,Supported e := by
  have inv (n : Nat) : ∀ e∈(Invoice.record^[n] ((0,cs),[])).2,Supported e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact record_supported _ ih
  exact inv cs.length

theorem assess_valid (cs : Capacities) (v : valid cs) : valid (SignedClique.assess cs).2 := by
  have inv (n : Nat) : valid (SignedClique.tick^[n] (0,cs)).2 := by
    induction n with
    | zero => exact v
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact tick_valid ih
  exact inv cs.length

def extras (e : Event) : List Pin :=
  match e.2.2 with
  | none => []
  | some ls => e.2.1.diff (cliquePins ls)

def localDomains (e : Event) : Domains :=
  match e.2.2 with
  | none => [domain e.2.1]
  | some _ => []

def localBalances (e : Event) : Balances :=
  match e.2.2 with
  | none => []
  | some ls => [ls]

theorem count_split (a : Nat→Bool) {ps qs : List Pin} (nd : qs.Nodup) (sub : qs⊆ps) :
    badCount (badPin a) ps=badCount (badPin a) qs+badCount (badPin a) (ps.diff qs) := by
  have perm := List.subperm_append_diff_self_of_count_le
    (List.subperm_ext_iff.mp (List.subperm_of_subset nd sub))
  have eq := (perm.filter (badPin a)).length_eq
  simpa [badCount,List.filter_append] using eq.symm

theorem count_zero_iff (a : Nat→Bool) (ps : List Pin) :
    badCount (badPin a) ps=0↔(equations ps).Holds a := by
  rw [pins_hold]
  simp only [badCount,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  constructor
  · intro h p pm
    simpa [badPin] using h p pm
  · intro h p pm
    simp [badPin,h p pm]

theorem event_exact (a : Nat→Bool) (e : Event) (h : Supported e) :
    badCount (badPin a) e.2.1=Invoice.lower e↔Models (extras e,localDomains e,localBalances e) a := by
  cases kind : e.2.2 with
  | none => simp [Invoice.lower,Models,extras,localDomains,localBalances,kind,HoldsDomains,HoldsBalances,
      pins_hold,Trace.domain_exact]
  | some ls =>
    obtain ⟨live,nd,sub⟩ := h ls kind
    have eq := count_split a nd sub
    have lower := clique_lower a ls live
    have model_eq : Models (extras e,localDomains e,localBalances e) a↔
        (equations (e.2.1.diff (cliquePins ls))).Holds a ∧ |tally a ls|≤1 := by
      simp [Models,extras,localDomains,localBalances,kind,HoldsDomains,HoldsBalances]
    rw [model_eq,←count_zero_iff,←tight_iff a ls live]
    simp only [Invoice.lower,kind]
    omega

theorem append_pins (a : Nat→Bool) (ps qs : List Pin) :
    (equations (ps++qs)).Holds a↔(equations ps).Holds a∧(equations qs).Holds a := by
  simp only [pins_hold,List.forall_mem_append]

def eventsConfig (es : List Event) : Config :=
  (es.flatMap extras,es.flatMap localDomains,es.flatMap localBalances)

theorem events_exact (a : Nat→Bool) (es : List Event) (h : ∀ e∈es,Supported e) :
    (∀ e∈es,badCount (badPin a) e.2.1=Invoice.lower e)↔Models (eventsConfig es) a := by
  induction es with
  | nil => simp [eventsConfig,Models,HoldsDomains,HoldsBalances,pins_hold]
  | cons e es ih =>
    have head := event_exact a e (h e List.mem_cons_self)
    have tail := ih (fun q qm=>h q (List.mem_cons_of_mem _ qm))
    rw [List.forall_mem_cons,head,tail]
    simp only [Models,eventsConfig,List.flatMap_cons,append_pins,HoldsDomains,HoldsBalances,List.forall_mem_append]
    tauto

def compileState (s : State) : Config :=
  let c := eventsConfig s.2
  (s.1.2.map Prod.fst++c.1,c.2)

def prepare (cs : Capacities) : Config := compileState (Invoice.run cs)

theorem prepare_exact (cs : Capacities) (v : valid cs) (a : Nat→Bool) :
    Models (prepare cs) a↔
      cost (badPin a) (SignedClique.assess cs).2=0 ∧
      ∀ e∈(Invoice.run cs).2,badCount (badPin a) e.2.1=Invoice.lower e := by
  have base := Trace.residual_zero_iff a _ (assess_valid cs v)
  rw [events_exact a _ (run_supported cs),base]
  unfold prepare compileState Models
  rw [append_pins,Invoice.run_account]
  tauto

theorem saturation_exact (cs : Capacities) (v : valid cs) (a : Nat→Bool) :
    Models (prepare cs) a↔cost (badPin a) cs≤(SignedClique.assess cs).1 :=
  (prepare_exact cs v a).trans (Invoice.saturation_exact cs v a).symm

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev D := Trace.encDomain
private abbrev Ds := Trace.encDomains
abbrev encVertices := encList (encPair N B)
abbrev encBalances := encList encVertices
abbrev encConfig := encPair Ps (encPair Ds encBalances)
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev Ev := encPair N (encPair Ps (encOption Ls))
private abbrev Es := encList Ev
private abbrev S := encPair encAccount Es

theorem diff_poly : ComputableInPolyTime (fun p : List Pin×List Pin=>p.1.diff p.2) (encPair Ps Ps) Ps := by
  have fold := foldl_of_bounded_growth (step:=List.erase) (snd Ps Ps) (fst Ps Ps) Trace.erase_pin_poly
      (growth:=0) (fun ps p=>by simpa only [Nat.add_zero] using list_encoding_le P (List.erase_sublist (l:=ps) (a:=p)))
  exact fold.of_enc_eq (fun p=>by rw [List.diff_eq_foldl])

theorem extras_poly : ComputableInPolyTime extras Ev Ps := by
  let kind := (snd N (encPair Ps (encOption Ls))).snd'
  let selected := (fst Ev Ls).snd'.fst'
  let body := diff_poly.comp (selected.prod (clique_pins_poly.comp (snd Ev Ls)))
  have out := optionElimWithInput (body:=fun (e : Event) ls=>e.2.1.diff (cliquePins ls))
    kind (const []) body
  exact out.of_enc_eq (fun e=>by cases h : e.2.2 <;> simp [extras,h])

theorem local_domains_poly : ComputableInPolyTime localDomains Ev Ds := by
  let kind := (snd N (encPair Ps (encOption Ls))).snd'
  let actual := (snd N (encPair Ps (encOption Ls))).fst'
  let fallback := cons' (Trace.domain_poly.comp actual) (const (encOut:=Ds) [])
  have out := optionElimWithInput (body:=fun (_ : Event) (_ : Vertices)=>([] : Domains))
    kind fallback (const [])
  exact out.of_enc_eq (fun e=>by cases h : e.2.2 <;> simp [localDomains,h])

theorem local_balances_poly : ComputableInPolyTime localBalances Ev Bs := by
  let kind := (snd N (encPair Ps (encOption Ls))).snd'
  have out := optionElimWithInput (body:=fun (_ : Event) ls=>[ls])
    kind (const []) (cons' (snd Ev Ls) (const (encOut:=Bs) []))
  exact out.of_enc_eq (fun e=>by cases h : e.2.2 <;> simp [localBalances,h])

theorem events_poly : ComputableInPolyTime eventsConfig Es encConfig := by
  let left := flatMapWithInput (f:=fun (_ : List Event) e=>extras e) (id' (encIn:=Es))
    (extras_poly.comp (snd Es Ev))
  let middle := flatMapWithInput (f:=fun (_ : List Event) e=>localDomains e) (id' (encIn:=Es))
    (local_domains_poly.comp (snd Es Ev))
  let right := flatMapWithInput (f:=fun (_ : List Event) e=>localBalances e) (id' (encIn:=Es))
    (local_balances_poly.comp (snd Es Ev))
  exact left.prod (middle.prod right)

theorem state_poly : ComputableInPolyTime compileState S encConfig := by
  let rows := (fst encAccount Es).snd'
  let base := (map (fst P N)).comp rows
  let rest := events_poly.comp (snd encAccount Es)
  exact (listAppend' base rest.fst').prod rest.snd'

theorem prepare_poly : ComputableInPolyTime prepare encCapacities encConfig :=
  state_poly.comp Invoice.run_poly

#print axioms run_supported
#print axioms event_exact
#print axioms events_exact
#print axioms prepare_exact
#print axioms saturation_exact
#print axioms prepare_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Constraint



