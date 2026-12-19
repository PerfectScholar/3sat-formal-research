import ResidualColourPaletteBoundaryGateWitnessBinaryProjection
import ResidualPhaseAffineProjection

namespace CanonicalResidual.AffineSignalProjection

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessProjection (group_extension)

set_option maxRecDepth 6000
set_option maxHeartbeats 1650000

abbrev Signal := List Nat
abbrev Binding := Nat × AffineEquation Nat
abbrev Bindings := List Binding
abbrev Tagged := Signal × Literal Nat
abbrev Group := Signal × Clause Nat
abbrev Trial := Group × Bool
abbrev Job := GuardImplicationTable.Oracle × List Trial
abbrev Request := CNF Nat × Bindings

def value (a : Nat → Bool) (s : Signal) : Bool := (s.map a).sum
def read (a : Nat → Bool) (e : AffineEquation Nat) : Bool := value a e.vars ^^ e.rhs

def normalized (bs : Bindings) : List Tagged :=
  let names := XORSAT.labels (bs.map Prod.snd)
  bs.map fun b => ((PhaseJoin.AffineRows.canonical names b.2).vars,(b.1,b.2.rhs))

def bucket (q : List Tagged × Signal) : Clause Nat :=
  (q.1.filter fun t => t.1 == q.2).map Prod.snd

def groups (bs : Bindings) : List Group :=
  let tags := normalized bs
  ((tags.map Prod.fst).dedup).map fun s => (s,bucket (tags,s))

def pins (q : Trial) : Clause Nat := q.1.2.map fun p => (p.1,q.2 ^^ p.2)
def trials (gs : List Group) : List Trial :=
  gs.flatMap fun g => [(g,false),(g,true)]

def refusal (q : GuardImplicationTable.Oracle × Trial) : Bool := UnitConsequences.rejects (q.1,pins q.2)
def literal (t : Trial) : Literal Signal := (t.1.1,!t.2)

def units (q : Job) : CNF Signal :=
  (q.2.filter fun t => refusal (q.1,t)).map fun t => [literal t]

def deniesPair (q : (GuardImplicationTable.Oracle × Trial) × Trial) : Bool :=
  q.1.2.1.1 != q.2.1.1 && UnitConsequences.rejects (q.1.1,pins q.1.2 ++ pins q.2)

def fromTrial (q : Job × Trial) : CNF Signal :=
  (q.1.2.filter fun t => deniesPair ((q.1.1,q.2),t)).map fun t => [literal q.2,literal t]

def pairs (q : Job) : CNF Signal := q.2.flatMap fun t => fromTrial (q,t)
def clauses (q : Job) : CNF Signal := units q ++ pairs q

def fits (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def finish (q : Job) : CNF Signal := if q.1.1 then [[]] else clauses q

def project (q : Request) : Option (CNF Signal) :=
  if fits q.1 then some (finish (GuardImplicationTable.build q.1,trials (groups q.2))) else none

def Boundary (q : Request) (a : Nat → Bool) : Prop :=
  ∃ u : Nat → Bool,q.1.eval u = true ∧ ∀ b ∈ q.2,u b.1 = read a b.2

def requests (a : Nat → Bool) (gs : List Group) : Clause Nat :=
  gs.flatMap fun g => pins (g,value a g.1)

private theorem normalized_read {bs : Bindings} {b : Binding} (used : b ∈ bs) (a : Nat → Bool) :
    (value a (PhaseJoin.AffineRows.canonical (XORSAT.labels (bs.map Prod.snd)) b.2).vars ^^ b.2.rhs) = read a b.2 := by
  let names := XORSAT.labels (bs.map Prod.snd)
  let eqn : AffineEquation Nat := ⟨b.2.vars,value a b.2.vars⟩
  have contained : eqn.vars ⊆ names := by
    intro v hv
    exact XORSAT.mem_labels.mpr ⟨b.2,List.mem_map_of_mem used,hv⟩
  have haveSum : (PhaseJoin.AffineRows.canonical names eqn).Holds a :=
    (PhaseJoin.AffineRows.canonical_eval eqn (XORSAT.nodup_labels _) contained a).mpr rfl
  exact congrArg (fun v => v ^^ b.2.rhs) haveSum

private theorem bucket_exact {ts : List Tagged} {s : Signal} {p : Literal Nat} :
    p ∈ bucket (ts,s) ↔ (s,p) ∈ ts := by
  simp only [bucket,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨k,l⟩,⟨ht,rfl⟩,rfl⟩
    exact ht
  · exact fun h => ⟨(s,p),⟨h,rfl⟩,rfl⟩

private theorem group_of_tag {bs : Bindings} {s : Signal} {p : Literal Nat} (member : (s,p) ∈ normalized bs) :
    (s,bucket (normalized bs,s)) ∈ groups bs :=
  List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem member))

private theorem tag_of_group {bs : Bindings} {g : Group} (used : g ∈ groups bs) {p : Literal Nat}
    (hp : p ∈ g.2) : (g.1,p) ∈ normalized bs := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  exact bucket_exact.mp hp

theorem group_key_unique {bs : Bindings} {g h : Group}
    (hg : g ∈ groups bs) (hh : h ∈ groups bs) (same : g.1 = h.1) : g = h := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp hg
  obtain ⟨y,_,out⟩ := List.mem_map.mp hh
  subst g
  subst h
  change x = y at same
  subst y
  rfl

theorem boundary_requests (q : Request) (a : Nat → Bool) :
    Boundary q a ↔ UnitConsequences.Feasible q.1 (requests a (groups q.2)) := by
  constructor
  · rintro ⟨u,eval,bindings⟩
    refine ⟨u,eval,?_⟩
    intro p hp
    obtain ⟨g,hg,listed⟩ := List.mem_flatMap.mp hp
    obtain ⟨tag,ht,eq⟩ := List.mem_map.mp listed
    obtain ⟨b,hb,beq⟩ := List.mem_map.mp (tag_of_group hg ht)
    have first : (PhaseJoin.AffineRows.canonical (XORSAT.labels (q.2.map Prod.snd)) b.2).vars = g.1 :=
      congrArg Prod.fst beq
    have second : (b.1,b.2.rhs) = tag := congrArg Prod.snd beq
    subst p
    change u tag.1 = (value a g.1 ^^ tag.2)
    rw [← second,← first]
    exact (bindings b hb).trans (normalized_read hb a).symm
  · rintro ⟨u,eval,known⟩
    refine ⟨u,eval,?_⟩
    intro b hb
    let s := (PhaseJoin.AffineRows.canonical (XORSAT.labels (q.2.map Prod.snd)) b.2).vars
    let p : Literal Nat := (b.1,b.2.rhs)
    let g := (s,bucket (normalized q.2,s))
    have chosen : (s,p) ∈ normalized q.2 := List.mem_map_of_mem hb
    have inGroup : g ∈ groups q.2 := group_of_tag chosen
    have pin : (b.1,value a s ^^ b.2.rhs) ∈ requests a (groups q.2) :=
      List.mem_flatMap.mpr ⟨g,inGroup,List.mem_map_of_mem (bucket_exact.mpr chosen)⟩
    exact (known _ pin).trans (normalized_read hb a)

private theorem trials_exact {gs : List Group} {g : Group} {b : Bool} :
    (g,b) ∈ trials gs ↔ g ∈ gs := by
  simp only [trials,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨h,hh,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ <;> exact hh
  · intro h
    cases b
    · exact ⟨g,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨g,h,Or.inr ⟨rfl,rfl⟩⟩

private theorem trial_breaks {t : Trial} {a : Nat → Bool} :
    Literal.eval (value a) (literal t) = false ↔ value a t.1.1 = t.2 := by
  change (value a t.1.1 == !t.2) = false ↔ value a t.1.1 = t.2
  generalize value a t.1.1 = b
  generalize t.2 = wanted
  cases b <;> cases wanted <;> decide +kernel

private theorem feasible_of_subset {f : CNF Nat} {ls rs : Clause Nat} (subset : ls ⊆ rs)
    (good : UnitConsequences.Feasible f rs) : UnitConsequences.Feasible f ls := by
  obtain ⟨u,model,known⟩ := good
  exact ⟨u,model,fun l hl => known l (subset hl)⟩

private theorem width_of_fit {f : CNF Nat} (fit : fits f = true) : ∀ r ∈ f,r.length ≤ 2 :=
  fun r hr => of_decide_eq_true (List.all_eq_true.mp fit r hr)

theorem clauses_exact {f : CNF Nat} {bs : Bindings} (width : ∀ r ∈ f,r.length ≤ 2)
    (sat : f.Satisfiable) (a : Nat → Bool) :
    (clauses (GuardImplicationTable.build f,trials (groups bs))).eval (value a) = true ↔
      UnitConsequences.Feasible f (requests a (groups bs)) := by
  classical
  let o := GuardImplicationTable.build f
  let gs := groups bs
  let tests := trials gs
  let request (g : Group) : Trial := (g,value a g.1)
  have selected {g : Group} (hg : g ∈ gs) : request g ∈ tests := trials_exact.mpr hg
  have restrict {g : Group} (hg : g ∈ gs) :
      pins (request g) ⊆ requests a gs :=
    fun p hp => List.mem_flatMap.mpr ⟨g,hg,hp⟩
  constructor
  · intro good
    have individual (g : Group) (hg : g ∈ gs) : UnitConsequences.Feasible f (pins (request g)) := by
      by_contra dead
      have fails : refusal (o,request g) = true := (UnitConsequences.rejects_exact width _).mpr dead
      have used : [literal (request g)] ∈ units (o,tests) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨selected hg,fails⟩)
      have hit := (CNF.eval_eq_true_iff ..).mp good _ (List.mem_append_left _ used)
      have off : Literal.eval (value a) (literal (request g)) = false := trial_breaks.mpr rfl
      simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,off,Bool.false_eq_true] at hit
    exact group_extension width sat gs (fun g => pins (request g)) (by
      intro g hg h hh
      by_cases equal : g.1 = h.1
      · have same := group_key_unique hg hh equal
        subst h
        exact feasible_of_subset (fun _ inBoth => (List.mem_append.mp inBoth).elim id id) (individual g hg)
      · by_contra dead
        have fails : deniesPair ((o,request g),request h) = true :=
          Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr equal,(UnitConsequences.rejects_exact width _).mpr dead⟩
        have clause : [literal (request g),literal (request h)] ∈ fromTrial ((o,tests),request g) :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨selected hh,fails⟩)
        have used : [literal (request g),literal (request h)] ∈ pairs (o,tests) :=
          List.mem_flatMap.mpr ⟨request g,selected hg,clause⟩
        have hit := (CNF.eval_eq_true_iff ..).mp good _ (List.mem_append_right _ used)
        have offG : Literal.eval (value a) (literal (request g)) = false := trial_breaks.mpr rfl
        have offH : Literal.eval (value a) (literal (request h)) = false := trial_breaks.mpr rfl
        simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,offG,offH,Bool.false_eq_true] at hit)
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    apply Bool.eq_true_of_not_eq_false
    intro missed
    rcases List.mem_append.mp hc with single | pair
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp single
      obtain ⟨candidate,failed⟩ := List.mem_filter.mp ht
      have equal : value a t.1.1 = t.2 :=
        trial_breaks.mp (by simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] using missed)
      have pinSame : t = request t.1 := Prod.ext rfl equal.symm
      rw [pinSame] at failed candidate
      exact (UnitConsequences.rejects_exact width _).mp failed
        (feasible_of_subset (restrict (trials_exact.mp candidate)) model)
    · obtain ⟨p,hp,other⟩ := List.mem_flatMap.mp pair
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp other
      obtain ⟨candidate,failed⟩ := List.mem_filter.mp ht
      have invalid : Literal.eval (value a) (literal p) = false ∧
          Literal.eval (value a) (literal t) = false := by
        simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff] using missed
      have sameP : p = request p.1 := Prod.ext rfl (trial_breaks.mp invalid.1).symm
      have sameT : t = request t.1 := Prod.ext rfl (trial_breaks.mp invalid.2).symm
      have no : UnitConsequences.rejects (o,pins p ++ pins t) = true := (Bool.and_eq_true_iff.mp failed).2
      rw [sameP,sameT] at no
      have selectedPair : pins (request p.1) ++ pins (request t.1) ⊆ requests a gs := by
        intro l found
        rcases List.mem_append.mp found with inP | inT
        · exact restrict (trials_exact.mp hp) inP
        · exact restrict (trials_exact.mp candidate) inT
      exact (UnitConsequences.rejects_exact width _).mp no (feasible_of_subset selectedPair model)

theorem project_exact {q : Request} {m : CNF Signal} (done : project q = some m) (a : Nat → Bool) :
    m.eval (value a) = true ↔ Boundary q a := by
  unfold project at done
  split at done
  · rename_i fit
    cases done
    let o := GuardImplicationTable.build q.1
    let gs := groups q.2
    have h := GuardImplicationTable.conflict_exact (width_of_fit fit)
    change (finish (o,trials gs)).eval (value a) = true ↔ _
    by_cases dead : o.1 = true
    · have blocked : ¬ q.1.Satisfiable := h.mp dead
      simp only [finish,ite_eq_left dead,CNF.eval_cons,Clause.eval_nil,Bool.false_and,Bool.false_eq_true,false_iff]
      exact fun ⟨u,model,_⟩ => blocked ⟨u,model⟩
    · have sat : q.1.Satisfiable := Classical.not_not.mp (fun fail => dead (h.mpr fail))
      simp only [finish,ite_eq_right dead]
      exact (clauses_exact (width_of_fit fit) sat a).trans (boundary_requests q a).symm
  · cases done

theorem project_size {q : Request} {m : CNF Signal} (done : project q = some m) :
    m.length ≤ 1 + 2*(groups q.2).length + 4*(groups q.2).length^2 := by
  unfold project at done
  split at done
  · cases done
    have count (gs : List Group) : (trials gs).length = 2*gs.length := by
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        simp only [trials,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
        change 2 + (trials gs).length = 2 * (gs.length+1)
        omega
    let q' : Job := (GuardImplicationTable.build q.1,trials (groups q.2))
    change (finish q').length ≤ _
    unfold finish
    split
    · simp only [List.length_cons,List.length_nil]
      omega
    · have singles : (units q').length ≤ q'.2.length := by
        simp only [units,List.length_map]
        exact List.length_filter_le ..
      have perSingle (t : Trial) : (fromTrial (q',t)).length ≤ q'.2.length := by
        simp only [fromTrial,List.length_map]
        exact List.length_filter_le ..
      have cross : (pairs q').length ≤ q'.2.length * q'.2.length :=
        List.length_flatMap_le (fun t _ => perSingle t)
      have total := Nat.add_le_add singles cross
      change (units q' ++ pairs q').length ≤ _
      rw [List.length_append]
      exact total.trans (by simp [q',count,pow_two,Nat.mul_left_comm,Nat.mul_comm]; omega)
  · cases done

end CanonicalResidual.AffineSignalProjection
