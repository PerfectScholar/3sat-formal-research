import ResidualPositiveWitnessProjection

/-! Contract recognized witness stars with their negative-owner table. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars

open Cslib.Logic.PL
open PhaseJoin.Cofactor

set_option maxHeartbeats 1500000

abbrev Frame := Trim.Query
abbrev Link := Nat × Literal Nat

def ends (ns : Names) (r : Clause Nat) : Literal Nat × Literal Nat :=
  let a := r.headD (0,false)
  let b := r.getD 1 (0,false)
  if ns.contains a.1 then (a,b) else (b,a)

def center (ns : Names) (r : Clause Nat) : Bool :=
  !r.isEmpty && r.all (fun l => l.2 && ns.contains l.1)

def relay (ns : Names) (r : Clause Nat) : Bool :=
  let p := ends ns r
  (r.length == 2) && !p.1.2 && ns.contains p.1.1 && !ns.contains p.2.1

def linkOf (ns : Names) (r : Clause Nat) : Link :=
  let p := ends ns r
  (p.1.1,p.2)

def ready (f : Frame) : Bool :=
  f.1.all fun r => !touches f.2 r || center f.2 r || relay f.2 r

def table (f : Frame) : List Link :=
  (f.1.filter (relay f.2)).map (linkOf f.2)

def read (ls : List Link) (v : Nat) : Literal Nat :=
  ((ls.find? (fun d => d.1 == v)).getD (0,(0,false))).2

def emit (ls : List Link) (r : Clause Nat) : Clause Nat :=
  (r.map (fun l => read ls l.1)).dedup

def direct (f : Frame) : CNF Nat :=
  let ls := table f
  outsideRows f.1 f.2 ++ (f.1.filter (center f.2)).map (emit ls)

def select (f : CNF Nat) : CNF Nat :=
  let p : Frame := (f,targets f)
  if ready p then direct p else PositiveWitness.project f

abbrev External (ns : Names) (r : Clause Nat) : Prop := ∀ l ∈ r,l.1 ∉ ns

theorem center_iff {ns : Names} {r : Clause Nat} :
    center ns r = true ↔ r ≠ [] ∧ ∀ l ∈ r,l.2 = true ∧ l.1 ∈ ns := by
  simp [center,List.all_eq_true]

private theorem ends_permutation {ns : Names} {r : Clause Nat} (length : r.length = 2) :
    r.Perm [(ends ns r).1,(ends ns r).2] := by
  rcases r with _ | ⟨a,_ | ⟨b,more⟩⟩
  · simp at length
  · simp at length
  · have nil : more = [] := List.length_eq_zero_iff.mp (by simpa using length)
    subst more
    by_cases chosen : a.1 ∈ ns
    · simp [ends,chosen]
    · simpa [ends,chosen] using List.Perm.swap b a ([] : Clause Nat)

theorem relay_read {ns : Names} {r : Clause Nat} (ok : relay ns r = true) :
    r.Perm [((linkOf ns r).1,false),(linkOf ns r).2] ∧
      (linkOf ns r).1 ∈ ns ∧ (linkOf ns r).2.1 ∉ ns := by
  have parts : r.length = 2 ∧ (ends ns r).1.2 = false ∧ (ends ns r).1.1 ∈ ns ∧
      (ends ns r).2.1 ∉ ns := by simpa [relay,Bool.and_eq_true,and_assoc] using ok
  obtain ⟨size,bit,inside,outside⟩ := parts
  have first : (ends ns r).1 = ((ends ns r).1.1,false) := Prod.ext rfl bit
  exact ⟨by rw [linkOf,← first]; exact ends_permutation size,inside,outside⟩

theorem relay_iff {ns : Names} {r : Clause Nat} :
    relay ns r = true ↔ ∃ v l,r.Perm [(v,false),l] ∧ v ∈ ns ∧ l.1 ∉ ns := by
  refine ⟨fun ok => ⟨(linkOf ns r).1,(linkOf ns r).2,relay_read ok⟩,?_⟩
  rintro ⟨v,l,ordered,inside,outside⟩
  have count : r.length = 2 := ordered.length_eq
  rcases r with _ | ⟨a,_ | ⟨b,more⟩⟩
  · simp at count
  · simp at count
  · have nil : more = [] := List.length_eq_zero_iff.mp (by simpa using count)
    subst more
    have atMarker := ordered.mem_iff.mpr (List.mem_cons_self : (v,false) ∈ [(v,false),l])
    have atExterior := ordered.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self : l ∈ [l]))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atMarker atExterior
    have different : l ≠ (v,false) := fun h =>
      let nameEq : l.1 = v := congrArg Prod.fst h
      outside (nameEq.symm ▸ inside)
    rcases atMarker with first | second
    · subst a
      have eq := atExterior.resolve_left different
      subst b
      simp [relay,ends,inside,outside]
    · subst b
      have eq := atExterior.resolve_right different
      subst a
      simp [relay,ends,inside,outside]

theorem ready_iff {f : Frame} : ready f = true ↔
    ∀ r ∈ f.1, External f.2 r ∨ center f.2 r = true ∨ relay f.2 r = true := by
  have exterior (r : Clause Nat) : (!touches f.2 r) = true ↔ External f.2 r := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact ⟨fun no l used active => no ((touches_iff ..).mpr ⟨l,used,active⟩),
      fun no yes => let ⟨l,used,active⟩ := (touches_iff ..).mp yes; no l used active⟩
  simp only [ready,List.all_eq_true,Bool.or_eq_true,exterior,or_assoc]

private theorem read_known {f : CNF Nat} {ns : Names}
    (scope : ns ⊆ inside f) {r : Clause Nat} (used : r ∈ f) (link : relay ns r = true) :
    read (table (f,ns)) (linkOf ns r).1 = (linkOf ns r).2 := by
  let d := linkOf ns r
  let ls := table (f,ns)
  have dIn : d ∈ ls := List.mem_map_of_mem (List.mem_filter.mpr ⟨used,link⟩)
  have picked : ∃ a,ls.find? (fun item => item.1 == d.1) = some a := by
    cases test : ls.find? (fun item => item.1 == d.1) with
    | none =>
      have miss := List.find?_eq_none.mp test _ dIn
      exact (miss (beq_self_eq_true _)).elim
    | some found => exact ⟨found,rfl⟩
  obtain ⟨a,found⟩ := picked
  have eq := beq_iff_eq.mp (List.find?_some (p := fun item : Link => item.1 == d.1) found)
  obtain ⟨s,hs,fromS⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  obtain ⟨hs',marked⟩ := List.mem_filter.mp hs
  have ownR := relay_read link
  have ownS := relay_read marked
  have rHas : (d.1,false) ∈ r := ownR.1.mem_iff.mpr List.mem_cons_self
  have sHas : ((linkOf ns s).1,false) ∈ s := ownS.1.mem_iff.mpr List.mem_cons_self
  have nameEq : (linkOf ns s).1 = d.1 := (congrArg Prod.fst fromS).trans eq
  have same := occurrence_unique (inside_eligible (scope ownR.2.1) false) used hs' rHas (nameEq ▸ sHas)
  have valueEq : a = d := by rw [← fromS,← same]
  change (Option.getD (ls.find? (fun item => item.1 == d.1)) (0,(0,false))).2 = d.2
  rw [found,valueEq]
  rfl

private theorem has_relay {f : CNF Nat} {ns : Names} (scope : ns ⊆ inside f)
    (passes : ready (f,ns) = true) {v : Nat} (selected : v ∈ ns) :
    ∃ r ∈ f,relay ns r = true ∧ (linkOf ns r).1 = v := by
  have one := inside_eligible (scope selected) false
  let rows := f.filter (fun r => r.contains (v,false))
  have count : rows.length = 1 := one
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil rows (fun nil => by simp [nil] at count)
  obtain ⟨present,contains⟩ := List.mem_filter.mp used
  have onR := List.contains_iff_mem.mp contains
  rcases ready_iff.mp passes r present with outside | positive | link
  · exact (outside (v,false) onR selected).elim
  · exact (Bool.false_ne_true ((center_iff.mp positive).2 (v,false) onR).1).elim
  · have ⟨reordered,_,outside⟩ := relay_read link
    rcases List.mem_cons.mp (reordered.mem_iff.mp onR) with first | second
    · exact ⟨r,present,link,(congrArg Prod.fst first).symm⟩
    · have eq : v = (linkOf ns r).2.1 := congrArg Prod.fst (List.mem_singleton.mp second)
      exact (outside (eq ▸ selected)).elim

theorem relay_table_length {f : CNF Nat} {ns : Names} (scope : ns ⊆ inside f)
    (passes : ready (f,ns) = true) (once : f.Nodup) (unique : ns.Nodup) :
    (table (f,ns)).length = ns.length := by
  let keys : Names := (table (f,ns)).map Prod.fst
  have appears {v : Nat} : v ∈ keys ↔ v ∈ ns := by
    change v ∈ ((f.filter (relay ns)).map (linkOf ns)).map Prod.fst ↔ _
    rw [List.map_map,List.mem_map]
    constructor
    · rintro ⟨r,used,rfl⟩
      exact (relay_read (List.mem_filter.mp used).2).2.1
    · intro valid
      obtain ⟨r,hr,link,eq⟩ := has_relay scope passes valid
      exact ⟨r,List.mem_filter.mpr ⟨hr,link⟩,eq⟩
  have noDuplicates : keys.Nodup := by
    change (((f.filter (relay ns)).map (linkOf ns)).map Prod.fst).Nodup
    rw [List.map_map]
    apply (once.filter _).map_on
    intro r hr s hs same
    obtain ⟨used,relayR⟩ := List.mem_filter.mp hr
    obtain ⟨also,relayS⟩ := List.mem_filter.mp hs
    have linkR := relay_read relayR
    have linkS := relay_read relayS
    have markR : ((linkOf ns r).1,false) ∈ r := linkR.1.mem_iff.mpr List.mem_cons_self
    have markS : ((linkOf ns s).1,false) ∈ s := linkS.1.mem_iff.mpr List.mem_cons_self
    have names : (linkOf ns r).1 = (linkOf ns s).1 := same
    exact occurrence_unique (inside_eligible (scope linkR.2.1) false) used also markR (names.symm ▸ markS)
  have perm := (List.perm_ext_iff_of_nodup noDuplicates unique).mpr (fun _ => appears)
  exact (List.length_map _).symm.trans perm.length_eq

theorem direct_row_count {f : CNF Nat} {ns : Names} (passes : ready (f,ns) = true) :
    (direct (f,ns)).length + (table (f,ns)).length = f.length := by
  have partition : ((outsideRows f ns).length + (f.filter (center ns)).length) +
      (f.filter (relay ns)).length = f.length := by
    induction f with
    | nil => rfl
    | cons r rest ih =>
      have tail : ready (rest,ns) = true := ready_iff.mpr (fun q used =>
        ready_iff.mp passes q (List.mem_cons_of_mem _ used))
      have counts := ih tail
      have visible {l : Literal Nat} (hl : l ∈ r) (hidden : l.1 ∈ ns) : touches ns r = true :=
        (touches_iff ..).mpr ⟨l,hl,hidden⟩
      rcases ready_iff.mp passes r List.mem_cons_self with away | middle | link
      · have exterior : touches ns r = false := Bool.eq_false_iff.mpr (fun hit => by
          obtain ⟨l,hl,inside⟩ := (touches_iff ..).mp hit
          exact away l hl inside)
        have notCenter : center ns r = false := Bool.eq_false_iff.mpr (fun ok => by
          obtain ⟨nil,inside⟩ := center_iff.mp ok
          obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nil
          exact away l hl (inside l hl).2)
        have notRelay : relay ns r = false := Bool.eq_false_iff.mpr (fun ok => by
          obtain ⟨form,inside,_⟩ := relay_read ok
          exact away _ (form.mem_iff.mpr List.mem_cons_self) inside)
        simp only [outsideRows,List.filter_cons,exterior,Bool.not_false,ite_true,notCenter,notRelay,
          Bool.false_eq_true,ite_false,List.length_cons] at counts ⊢
        omega
      · obtain ⟨nil,each⟩ := center_iff.mp middle
        obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nil
        have touchesRow := visible hl (each l hl).2
        have notRelay : relay ns r = false := Bool.eq_false_iff.mpr (fun ok => by
          obtain ⟨form,_,_⟩ := relay_read ok
          exact Bool.false_ne_true (each ((linkOf ns r).1,false) (form.mem_iff.mpr List.mem_cons_self)).1)
        simp only [outsideRows,List.filter_cons,touchesRow,Bool.not_true,Bool.false_eq_true,ite_false,
          middle,ite_true,notRelay,List.length_cons] at counts ⊢
        omega
      · obtain ⟨form,inside,_⟩ := relay_read link
        have marker : ((linkOf ns r).1,false) ∈ r := form.mem_iff.mpr List.mem_cons_self
        have touchesRow := visible marker inside
        have notCenter : center ns r = false := Bool.eq_false_iff.mpr (fun ok =>
          Bool.false_ne_true ((center_iff.mp ok).2 _ marker).1)
        simp only [outsideRows,List.filter_cons,touchesRow,Bool.not_true,Bool.false_eq_true,ite_false,
          notCenter,link,ite_true,List.length_cons] at counts ⊢
        omega
  simpa only [direct,table,List.length_append,List.length_map] using partition

theorem direct_saves_one_row_per_marked {f : CNF Nat} {ns : Names} (scope : ns ⊆ inside f)
    (passes : ready (f,ns) = true) (once : f.Nodup) (unique : ns.Nodup) :
    (direct (f,ns)).length + ns.length = f.length := by
  rw [← relay_table_length scope passes once unique]
  exact direct_row_count passes

private theorem emit_exact (ls : List Link) (r : Clause Nat) (a : Nat → Bool) :
    (emit ls r).eval a = true ↔
      ∃ l ∈ r,a (read ls l.1).1 = (read ls l.1).2 := by
  simp [emit,Clause.eval_eq_true_iff]

theorem direct_exact {f : CNF Nat} {ns : Names} (scope : ns ⊆ inside f)
    (passes : ready (f,ns) = true) (a : Nat → Bool) :
    (direct (f,ns)).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ f.eval b = true := by
  let ls := table (f,ns)
  constructor
  · intro projected
    let b (v : Nat) := if ns.contains v then a (read ls v).1 == (read ls v).2 else a v
    have keep (v : Nat) (off : v ∉ ns) : b v = a v := by simp [b,off]
    have on (v : Nat) (active : v ∈ ns) : b v = (a (read ls v).1 == (read ls v).2) := by simp [b,active]
    refine ⟨b,keep,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    rcases ready_iff.mp passes r used with outside | positive | negative
    · have header := (CNF.eval_eq_true_iff ..).mp projected r
        (List.mem_append_left _ (mem_outside.mpr ⟨used,outside⟩))
      obtain ⟨l,inside,goal⟩ := (Clause.eval_eq_true_iff ..).mp header
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inside,(keep _ (outside l inside)).trans goal⟩
    · have row := (CNF.eval_eq_true_iff ..).mp projected (emit ls r)
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,positive⟩)))
      obtain ⟨l,hl,goal⟩ := (emit_exact ls r a).mp row
      have ⟨bit,inside⟩ := (center_iff.mp positive).2 l hl
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(on _ inside).trans ((beq_iff_eq.mpr goal).trans bit.symm)⟩
    · have ⟨asRelay,inside,outside⟩ := relay_read negative
      let d := linkOf ns r
      have equals : read ls d.1 = d.2 := read_known scope used negative
      by_cases good : a d.2.1 = d.2.2
      · exact (Clause.eval_eq_true_iff ..).mpr
          ⟨d.2,asRelay.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self),(keep _ outside).trans good⟩
      · have turnsOff : b d.1 = false := by rw [on _ inside,equals]; simp [good]
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(d.1,false),asRelay.mem_iff.mpr List.mem_cons_self,turnsOff⟩
  · rintro ⟨b,agree,model⟩
    refine (CNF.eval_eq_true_iff ..).mpr ?_
    intro row present
    rcases List.mem_append.mp present with unchanged | reduced
    · obtain ⟨used,off⟩ := mem_outside.mp unchanged
      obtain ⟨l,hl,goal⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model row used)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agree _ (off l hl)).symm.trans goal⟩
    · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp reduced
      obtain ⟨used,positive⟩ := List.mem_filter.mp seen
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
      have ⟨bit,inside⟩ := (center_iff.mp positive).2 l hl
      obtain ⟨q,hq,link,name⟩ := has_relay scope passes inside
      have ⟨paired,_,outside⟩ := relay_read link
      let d := linkOf ns q
      have got : read ls d.1 = d.2 := read_known scope hq link
      have valueTrue : b d.1 = true := name.symm ▸ truth.trans bit
      obtain ⟨k,hk,hvalue⟩ :=
        (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model q hq)
      have readExterior : b d.2.1 = d.2.2 := by
        rcases List.mem_cons.mp (paired.mem_iff.mp hk) with marker | assigned
        · have off : b (linkOf ns q).1 = false := by simpa only [marker] using hvalue
          exact (Bool.false_ne_true (off.symm.trans valueTrue)).elim
        · have asExterior := List.mem_singleton.mp assigned
          change b (linkOf ns q).2.1 = (linkOf ns q).2.2
          simpa only [asExterior] using hvalue
      apply (emit_exact ls r a).mpr
      refine ⟨l,hl,?_⟩
      rw [← name,got]
      exact (agree _ outside).symm.trans readExterior

theorem select_eval (f : CNF Nat) (a : Nat → Bool) : (select f).eval a = (PositiveWitness.project f).eval a := by
  by_cases passes : ready (f,targets f) = true
  · rw [select,ite_eq_left passes]
    exact Bool.eq_iff_iff.mpr
      ((direct_exact (fun _ selected => (target_exact.mp selected).1) passes a).trans (project_exact f a).symm)
  · rw [select,ite_eq_right passes]

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars
