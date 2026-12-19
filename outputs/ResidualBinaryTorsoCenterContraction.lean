import ResidualBinaryTorsoPairedCentersNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterContraction

open Cslib.Logic.PL

def touches (p : Pins) (r : Clause Nat) : Bool := r.any fun l => l.1 == p.1 || l.1 == p.2

def hit (p : Pins) (b : Bits) (r : Clause Nat) : Bool := r.contains (p.1,b.1) || r.contains (p.2,b.2)

def dropped (p : Pins) (r : Clause Nat) : Bool := hit p (false,true) r && hit p (true,false) r

def accepted (p : Pins) (r : Clause Nat) : Bool := !touches p r || dropped p r

def step (p : Pins) (saved : Option (CNF Nat)) (r : Clause Nat) : Option (CNF Nat) :=
  match saved with
  | none => none
  | some acc => if touches p r then (if dropped p r then some acc else none) else some (r :: acc)

def strip (q : Query) : Option (CNF Nat) := (q.1.foldl (step q.2) (some [])).map List.reverse

private theorem stopped (p : Pins) (f : CNF Nat) : f.foldl (step p) none = none := by
  induction f with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem scan_exact (p : Pins) (f taken : CNF Nat) :
    (f.foldl (step p) (some taken)).map List.reverse =
      if f.all (accepted p) then some (taken.reverse ++ f.filter (fun r => !touches p r)) else none := by
  induction f generalizing taken with
  | nil => simp
  | cons r f ih =>
    rw [List.foldl_cons]
    cases on : touches p r
    · simpa [step,accepted,on,List.reverse_cons,List.append_assoc] using ih (r :: taken)
    · cases ok : dropped p r
      · simp [step,on,ok,accepted,stopped]
      · simpa [step,accepted,on,ok] using ih taken

theorem strip_eq (q : Query) : strip q =
    if q.1.all (accepted q.2) then some (q.1.filter (fun r => !touches q.2 r)) else none := by
  simpa [strip] using scan_exact q.2 q.1 []

theorem strip_some {q : Query} {f : CNF Nat} : strip q = some f ↔
    (∀ r ∈ q.1, accepted q.2 r = true) ∧ q.1.filter (fun r => !touches q.2 r) = f := by
  rw [strip_eq]
  split <;> simp_all [List.all_eq_true]

theorem untouched {p : Pins} {r : Clause Nat} (h : touches p r = false) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ≠ p.1 ∧ l.1 ≠ p.2 := by
  have no (near : l.1 = p.1 ∨ l.1 = p.2) : False := by
    have yes : touches p r = true := List.any_eq_true.mpr ⟨l,hl,by simpa [Bool.or_eq_true] using near⟩
    exact Bool.noConfusion (h.symm.trans yes)
  exact ⟨fun x => no (.inl x),fun y => no (.inr y)⟩

private theorem filter_keeps {p : Pins} {r : Clause Nat} (away : ∀ l ∈ r, l.1 ≠ p.1 ∧ l.1 ≠ p.2) :
    touches p r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,hl,near⟩ := List.any_eq_true.mp h
  simp [(away l hl).1,(away l hl).2] at near

theorem hit_eval {p : Pins} {b : Bits} {r : Clause Nat} {a : Nat → Bool}
    (x : a p.1 = b.1) (y : a p.2 = b.2) (h : hit p b r = true) : r.eval a = true := by
  have found : (p.1,b.1) ∈ r ∨ (p.2,b.2) ∈ r := by simpa [hit,Bool.or_eq_true] using h
  apply (Clause.eval_eq_true_iff ..).mpr
  exact found.elim (fun hx => ⟨(p.1,b.1),hx,x⟩) (fun hy => ⟨(p.2,b.2),hy,y⟩)

private theorem strip_unchanged_lit {p : Pins} {r : Clause Nat} (off : touches p r = false) (b : Bits)
    (a : Nat → Bool) :
    r.eval (fun v => if v = p.1 then b.1 else if v = p.2 then b.2 else a v) = true ↔ r.eval a = true := by
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l,hl,good⟩ <;>
    exact ⟨l,hl,by simpa only [(untouched off hl).1,(untouched off hl).2,ite_false] using good⟩

theorem strip_admits {q : Query} {f : CNF Nat} (sep : q.2.1 ≠ q.2.2) (h : strip q = some f)
    (b : Bits) (different : b.1 ≠ b.2) : admits q b ↔ f.Satisfiable := by
  obtain ⟨ok,rfl⟩ := strip_some.mp h
  constructor
  · rintro ⟨a,yes,_,_⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1⟩
  · rintro ⟨a,yes⟩
    let m (v : Nat) := if v = q.2.1 then b.1 else if v = q.2.2 then b.2 else a v
    have x : m q.2.1 = b.1 := by simp [m]
    have y : m q.2.2 = b.2 := by simp [m,Ne.symm sep]
    refine ⟨m,(CNF.eval_eq_true_iff ..).mpr ?_,x,y⟩
    intro r hr
    cases on : touches q.2 r
    · exact (strip_unchanged_lit on b a).mpr
        ((CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mpr ⟨hr,by simp [on]⟩))
    · have both : hit q.2 (false,true) r = true ∧ hit q.2 (true,false) r = true :=
        Bool.and_eq_true_iff.mp (by simpa [accepted,on,dropped] using ok r hr)
      obtain ⟨u,v⟩ := b
      cases u <;> cases v
      · exact (different rfl).elim
      · exact hit_eval x y both.1
      · exact hit_eval x y both.2
      · exact (different rfl).elim

def link (p : Pins) (v : Nat) : Clause Nat := [(v,true),(p.1,true),(p.2,true)]

def certificate (p g : Pins) : CNF Nat := Guards.screen g true ++
  [link p g.1,Symmetric.flipped (link p g.1),link p g.2,Symmetric.flipped (link p g.2)]

def witnessed (q : Query) (g : Pins) : Bool := (certificate q.2 g).all q.1.contains

def guess (r : Clause Nat) : Pins := ((r.getD 0 (0,false)).1,(r.getD 1 (0,false)).1)

def hasGuard (q : Query) : Bool := q.1.any fun r => witnessed q (guess r)

private theorem equal_forces {p : Pins} (v : Nat) (a : Nat → Bool) (same : a p.1 = a p.2)
    (yes : (link p v).eval a = true) (no : (Symmetric.flipped (link p v)).eval a = true) :
    a v = !a p.1 := by
  rw [Symmetric.flipped_eval] at no
  simp only [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,same] at yes no
  rw [same]
  cases w : a p.2
  · simpa [w] using yes
  · simpa [w] using no

theorem witness_excludes_equal {q : Query} {g : Pins} {b : Bits} (h : witnessed q g = true)
    (same : b.1 = b.2) : ¬ admits q b := by
  rintro ⟨a,model,x,y⟩
  have rows : certificate q.2 g ⊆ q.1 := fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)
  have screen : (Guards.screen g true).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (rows (List.mem_append_left _ hr))
  have get (r : Clause Nat) (hr : r ∈ [link q.2 g.1,Symmetric.flipped (link q.2 g.1),
      link q.2 g.2,Symmetric.flipped (link q.2 g.2)]) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp model r (rows (List.mem_append_right _ hr))
  have hEq := x.trans (same.trans y.symm)
  have u := equal_forces g.1 a hEq (get _ (by simp)) (get _ (by simp))
  have v := equal_forces g.2 a hEq (get _ (by simp)) (get _ (by simp))
  have bad := (Guards.screen_exact ..).mp screen
  rw [u,v] at bad
  cases w : a q.2.1 <;> simp [w] at bad

theorem guard_excludes_equal {q : Query} {b : Bits} (h : hasGuard q = true) (same : b.1 = b.2) : ¬ admits q b := by
  obtain ⟨r,_,found⟩ := List.any_eq_true.mp h
  exact witness_excludes_equal found same

def prepare (q : Query) : Option (CNF Nat) :=
  if q.2.1 == q.2.2 then none else
    match strip q with
    | none => none
    | some f => if hasGuard q then some f else none

theorem prepare_some {q : Query} {f : CNF Nat} : prepare q = some f ↔
    q.2.1 ≠ q.2.2 ∧ strip q = some f ∧ hasGuard q = true := by
  by_cases same : q.2.1 = q.2.2
  · simp [prepare,same]
  · cases h : strip q with
    | none => simp [prepare,same,h]
    | some r => cases hg : hasGuard q <;> simp [prepare,same,h,hg]

theorem prepare_admits {q : Query} {f : CNF Nat} (h : prepare q = some f) (b : Bits) :
    admits q b ↔ b.1 ≠ b.2 ∧ f.Satisfiable := by
  obtain ⟨sep,found,guard⟩ := prepare_some.mp h
  by_cases same : b.1 = b.2
  · simp [same,guard_excludes_equal guard same]
  · simpa [same] using strip_admits sep found b same

theorem prepare_sat {q : Query} {f : CNF Nat} (h : prepare q = some f) : q.1.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    exact ((prepare_admits h (a q.2.1,a q.2.2)).mp ⟨a,ok,rfl,rfl⟩).2
  · intro yes
    obtain ⟨a,ok,_,_⟩ := (prepare_admits h (false,true)).mpr ⟨Bool.noConfusion,yes⟩
    exact ⟨a,ok⟩

def profile (q : Query) : Option Profile := (prepare q).map fun f =>
  let ans := Articulation.Contraction.Sweep.solve f
  ((some false,ans),(ans,some false))

theorem profile_exact {q : Query} {p : Profile} (h : profile q = some p) (b : Bits) {a : Bool}
    (hit : valueAt b p = some a) : a = true ↔ admits q b := by
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [prepare_admits found]
  obtain ⟨x,y⟩ := b
  cases x <;> cases y
  · have no : false = a := Option.some.inj hit
    simp [← no]
  · exact (Articulation.Contraction.Sweep.solve_exact hit).trans (by simp)
  · exact (Articulation.Contraction.Sweep.solve_exact hit).trans (by simp)
  · have no : false = a := Option.some.inj hit
    simp [← no]

def choose (f : CNF Nat) (saved : Option (CNF Nat)) (pins : Pins) : Option (CNF Nat) :=
  saved.orElse (fun _ => prepare (f,pins))

def plan (f : CNF Nat) : Option (CNF Nat) := (candidates f).foldl (choose f) none

theorem plan_first (f : CNF Nat) : plan f = (candidates f).findSome? (fun p => prepare (f,p)) := by
  have stable (ps : List Pins) (r : CNF Nat) : ps.foldl (choose f) (some r) = some r := by
    induction ps with
    | nil => rfl
    | cons p ps ih => exact ih
  have scan (ps : List Pins) : ps.foldl (choose f) none = ps.findSome? (fun p => prepare (f,p)) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,List.findSome?_cons,choose,Option.orElse_none]
      cases h : prepare (f,p)
      · exact ih
      · exact stable _ _
  exact scan _

theorem plan_has_body {f : CNF Nat} {p : Pins} {body : CNF Nat} (inList : p ∈ candidates f)
    (h : prepare (f,p) = some body) : ∃ r, plan f = some r := by
  cases found : plan f with
  | some a => exact ⟨a,rfl⟩
  | none =>
    rw [plan_first] at found
    have absent := List.findSome?_eq_none_iff.mp found p inList
    rw [h] at absent
    contradiction

def solve (f : CNF Nat) : Option Bool := (plan f).bind Articulation.Contraction.Sweep.solve

theorem solve_exact {f : CNF Nat} {a : Bool} (h : solve f = some a) : a = true ↔ f.Satisfiable := by
  cases found : plan f with
  | none => simp [solve,found] at h
  | some body =>
    obtain ⟨p,_,done⟩ := List.exists_of_findSome?_eq_some ((plan_first f).symm.trans found)
    exact (Articulation.Contraction.Sweep.solve_exact (by simpa [solve,found] using h)).trans (prepare_sat done).symm

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterContraction
