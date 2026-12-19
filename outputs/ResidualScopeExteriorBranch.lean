import ResidualScopeExteriorMask

/-! Failed exterior assignments give an executable bounded branching rule for scopes. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL Cslib.BitString

def interiorWidth (cap : Nat) (s : List Nat) : Nat := if 2^s.length ≤ cap then s.length else 0

def interior (cap : Nat) (s : List Nat) : List (List Nat) :=
  (enumList (interiorWidth cap s)).map (paint s)

theorem interior_count (cap : Nat) (s : List Nat) :
    (interior cap s).length = 2^(interiorWidth cap s) := by
  simp [interior]

theorem interior_exact {cap : Nat} {s : List Nat} (enough : 2^s.length ≤ cap) (x : Nat → Bool) :
    s.filter x ∈ interior cap s := by
  unfold interior
  refine List.mem_map.mpr ⟨s.map x,?_,paint_map s x⟩
  exact mem_enumList.mpr (by simp [interiorWidth,enough])

theorem interior_subset {cap : Nat} {s x : List Nat} (h : x ∈ interior cap s) : x ⊆ s := by
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp h
  exact paint_subset s bits

private theorem use_filter (s : List Nat) (x a : Nat → Bool) :
    blend s (s.filter x).contains a = blend s x a := by
  funext v
  by_cases h : v ∈ s
  · cases val : x v <;> simp [blend,List.mem_filter,h,val]
  · simp [blend,h]

def firstBad (cap : Nat) (f : CNF Nat) (probes : List (List Nat)) (s : List Nat) : Option (List Nat) :=
  let choices := interior cap s
  probes.find? (fun a => !(choices.any (passes f s a)))

theorem firstBad_fails {cap : Nat} {f : CNF Nat} {probes : List (List Nat)} {s a : List Nat}
    (enough : 2^s.length ≤ cap) (hit : firstBad cap f probes s = some a) : Fails f s a.contains := by
  have rejected := List.find?_some (p := fun a => !((interior cap s).any (passes f s a))) hit
  intro x
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have holds : passes f s a (s.filter x) = true := by
    unfold passes
    rwa [use_filter]
  have found := List.any_eq_true.mpr ⟨s.filter x,interior_exact enough x,holds⟩
  rw [found] at rejected
  contradiction

private theorem no_failure_probe {cap : Nat} {f : CNF Nat} {probes : List (List Nat)}
    {s a : List Nat} (returned : firstBad cap f probes s = none)
    (seen : a ∈ probes) (z : Fails f s a.contains) : False := by
  have allFalse : ((interior cap s).any (passes f s a)) = false := by
    apply Bool.eq_false_of_not_eq_true
    rintro yes
    obtain ⟨x,_,ok⟩ := List.any_eq_true.mp yes
    exact Bool.false_ne_true ((z x.contains).symm.trans ok)
  unfold firstBad at returned
  have bit : (!((interior cap s).any (passes f s a))) = true := by simp only [allFalse,Bool.not_false]
  exact (List.find?_eq_none.mp returned a seen) bit

private theorem no_failure_under_cover {cap : Nat} {f : CNF Nat} {probes : List (List Nat)}
    {s : List Nat} (enough : 2^s.length ≤ cap) (cover : Universal f s) :
    firstBad cap f probes s = none := by
  unfold firstBad
  apply List.find?_eq_none.mpr
  intro row _ rejected
  obtain ⟨a,yes⟩ := cover row.contains
  have bit : passes f s row (s.filter a) = true := by unfold passes; rwa [use_filter]
  have ok := List.any_eq_true.mpr ⟨s.filter a,interior_exact enough a,bit⟩
  change (!((interior cap s).any (passes f s row))) = true at rejected
  simp only [ok,Bool.not_true,Bool.false_eq_true] at rejected

theorem firstBad_none {f : CNF Nat} {s : List Nat} {d : Nat} (wide : WidthThree f)
    (small : s.length ≤ d) :
    firstBad (2^d) f (exteriorMasks (precision (footprint d)) f) s = none ↔ Universal f s := by
  classical
  constructor
  · intro none a
    by_contra! no
    have failure : Fails f s a := fun x => Bool.eq_false_of_not_eq_true (no x)
    obtain ⟨row,used,z⟩ := (mask_failure_iff wide small).mp ⟨a,failure⟩
    exact no_failure_probe none used z
  · exact no_failure_under_cover (Nat.pow_le_pow_right (by decide) small)

def badClause (f : CNF Nat) (s a x : List Nat) : Option (Clause Nat) :=
  f.find? (fun r => !(r.eval (blend s x.contains a.contains)))

def rowTrace (f : CNF Nat) (s a x : List Nat) : List Nat :=
  (outer s ((badClause f s a x).getD [])).map Prod.fst

def branchTrace (cap : Nat) (f : CNF Nat) (s a : List Nat) : List Nat :=
  (interior cap s).flatMap (rowTrace f s a)

private theorem rowTrace_origin {f : CNF Nat} {s a x : List Nat} {v : Nat}
    (present : v ∈ rowTrace f s a x) :
    ∃ r ∈ f, ∃ l ∈ outer s r, l.1 = v := by
  unfold rowTrace at present
  cases answer : badClause f s a x with
  | none => simp [answer,outer] at present
  | some r =>
    have seen := List.mem_of_find?_eq_some answer
    rw [answer] at present
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp present
    exact ⟨r,seen,l,used,rfl⟩

theorem branchTrace_live {cap : Nat} {f : CNF Nat} {s a : List Nat} :
    branchTrace cap f s a ⊆ f.distinctVars := by
  intro v seen
  obtain ⟨x,_,used⟩ := List.mem_flatMap.mp seen
  obtain ⟨r,hr,l,hl,rfl⟩ := rowTrace_origin used
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,(List.mem_filter.mp hl).1⟩)

theorem branchTrace_fresh {cap : Nat} {f : CNF Nat} {s a : List Nat} {v : Nat}
    (seen : v ∈ branchTrace cap f s a) : v ∉ s := by
  obtain ⟨x,_,used⟩ := List.mem_flatMap.mp seen
  obtain ⟨r,_,l,hl,rfl⟩ := rowTrace_origin used
  simpa using (List.mem_filter.mp hl).2

theorem branchTrace_count {cap : Nat} {f : CNF Nat} (wide : WidthThree f) (s a : List Nat) :
    (branchTrace cap f s a).length ≤ 3*(interior cap s).length := by
  have grows (choices : List (List Nat)) : (choices.flatMap (rowTrace f s a)).length ≤ 3*choices.length := by
    induction choices with
    | nil => simp
    | cons x tail ih =>
      have one : (rowTrace f s a x).length ≤ 3 := by
        unfold rowTrace
        rw [List.length_map]
        cases result : badClause f s a x with
        | none => simp [outer]
        | some r =>
          have hr := List.mem_of_find?_eq_some result
          exact (List.length_filter_le _ _).trans (wide r hr)
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact grows _

theorem branchTrace_locked {cap : Nat} {f : CNF Nat} {s a : List Nat}
    (enough : 2^s.length ≤ cap) (failed : Fails f s a.contains) :
    ∀ b : Nat → Bool, (∀ v ∈ branchTrace cap f s a, b v = a.contains v) → Fails f s b := by
  intro b agrees x
  let choice := s.filter x
  have in_ : choice ∈ interior cap s := interior_exact enough x
  have existsBad := false_clause (failed choice.contains)
  cases answer : badClause f s a choice with
  | none =>
    obtain ⟨r,used,rej⟩ := existsBad
    have no := List.find?_eq_none.mp answer r used
    exact (no (by simp [rej])).elim
  | some r =>
    have bad := List.find?_some (p := fun r => !(Clause.eval (blend s choice.contains a.contains) r)) answer
    have reject : r.eval (blend s choice.contains a.contains) = false := by simpa using bad
    have reflects : r.eval (blend s choice.contains b) = r.eval (blend s choice.contains a.contains) := by
      apply Clause.eval_congr
      intro l hl
      by_cases inside : l.1 ∈ s
      · simp [blend,inside]
      · have exterior : l ∈ outer s r := List.mem_filter.mpr ⟨hl,by simp [inside]⟩
        have seen : l.1 ∈ rowTrace f s a choice := by
          unfold rowTrace
          rw [answer]
          exact List.mem_map.mpr ⟨l,exterior,rfl⟩
        simpa [blend,inside] using agrees l.1 (List.mem_flatMap.mpr ⟨choice,in_,seen⟩)
    have no : r.eval (blend s x b) = false := by
      simpa only [choice,use_filter] using reflects.trans reject
    apply Bool.eq_false_of_not_eq_true
    intro model
    exact Bool.false_ne_true (no.symm.trans
      ((CNF.eval_eq_true_iff ..).mp model r (List.mem_of_find?_eq_some answer)))

def explore (cap : Nat) (f : CNF Nat) (probes : List (List Nat)) :
    Nat → List Nat → List (List Nat)
  | 0,s => if (firstBad cap f probes s).isNone then [s] else []
  | depth+1,s =>
    match firstBad cap f probes s with
    | none => [s]
    | some a => (branchTrace cap f s a).flatMap (fun v => explore cap f probes depth (v::s))

def visits (cap : Nat) (f : CNF Nat) (probes : List (List Nat)) :
    Nat → List Nat → Nat
  | 0,_ => 1
  | depth+1,s =>
    match firstBad cap f probes s with
    | none => 1
    | some a => 1 + ((branchTrace cap f s a).map (fun v => visits cap f probes depth (v::s))).sum

def suggested (d : Nat) (f : CNF Nat) : List (List Nat) :=
  if widthCheck f then explore (2^d) f (exteriorMasks (precision (footprint d)) f) d [] else []

def solveBranch (d : Nat) (f : CNF Nat) : Option (List Nat) :=
  (suggested d f).head?.bind (fun s => (interior (2^d) s).find? (passes f s []))

theorem explore_sound {f : CNF Nat} {d r : Nat} {s t : List Nat} (wide : WidthThree f)
    (limit : s.length+r ≤ d) (live : s ⊆ f.distinctVars)
    (used : t ∈ explore (2^d) f (exteriorMasks (precision (footprint d)) f) r s) :
    t.length ≤ d ∧ t ⊆ f.distinctVars ∧ Universal f t := by
  let probes := exteriorMasks (precision (footprint d)) f
  change t ∈ explore (2^d) f probes r s at used
  induction r generalizing s with
  | zero =>
    cases result : firstBad (2^d) f probes s with
    | none =>
      have same : t = s := by simpa [explore,result] using used
      subst t
      exact ⟨by omega,live,(firstBad_none wide (by omega)).mp result⟩
    | some a => simp [explore,result] at used
  | succ r ih =>
    cases result : firstBad (2^d) f probes s with
    | none =>
      have same : t = s := by simpa [explore,result] using used
      subst t
      exact ⟨by omega,live,(firstBad_none wide (by omega)).mp result⟩
    | some a =>
      simp only [explore,result,List.mem_flatMap] at used
      obtain ⟨v,seen,recurse⟩ := used
      exact ih (s := v::s) (by simp; omega)
        (fun w hw => (List.mem_cons.mp hw).elim
          (fun eq => eq.symm ▸ branchTrace_live seen) (fun hw' => live hw')) recurse

theorem explore_complete {f : CNF Nat} {d r : Nat} {s t : List Nat}
    (budget : s.length+r = d) (distinct : s.Nodup)
    (includes : s ⊆ t) (size : t.length ≤ d) (cover : Universal f t) :
    ∃ hit, hit ∈ explore (2^d) f (exteriorMasks (precision (footprint d)) f) r s := by
  let probes := exteriorMasks (precision (footprint d)) f
  change ∃ hit, hit ∈ explore (2^d) f probes r s
  have addName (s : List Nat) (a : List Nat) (hs : s.length ≤ d) (inc : s ⊆ t)
      (record : firstBad (2^d) f probes s = some a) :
      ∃ v ∈ branchTrace (2^d) f s a, v ∈ t ∧ v ∉ s := by
    have enough := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have obstruction := branchTrace_locked enough (firstBad_fails enough record)
    obtain ⟨v,seen,available⟩ := trace_intersects_extension cover inc obstruction
    exact ⟨v,seen,available,branchTrace_fresh seen⟩
  induction r generalizing s with
  | zero =>
    cases result : firstBad (2^d) f probes s with
    | none => exact ⟨s,by simp [explore,result]⟩
    | some a =>
      obtain ⟨v,_,has,new⟩ := addName s a (by omega) includes result
      have incl : (v::s).toFinset ⊆ t.toFinset := by
        intro w seen
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp seen)).elim
          (fun eq => eq.symm ▸ has) (fun hit => includes hit))
      have count := (Finset.card_le_card incl).trans (List.toFinset_card_le t)
      rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨new,distinct⟩)] at count
      simp at count
      omega
  | succ r ih =>
    cases result : firstBad (2^d) f probes s with
    | none => exact ⟨s,by simp [explore,result]⟩
    | some a =>
      obtain ⟨v,seen,has,new⟩ := addName s a (by omega) includes result
      have child := ih (s := v::s) (by simp; omega)
        (List.nodup_cons.mpr ⟨new,distinct⟩)
        (fun w hw => (List.mem_cons.mp hw).elim (fun eq => eq.symm ▸ has) (fun old => includes old))
      obtain ⟨u,hu⟩ := child
      exact ⟨u,by simp only [explore,result,List.mem_flatMap]; exact ⟨v,seen,hu⟩⟩

theorem visits_bound {f : CNF Nat} {d r : Nat} {s : List Nat}
    (wide : WidthThree f) (remaining : s.length+r ≤ d) :
    visits (2^d) f (exteriorMasks (precision (footprint d)) f) r s ≤
      (3*2^d+1)^(r+1) := by
  let probes := exteriorMasks (precision (footprint d)) f
  let B := 3*2^d
  change visits (2^d) f probes r s ≤ (B+1)^(r+1)
  induction r generalizing s with
  | zero => simp [visits]
  | succ r ih =>
    cases result : firstBad (2^d) f probes s with
    | none =>
      rw [visits,result]
      change 1 ≤ (B+1)^(r+1+1)
      have : 0 < (B+1)^(r+1+1) := by positivity
      omega
    | some a =>
      let trace := branchTrace (2^d) f s a
      let ceiling := (B+1)^(r+1)
      have choices : (interior (2^d) s).length ≤ 2^d := by
        have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (show s.length ≤ d by omega)
        rwa [interior_count,interiorWidth,ite_eq_left enough]
      have bounded : trace.length ≤ B := (branchTrace_count (cap := 2^d) wide s a).trans
        (Nat.mul_le_mul_left 3 choices)
      have sum (xs : List Nat) :
          (xs.map (fun v => visits (2^d) f probes r (v::s))).sum ≤ xs.length*ceiling := by
        induction xs with
        | nil => simp
        | cons v rest h =>
          have one := ih (s := v::s) (by simp; omega)
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
          omega
      have nonzero : 0 < ceiling := by positivity
      rw [visits,result]
      change 1 + (trace.map (fun v => visits (2^d) f probes r (v::s))).sum ≤ (B+1)^(r+1+1)
      calc
        _ ≤ 1+B*ceiling := Nat.add_le_add_left ((sum trace).trans (Nat.mul_le_mul_right _ bounded)) _
        _ ≤ ceiling+B*ceiling := by omega
        _ = _ := by rw [Nat.pow_succ',Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem suggested_exact {f : CNF Nat} {d : Nat} (wide : WidthThree f) :
    (∃ s, s ∈ suggested d f) ↔ ∃ s : List Nat, s.length ≤ d ∧ s ⊆ f.distinctVars ∧ Universal f s := by
  have allowed := (widthCheck_exact f).mpr wide
  rw [suggested,ite_eq_left allowed]
  constructor
  · rintro ⟨s,used⟩
    exact ⟨s,explore_sound wide (s := []) (by simp) (by simp) used⟩
  · rintro ⟨s,small,_,cover⟩
    exact explore_complete (s := []) (by simp) (by simp) (by simp) small cover

theorem solveBranch_sound {f : CNF Nat} {d : Nat} {x : List Nat} (h : solveBranch d f = some x) :
    f.eval x.contains = true := by
  obtain ⟨s,_,found⟩ := Option.bind_eq_some_iff.mp h
  have bit := List.find?_some (p := passes f s []) found
  have owns := interior_subset (List.mem_of_find?_eq_some found)
  have same : blend s x.contains (List.contains ([] : List Nat)) = x.contains := by
    funext v
    by_cases h : v ∈ s
    · simp [blend,h]
    · have no : v ∉ x := fun mentioned => h (owns mentioned)
      simp [blend,h,no]
  rwa [passes,same] at bit

theorem solveBranch_complete {f : CNF Nat} {d : Nat} (wide : WidthThree f)
    (fit : ∃ s : List Nat, s.length ≤ d ∧ s ⊆ f.distinctVars ∧ Universal f s) :
    ∃ x, solveBranch d f = some x := by
  have nonempty := (suggested_exact wide).mpr fit
  obtain ⟨s,atHead⟩ : ∃ s, (suggested d f).head? = some s := by
    cases h : suggested d f with
    | nil => simp [h] at nonempty
    | cons a tail => exact ⟨a,rfl⟩
  have present := List.mem_of_head? atHead
  have allowed := (widthCheck_exact f).mpr wide
  rw [suggested,ite_eq_left allowed] at present
  obtain ⟨small,_,cover⟩ := explore_sound wide (s := []) (by simp) (by simp) present
  obtain ⟨a,yes⟩ := cover (List.contains ([] : List Nat))
  have located := interior_exact (Nat.pow_le_pow_right (by decide : 0 < 2) small) a
  have eval : passes f s [] (s.filter a) = true := by unfold passes; rwa [use_filter]
  cases h : (interior (2^d) s).find? (passes f s []) with
  | none => exact ((List.find?_eq_none.mp h) _ located eval).elim
  | some x => exact ⟨x,by simp [solveBranch,atHead,h]⟩

end CanonicalResidual.PinSummary.ExteriorScope
