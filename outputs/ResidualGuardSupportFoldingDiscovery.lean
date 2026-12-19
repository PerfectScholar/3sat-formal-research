import ResidualGuardSupportFolding

namespace CanonicalResidual.GuardSupport.Folding

def TwoNames (xs : List α) (a b : α) : Prop :=
  a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ ∀ x ∈ xs, x = a ∨ x = b

def twoNames {α : Type} [DecidableEq α] : List α → Option (α × α)
  | [] => none
  | a :: rest =>
    match rest.find? (fun b => !decide (b = a)) with
    | none => none
    | some b =>
      if rest.all (fun x => decide (x = a) || decide (x = b)) then some (a,b) else none

theorem twoNames_sound {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (found : twoNames xs = some (a,b)) : TwoNames xs a b := by
  cases xs with
  | nil => simp [twoNames] at found
  | cons first rest =>
    cases second : rest.find? (fun b => !decide (b = first)) with
    | none => simp [twoNames,second] at found
    | some other =>
      by_cases all : rest.all (fun x => decide (x = first) || decide (x = other)) = true
      · simp only [twoNames,second,ite_eq_left all,Option.some.injEq,Prod.mk.injEq] at found
        obtain ⟨rfl,rfl⟩ := found
        have neq := List.find?_some (p := fun x => !decide (x = first)) second
        refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_of_find?_eq_some second),?_,?_⟩
        · have h : other ≠ first := by simpa using neq
          exact Ne.symm h
        · intro x used
          rcases List.mem_cons.mp used with same | tail
          · exact .inl same
          · simpa using List.all_eq_true.mp all x tail
      · rw [twoNames,second] at found
        change (if rest.all (fun x => decide (x = first) || decide (x = other)) then some (first,other) else none) =
          some (a,b) at found
        rw [ite_eq_right all] at found
        contradiction

theorem twoNames_complete {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (shape : TwoNames xs a b) : ∃ p, twoNames xs = some p := by
  obtain ⟨ha,hb,ne,all⟩ := shape
  cases xs with
  | nil => simp at ha
  | cons first rest =>
    have next (other : α) (notFirst : other ≠ first) (used : other ∈ rest)
        (names : ∀ x ∈ rest, x = first ∨ x = other) : ∃ p, twoNames (first :: rest) = some p := by
      cases second : rest.find? (fun x => !decide (x = first)) with
      | none =>
        have no := List.find?_eq_none.mp second other used
        exact (no (by simp [notFirst])).elim
      | some v =>
        have neq : v ≠ first := by
          simpa using List.find?_some (p := fun x => !decide (x = first)) second
        have eq := (names v (List.mem_of_find?_eq_some second)).resolve_left neq
        subst v
        refine ⟨(first,other), ?_⟩
        have check : rest.all (fun x => decide (x = first) || decide (x = other)) = true :=
          List.all_eq_true.mpr (fun x hx => by simpa using names x hx)
        simp [twoNames,second,check]
    rcases all first List.mem_cons_self with eq | eq
    · subst first
      exact next b (Ne.symm ne) ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))
        (fun x hx => all x (List.mem_cons_of_mem _ hx))
    · subst first
      exact next a ne ((List.mem_cons.mp ha).resolve_left ne)
        (fun x hx => (all x (List.mem_cons_of_mem _ hx)).symm)

def binaryRows {α : Type} [DecidableEq α] (f : List (List α)) : List (α × α) :=
  f.flatMap (fun r => (twoNames r).toList)

def otherEnd {α : Type} [DecidableEq α] (v : α) (p : α × α) : List α :=
  if v = p.1 then [p.2] else if v = p.2 then [p.1] else []

def incident {α : Type} [DecidableEq α] (es : List (α × α)) (v : α) : List α :=
  es.flatMap (otherEnd v)

private theorem mem_binaryRows {α : Type} [DecidableEq α] {f : List (List α)} {p : α × α} :
    p ∈ binaryRows f ↔ ∃ r ∈ f, twoNames r = some p := by
  simp [binaryRows,List.mem_flatMap]

theorem incident_exact {α : Type} [DecidableEq α] (f : List (List α)) (v u : α) :
    u ∈ incident (binaryRows f) v ↔ v ≠ u ∧ ∃ r ∈ f, pairRow r v u = true := by
  constructor
  · intro used
    obtain ⟨⟨a,b⟩, edge, yes⟩ := List.mem_flatMap.mp used
    obtain ⟨r, inF, found⟩ := mem_binaryRows.mp edge
    obtain ⟨ha,hb,hne,all⟩ := twoNames_sound found
    by_cases left : v = a
    · have same : u = b := by simpa [otherEnd,left] using yes
      subst v; subst u
      exact ⟨hne,r,inF,pairRow_exact.mpr ⟨ha,hb,all⟩⟩
    · by_cases right : v = b
      · change u ∈ otherEnd v (a,b) at yes
        rw [otherEnd,ite_eq_right left,ite_eq_left right] at yes
        have same : u = a := List.mem_singleton.mp yes
        subst v; subst u
        exact ⟨Ne.symm hne,r,inF,pairRow_exact.mpr ⟨hb,ha,fun x h => (all x h).symm⟩⟩
      · simp [otherEnd,left,right] at yes
  · rintro ⟨ne,r,inF,test⟩
    obtain ⟨hv,hu,all⟩ := pairRow_exact.mp test
    obtain ⟨⟨a,b⟩,found⟩ := twoNames_complete (show TwoNames r v u from ⟨hv,hu,ne,all⟩)
    obtain ⟨ha,hb,different,_⟩ := twoNames_sound found
    refine List.mem_flatMap.mpr ⟨(a,b),mem_binaryRows.mpr ⟨r,inF,found⟩,?_⟩
    rcases all a ha with x | x <;> rcases all b hb with y | y
    · exact (different (x.trans y.symm)).elim
    · simp [otherEnd,x,y]
    · simp [otherEnd,x,y,ne]
    · exact (different (x.trans y.symm)).elim

theorem valid_incident {α : Type} [DecidableEq α] {f : List (List α)} {v a b : α}
    (ok : Valid f (v,a,b)) (u : α) : u ∈ incident (binaryRows f) v ↔ u = a ∨ u = b := by
  rw [incident_exact]
  constructor
  · rintro ⟨_,r,used,pair⟩
    obtain ⟨center,_,shaped⟩ := pairRow_exact.mp pair
    rcases ok.covered r used center with left | right
    · exact .inl ((shaped a left).resolve_left (Ne.symm ok.center_ne_keep)).symm
    · exact .inr ((shaped b right).resolve_left (Ne.symm ok.center_ne_drop)).symm
  · rintro (rfl | rfl)
    · exact ⟨ok.center_ne_keep,ok.left⟩
    · exact ⟨ok.center_ne_drop,ok.right⟩

private theorem swap_valid {α : Type} [DecidableEq α] {f : List (List α)} {v a b : α}
    (ok : Valid f (v,a,b)) : Valid f (v,b,a) :=
  ⟨ok.center_ne_drop,ok.center_ne_keep,Ne.symm ok.ends_ne,ok.right,ok.left,
    fun r used on => (ok.covered r used on).symm⟩

def endTest {α : Type} [DecidableEq α] (a b x : α) : Bool := decide (x = a) || decide (x = b)

def orient {α : Type} [DecidableEq α] (labels : List α) (p : α × α) : α × α :=
  match labels.find? (endTest p.1 p.2) with
  | none => p
  | some x => if x = p.2 then (p.2,p.1) else p

def inspectCenter {α : Type} [DecidableEq α] (f : List (List α)) (labels : List α) (es : List (α × α))
    (v : α) : Option (Pivot α) :=
  match twoNames (incident es v) with
  | none => none
  | some p =>
    let t := (v,orient labels p)
    if admissible f t then some t else none

def chooseDirect {α : Type} [DecidableEq α] (f : List (List α)) : Option (Pivot α) :=
  let labels := f.flatten
  let es := binaryRows f
  let inspect := inspectCenter f labels es
  (labels.find? (fun v => (inspect v).isSome)).bind inspect

private theorem findSome_via_find {α β : Type} (xs : List α) (inspect : α → Option β) :
    (xs.find? (fun v => (inspect v).isSome)).bind inspect = xs.findSome? inspect := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.find?_cons,List.findSome?_cons]
    cases h : inspect head <;> simp [h,ih]

private theorem find_only {α : Type} [DecidableEq α] {xs : List α} {b : α} (occurs : b ∈ xs) :
    xs.find? (fun a => decide (a = b)) = some b := by
  cases h : xs.find? (fun a => decide (a = b)) with
  | none => exact ((List.find?_eq_none.mp h) b occurs (by simp)).elim
  | some a =>
    have eq : a = b := by simpa using List.find?_some (p := fun a => decide (a = b)) h
    simp [eq]

private theorem valid_pair_iff {α : Type} [DecidableEq α] {f : List (List α)} {v a b : α}
    (good : Valid f (v,a,b)) (u w : α) :
    admissible f (v,u,w) = true ↔ (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
  constructor
  · intro h
    have ok := admissible_exact.mp h
    have left := (valid_incident good u).mp ((incident_exact f v u).mpr ⟨ok.center_ne_keep,ok.left⟩)
    have right := (valid_incident good w).mp ((incident_exact f v w).mpr ⟨ok.center_ne_drop,ok.right⟩)
    exact left.elim (fun eq => .inl ⟨eq,right.resolve_left (fun same => ok.ends_ne (eq.trans same.symm))⟩)
      (fun eq => .inr ⟨eq,right.resolve_right (fun same => ok.ends_ne (eq.trans same.symm))⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact admissible_exact.mpr good
    · exact admissible_exact.mpr (swap_valid good)

private theorem ends_in_labels {α : Type} [DecidableEq α] {f : List (List α)} {v a b : α}
    (good : Valid f (v,a,b)) : a ∈ f.flatten ∧ b ∈ f.flatten := by
  obtain ⟨left,hl,leftOK⟩ := good.left
  obtain ⟨right,hr,rightOK⟩ := good.right
  exact ⟨List.mem_flatten.mpr ⟨left,hl,(pairRow_exact.mp leftOK).2.1⟩,
    List.mem_flatten.mpr ⟨right,hr,(pairRow_exact.mp rightOK).2.1⟩⟩

private theorem exhaustive_orient {α : Type} [DecidableEq α] {f : List (List α)} {v a b : α}
    (good : Valid f (v,a,b)) :
    ((cartesian f.flatten f.flatten).map (fun p => (v,p))).find? (admissible f) =
      some (v,orient f.flatten (a,b)) := by
  have present := ends_in_labels good
  let switch (first : α) : Pivot α := if first = b then (v,b,a) else (v,a,b)
  have localChoice (u : α) :
      (f.flatten.map (fun w => (v,(u,w)))).find? (admissible f) =
        ((if endTest a b u then some u else none) : Option α).map switch := by
    rw [List.find?_map]
    by_cases ua : u = a
    · subst u
      have predicate : (admissible f ∘ fun w => (v, a, w)) = fun w => decide (w = b) := by
        funext w
        apply Bool.eq_iff_iff.mpr
        simp [valid_pair_iff good,good.ends_ne]
      rw [predicate,find_only present.2]
      simp [switch,endTest,good.ends_ne]
    · by_cases ub : u = b
      · subst u
        have predicate : (admissible f ∘ fun w => (v, b, w)) = fun w => decide (w = a) := by
          funext w
          apply Bool.eq_iff_iff.mpr
          simp [valid_pair_iff good,Ne.symm good.ends_ne]
        rw [predicate,find_only present.1]
        simp [switch,endTest]
      · have failed : f.flatten.find? (admissible f ∘ fun w => (v,u,w)) = none := by
          apply List.find?_eq_none.mpr
          intro w _
          simp [valid_pair_iff good,ua,ub]
        rw [failed]
        simp [endTest,ua,ub]
  have traverse (xs : List α) :
      xs.findSome? (fun u => (f.flatten.map (fun w => (v,(u,w)))).find? (admissible f)) =
      (xs.find? (endTest a b)).map switch := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      rw [List.find?_cons,List.findSome?_cons,localChoice]
      cases endTest a b head with
      | false =>
        simp only [Bool.false_eq_true,ite_false,Option.map_none]
        exact ih
      | true => simp
  have noneImpossible : f.flatten.find? (endTest a b) ≠ none := by
    intro bad
    exact (List.find?_eq_none.mp bad a present.1) (by simp [endTest])
  have structureEq : (cartesian f.flatten f.flatten).map (fun p => (v,p)) =
      f.flatten.flatMap (fun u => f.flatten.map (fun w => (v,(u,w)))) := by
    simp [cartesian,List.map_flatMap,List.map_map,Function.comp_def]
  rw [structureEq,List.find?_flatMap,traverse]
  cases found : f.flatten.find? (endTest a b) with
  | none => exact (noneImpossible found).elim
  | some first => simp [orient,found,switch]; split <;> rfl

private theorem inspect_eq_exhaustive {α : Type} [DecidableEq α] (f : List (List α)) (v : α) :
    inspectCenter f f.flatten (binaryRows f) v =
      ((cartesian f.flatten f.flatten).map (fun p => (v,p))).find? (admissible f) := by
  by_cases existsValid : ∃ u w : α, Valid f (v,u,w)
  · obtain ⟨u,w,ok⟩ := existsValid
    have shape : TwoNames (incident (binaryRows f) v) u w :=
      ⟨(valid_incident ok u).mpr (.inl rfl),(valid_incident ok w).mpr (.inr rfl),ok.ends_ne,
        fun a used => (valid_incident ok a).mp used⟩
    obtain ⟨⟨a,b⟩,found⟩ := twoNames_complete shape
    obtain ⟨ha,hb,ne,_⟩ := twoNames_sound found
    have raw : (a = u ∧ b = w) ∨ (a = w ∧ b = u) := ((valid_incident ok a).mp ha).elim
      (fun x => Or.inl ⟨x,((valid_incident ok b).mp hb).resolve_left (fun z => ne (x.trans z.symm))⟩)
      (fun x => Or.inr ⟨x,((valid_incident ok b).mp hb).resolve_right (fun z => ne (x.trans z.symm))⟩)
    have good : Valid f (v,a,b) := admissible_exact.mp ((valid_pair_iff ok a b).mpr raw)
    have law : Valid f (v,orient f.flatten (a,b)) := by
      unfold orient
      cases f.flatten.find? (endTest a b) with
      | none => exact good
      | some first =>
        change Valid f (v, if first = b then (b,a) else (a,b))
        by_cases hit : first = b
        · rw [ite_eq_left hit]
          exact swap_valid good
        · rw [ite_eq_right hit]
          exact good
    rw [exhaustive_orient good]
    simp [inspectCenter,found,admissible_exact.mpr law]
  · have direct : inspectCenter f f.flatten (binaryRows f) v = none := by
      unfold inspectCenter
      cases twoNames (incident (binaryRows f) v) with
      | none => rfl
      | some p =>
        have no : ¬ admissible f (v,orient f.flatten p) = true := fun h =>
          existsValid ⟨(orient f.flatten p).1,(orient f.flatten p).2,admissible_exact.mp h⟩
        simp only [ite_eq_right no]
    refine direct.trans (List.find?_eq_none.mpr ?_).symm
    intro t used yes
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp used
    exact existsValid ⟨a,b,admissible_exact.mp yes⟩

theorem chooseDirect_eq_choose {α : Type} [DecidableEq α] (f : List (List α)) : chooseDirect f = choose f := by
  rw [chooseDirect,findSome_via_find,choose,candidates]
  change _ = (f.flatten.flatMap (fun v => (cartesian f.flatten f.flatten).map (fun p => (v,p)))).find? _
  rw [List.find?_flatMap]
  congr 1
  funext v
  exact inspect_eq_exhaustive f v

theorem binaryRows_length {α : Type} [DecidableEq α] (f : List (List α)) : (binaryRows f).length ≤ f.length := by
  induction f with
  | nil => simp [binaryRows]
  | cons r rest ih =>
    change ((twoNames r).toList ++ binaryRows rest).length ≤ rest.length + 1
    cases twoNames r <;> simp <;> omega

private theorem cartesian_length (xs : List α) (ys : List β) :
    (cartesian xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cartesian]
  | cons h rest ih =>
    change ((ys.map (fun y => (h,y))) ++ cartesian rest ys).length = (rest.length+1)*ys.length
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem candidates_length (f : List (List α)) : (candidates f).length = f.flatten.length ^ 3 := by
  simp [candidates,cartesian_length,pow_succ,Nat.mul_assoc]

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.chooseDirect_eq_choose
