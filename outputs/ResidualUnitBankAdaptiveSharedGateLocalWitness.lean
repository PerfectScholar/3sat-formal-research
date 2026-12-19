import ResidualUnitBankAdaptiveSharedGateSchedule

/-! Restrict the literals a resolution proof may use before eliminating a block.
The short-clause subsumption test stays inside the same restriction. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.LocalWitness

open Cslib.Logic.PL
open WidthThreeProjection (raw reducedPhase candidate)
open BoundedPivot (phase)

set_option maxHeartbeats 1800000

def focus (f : CNF Nat) (keep : Lit → Bool) : CNF Nat :=
  f.filter fun r => r.all keep

def addName (keep : Lit → Bool) (v : Nat) (l : Lit) : Bool := l.1 == v || keep l

def addNames (keep : Lit → Bool) (s : List Nat) (l : Lit) : Bool := s.contains l.1 || keep l

theorem mem_focus {f : CNF Nat} {keep : Lit → Bool} {r : Clause Nat} :
    r ∈ focus f keep ↔ r ∈ f ∧ ∀ l ∈ r, keep l = true := by
  simp only [focus,List.mem_filter,List.all_eq_true]

private theorem literal_ne_pivot {v : Nat} {l : Lit} {b : Bool}
    (h : l ≠ (v,!b)) (g : l ≠ (v,b)) : l.1 ≠ v := by
  rintro same
  obtain ⟨u,p⟩ := l
  change u = v at same
  subst u
  cases p <;> cases b <;> simp_all

private theorem mem_phase {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ reducedPhase (f,v) b ↔
    ∃ parent ∈ f, PairProjection.touches (v,v) parent = true ∧ (v,b) ∉ parent ∧
      r = parent.filter (· ≠ (v,!b)) := by
  simp only [reducedPhase,List.mem_dedup,phase,CNF.mem_restrict,BoundedPivot.localRows,
    PairProjection.localRows,BoundedPivot.endpoints,List.mem_filter]
  grind

private theorem phase_focus {f : CNF Nat} {keep : Lit → Bool} {v : Nat} {b : Bool}
    {r : Clause Nat} :
    r ∈ reducedPhase (focus f (addName keep v),v) b ↔ r ∈ focus (reducedPhase (f,v) b) keep := by
  rw [mem_phase,mem_focus,mem_phase]
  constructor
  · rintro ⟨q,listed,touch,survives,rfl⟩
    obtain ⟨old,within⟩ := mem_focus.mp listed
    refine ⟨⟨q,old,touch,survives,rfl⟩,?_⟩
    intro l hl
    have found := List.mem_filter.mp hl
    have neq := literal_ne_pivot (of_decide_eq_true found.2) (fun eq => survives (eq ▸ found.1))
    simpa [addName,neq] using within l found.1
  · rintro ⟨⟨q,old,touch,survives,rfl⟩,within⟩
    refine ⟨q,mem_focus.mpr ⟨old,?_⟩,touch,survives,rfl⟩
    intro l hl
    by_cases same : l.1 = v
    · simp [addName,same]
    · have neq : l ≠ (v,!b) := fun eq => same (congrArg Prod.fst eq)
      simp [addName,within l (List.mem_filter.mpr ⟨hl,decide_eq_true neq⟩)]

private theorem outside_focus {f : CNF Nat} {keep : Lit → Bool} {v : Nat} {r : Clause Nat} :
    r ∈ BoundedPivot.outsideRows (focus f (addName keep v),v) ↔
      r ∈ focus (BoundedPivot.outsideRows (f,v)) keep := by
  change r ∈ (focus f (addName keep v)).filter (fun q => !PairProjection.touches (v,v) q) ↔ _
  rw [List.mem_filter,mem_focus,mem_focus]
  change ((r ∈ f ∧ _) ∧ _) ↔ ((r ∈ f.filter _) ∧ _)
  rw [List.mem_filter]
  have noPivot (untouched : !PairProjection.touches (v,v) r = true) (l : Lit) (hl : l ∈ r) :
      l.1 ≠ v := by
    intro eq
    have yes : PairProjection.touches (v,v) r = true := List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    simp [yes] at untouched
  constructor
  · rintro ⟨⟨listed,within⟩,untouched⟩
    exact ⟨⟨listed,untouched⟩,fun l hl => by simpa [addName,noPivot untouched l hl] using within l hl⟩
  · rintro ⟨⟨listed,untouched⟩,within⟩
    exact ⟨⟨listed,fun l hl => by simp [addName,within l hl]⟩,untouched⟩

private theorem mem_resolvents {f : CNF Nat} {v : Nat} {r : Clause Nat} :
    r ∈ HornPair.clean (PairProjection.disjoin (reducedPhase (f,v) false) (reducedPhase (f,v) true)) ↔
    ∃ left ∈ reducedPhase (f,v) false, ∃ right ∈ reducedPhase (f,v) true, (left ++ right).dedup = r := by
  simp only [HornPair.clean,List.mem_map,PairProjection.disjoin,CrossingProjection.resolve,List.mem_flatMap]
  grind

private theorem raw_focus {f : CNF Nat} {keep : Lit → Bool} {v : Nat} {r : Clause Nat} :
    r ∈ raw (focus f (addName keep v),v) ↔ r ∈ focus (raw (f,v)) keep := by
  simp only [raw,List.mem_append,mem_focus,mem_resolvents,outside_focus,phase_focus]
  constructor
  · rintro (⟨outside,within⟩ | ⟨left,⟨first,firstFits⟩,right,⟨second,secondFits⟩,rfl⟩)
    · exact ⟨Or.inl outside,within⟩
    · refine ⟨Or.inr ⟨left,first,right,second,rfl⟩,?_⟩
      intro l hl
      rcases List.mem_append.mp (List.mem_dedup.mp hl) with h | h
      · exact firstFits l h
      · exact secondFits l h
  · rintro ⟨outside | ⟨left,first,right,second,rfl⟩,within⟩
    · exact Or.inl ⟨outside,within⟩
    · exact Or.inr ⟨left,⟨first,fun l hl => within l (List.mem_dedup.mpr (List.mem_append_left _ hl))⟩,
        right,⟨second,fun l hl => within l (List.mem_dedup.mpr (List.mem_append_right _ hl))⟩,rfl⟩

private theorem clean_focus {f g : CNF Nat} {keep : Lit → Bool}
    (same : ∀ r, r ∈ g ↔ r ∈ focus f keep) {r : Clause Nat} :
    r ∈ WidthThreeProjection.clean g ↔ r ∈ focus (WidthThreeProjection.clean f) keep := by
  simp only [WidthThreeProjection.clean,GuardSupport.SourceProjection.tidy,HornPair.clean,List.mem_dedup,
    List.mem_map,List.mem_filter,mem_focus,same]
  constructor
  · rintro ⟨q,⟨⟨listed,within⟩,regular⟩,rfl⟩
    exact ⟨⟨q,⟨listed,regular⟩,rfl⟩,fun l hl => within l (List.mem_dedup.mp hl)⟩
  · rintro ⟨⟨q,⟨listed,regular⟩,rfl⟩,within⟩
    exact ⟨q,⟨⟨listed,fun l hl => within l (List.mem_dedup.mpr hl)⟩,regular⟩,rfl⟩

private theorem discard_focus {f g : CNF Nat} {keep : Lit → Bool}
    (same : ∀ r, r ∈ g ↔ r ∈ focus f keep) {r : Clause Nat} (within : ∀ l ∈ r, keep l = true) :
    WidthThreeProjection.discard g r = WidthThreeProjection.discard f r := by
  apply Bool.eq_iff_iff.mpr
  simp only [WidthThreeProjection.discard,Bool.and_eq_true,List.any_eq_true,same,mem_focus]
  constructor
  · rintro ⟨wide,q,⟨listed,_⟩,short,sub⟩
    exact ⟨wide,q,listed,short,sub⟩
  · rintro ⟨wide,q,listed,short,sub⟩
    exact ⟨wide,q,⟨listed,fun l hl => within l (WidthThreeProjection.subsumes_exact.mp sub hl)⟩,short,sub⟩

theorem mem_candidate_focus {f : CNF Nat} {keep : Lit → Bool} {v : Nat} {r : Clause Nat} :
    r ∈ candidate (focus f (addName keep v),v) ↔ r ∈ focus (candidate (f,v)) keep := by
  have same : ∀ q, q ∈ WidthThreeProjection.clean (raw (focus f (addName keep v),v)) ↔
      q ∈ focus (WidthThreeProjection.clean (raw (f,v))) keep := fun _ => clean_focus (fun _ => raw_focus)
  simp only [candidate,WidthThreeProjection.prune,mem_focus,List.mem_filter,same]
  constructor
  · rintro ⟨⟨listed,within⟩,retained⟩
    exact ⟨⟨listed,(discard_focus same within) ▸ retained⟩,within⟩
  · rintro ⟨⟨listed,retained⟩,within⟩
    exact ⟨⟨listed,within⟩,(discard_focus same within).symm ▸ retained⟩

theorem candidate_focus_exact (f : CNF Nat) (keep : Lit → Bool) (v : Nat) (a : Nat → Bool) :
    (focus (candidate (f,v)) keep).eval a = true ↔
      ∃ bit : Bool, (focus f (addName keep v)).eval (Function.update a v bit) = true := by
  have same : (focus (candidate (f,v)) keep).eval a =
      (candidate (focus f (addName keep v),v)).eval a := by
    exact Bool.eq_iff_iff.mpr (by simp only [CNF.eval_eq_true_iff,mem_candidate_focus])
  rw [same,WidthThreeProjection.candidate_exact]

private theorem addNames_cons (keep : Lit → Bool) (v : Nat) (s : List Nat) :
    addName (addNames keep s) v = addNames keep (v::s) := by
  funext l
  by_cases eq : l.1 = v <;> simp [addNames,addName,eq]

theorem fold_focus_exact (f : CNF Nat) (s : List Nat) (keep : Lit → Bool) (a : Nat → Bool) :
    (focus (SymbolicBlock.fold f s) keep).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ s, b v = a v) ∧ (focus f (addNames keep s)).eval b = true := by
  induction s generalizing f a with
  | nil =>
    change (focus f keep).eval a = true ↔ _
    have empty : addNames keep [] = keep := by funext l; simp [addNames]
    rw [empty]
    constructor
    · exact fun good => ⟨a,fun _ _ => rfl,good⟩
    · rintro ⟨b,agree,good⟩
      have eq : b = a := funext (fun v => agree v (by simp))
      exact eq ▸ good
  | cons v rest ih =>
    change (focus (SymbolicBlock.fold (candidate (f,v)) rest) keep).eval a = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨b,agree,model⟩
      obtain ⟨bit,found⟩ := (candidate_focus_exact f (addNames keep rest) v b).mp model
      rw [addNames_cons] at found
      refine ⟨Function.update b v bit,?_,found⟩
      intro u off
      have away : u ≠ v := fun eq => off (List.mem_cons.mpr (Or.inl eq))
      exact (Function.update_of_ne away bit b).trans (agree u (fun used => off (List.mem_cons_of_mem _ used)))
    · rintro ⟨b,agree,model⟩
      let mid := Function.update b v (a v)
      have undo : Function.update mid v (b v) = b := by
        funext u
        by_cases eq : u = v
        · subst u; simp [mid]
        · simp [mid,Function.update_of_ne eq]
      refine ⟨mid,?_,(candidate_focus_exact f (addNames keep rest) v mid).mpr ⟨b v,?_⟩⟩
      · intro u off
        by_cases eq : u = v
        · subst u; simp [mid]
        · exact (Function.update_of_ne eq _ _).trans (agree u (by simp [eq,off]))
      · rwa [addNames_cons,undo]

theorem compile_focus_exact (f : CNF Nat) {s : List Nat} (small : s.length ≤ 3)
    (keep : Lit → Bool) (a : Nat → Bool) :
    (focus (SymbolicBlock.compile (f,s)) keep).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ s, b v = a v) ∧ (focus f (addNames keep s)).eval b = true := by
  rw [SymbolicBlock.compile_agrees small,fold_focus_exact]

def Extends (f : CNF Nat) (s : List Nat) (target : Clause Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ v ∉ s, b v = a v) ∧
    (focus f (addNames target.contains s)).eval b = true

/-- A falsifying boundary word with a satisfying neighbor at every target name. -/
structure Hole (f : CNF Nat) (s : List Nat) (target : Clause Nat) : Prop where
  distinct : (target.map Prod.fst).Nodup
  neighbors : ∃ a : Nat → Bool, ¬ Extends f s target a ∧
    ∀ l ∈ target, Extends f s target (Function.update a l.1 (!(a l.1)))

private theorem literal_inj_on {target : Clause Nat} (distinct : (target.map Prod.fst).Nodup)
    {l k : Lit} (hl : l ∈ target) (hk : k ∈ target) (same : l.1 = k.1) : l = k :=
  (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst distinct)).mp distinct l hl k hk same

theorem hole_forces_row {f : CNF Nat} {s : List Nat} {target : Clause Nat}
    (small : s.length ≤ 3) (hole : Hole f s target) :
    ∃ r ∈ SymbolicBlock.compile (f,s), r ⊆ target ∧ target ⊆ r := by
  obtain ⟨separates,a,rejected,repairs⟩ := hole
  have equiv (b : Nat → Bool) := compile_focus_exact f small target.contains b
  have failed : ¬ (focus (SymbolicBlock.compile (f,s)) target.contains).eval a = true :=
    fun good => rejected ((equiv a).mp good)
  obtain ⟨r,seen,bad⟩ : ∃ r ∈ focus (SymbolicBlock.compile (f,s)) target.contains, ¬ r.eval a = true := by
    by_contra absent
    apply failed
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r seen
    by_contra bad
    exact absent ⟨r,seen,bad⟩
  have sub : r ⊆ target := fun l used => List.contains_iff_mem.mp ((mem_focus.mp seen).2 l used)
  refine ⟨r,(mem_focus.mp seen).1,sub,?_⟩
  intro l hl
  let b := Function.update a l.1 (!(a l.1))
  have model := (equiv b).mpr (repairs l hl)
  obtain ⟨k,hk,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r seen)
  have key : k.1 = l.1 := by
    by_contra apart
    have same : b k.1 = a k.1 := Function.update_of_ne apart _ _
    apply bad
    exact (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,by simpa only [same] using truth⟩
  exact literal_inj_on separates (sub hk) hl key ▸ hk

theorem hole_forces_width {f : CNF Nat} {s : List Nat} {target : Clause Nat}
    (small : s.length ≤ 3) (hole : Hole f s target) :
    ∃ r ∈ SymbolicBlock.compile (f,s), r ⊆ target ∧ target.length ≤ r.length := by
  obtain ⟨r,seen,sub,full⟩ := hole_forces_row small hole
  exact ⟨r,seen,sub,(List.Nodup.of_map Prod.fst hole.distinct).length_le_of_subset full⟩

theorem disjoint_holes_refute_pack {f : CNF Nat} {s : List Nat} {left right : Clause Nat}
    (small : s.length ≤ 3) (wideLeft : 3 < left.length) (wideRight : 3 < right.length)
    (separate : List.Disjoint left right) (first : Hole f s left) (second : Hole f s right) : ¬ Packable f s := by
  obtain ⟨l,listedL,subL,sizeL⟩ := hole_forces_width small first
  obtain ⟨r,listedR,subR,sizeR⟩ := hole_forces_width small second
  rintro ⟨_,_,p,_,_,shared⟩
  exact separate (subL (shared l listedL (wideLeft.trans_le sizeL)).1)
    (subR (shared r listedR (wideRight.trans_le sizeR)).1)

def HasDisjointHoles (f : CNF Nat) (s : List Nat) : Prop :=
  ∃ left right : Clause Nat, 3 < left.length ∧ 3 < right.length ∧
    List.Disjoint left right ∧ Hole f s left ∧ Hole f s right

theorem stalls_of_disjoint_holes {f : CNF Nat}
    (witnesses : ∀ s ∈ ScopeWindow.catalogue f, HasDisjointHoles f s) :
    SymbolicBlock.NoShortBlock f ∧ NoPackedBlock f := by
  constructor
  · intro s nonempty small nodup live
    obtain ⟨left,_,large,_,_,hole,_⟩ := witnesses s (ScopeWindow.candidate_complete nonempty small nodup live)
    obtain ⟨r,seen,_,bound⟩ := hole_forces_width small hole
    exact ⟨r,seen,large.trans_le bound⟩
  · intro s listed
    obtain ⟨left,right,large,also,separate,first,second⟩ := witnesses s listed
    exact disjoint_holes_refute_pack (ScopeWindow.candidate_shape listed).2.1 large also separate first second

/-- Two opposite rows through one pivot, with all other relevant rows
satisfied using only the remaining selected names. -/
structure Fork (f : CNF Nat) (s : List Nat) (v : Nat) (left right : Clause Nat) : Prop where
  inside : v ∈ s
  outside : ∀ l ∈ left ++ right, l.1 ∉ s
  distinct : ((left ++ right).map Prod.fst).Nodup
  positive : ∃ p ∈ f, p.Perm ((v,true) :: left)
  negative : ∃ q ∈ f, q.Perm ((v,false) :: right)
  filler : ∃ seed : Nat → Bool,
    ∀ q ∈ focus f (addNames (left ++ right).contains s),
      ¬ q.Perm ((v,true) :: left) → ¬ q.Perm ((v,false) :: right) →
      ∃ l ∈ q, l.1 ∈ s ∧ l.1 ≠ v ∧ seed l.1 = l.2

theorem Fork.hole {f : CNF Nat} {s : List Nat} {v : Nat} {left right : Clause Nat}
    (fork : Fork f s v left right) : Hole f s (left ++ right) := by
  classical
  let target := left ++ right
  let a (u : Nat) : Bool := !(target.contains (u,true))
  have falseAt (l : Lit) (hl : l ∈ target) : a l.1 ≠ l.2 := by
    obtain ⟨u,sign⟩ := l
    cases sign
    · have absent : (u,true) ∉ target := by
        intro used
        have eq := literal_inj_on fork.distinct hl used rfl
        simp at eq
      simp [a,absent]
    · simp [a,hl]
  have inFragment (q : Clause Nat) (hq : q ∈ f) (tail : ∀ l ∈ q, l.1 = v ∨ l ∈ target) :
      q ∈ focus f (addNames target.contains s) := by
    refine mem_focus.mpr ⟨hq,?_⟩
    intro l hl
    rcases tail l hl with eq | live
    · simp [addNames,eq,fork.inside]
    · simp [addNames,live]
  obtain ⟨p,hp,posPerm⟩ := fork.positive
  obtain ⟨n,hn,negPerm⟩ := fork.negative
  have pos := inFragment p hp (fun l hl => by
    rcases List.mem_cons.mp (posPerm.mem_iff.mp hl) with rfl | live
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_left _ live))
  have neg := inFragment n hn (fun l hl => by
    rcases List.mem_cons.mp (negPerm.mem_iff.mp hl) with rfl | live
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ live))
  refine ⟨fork.distinct,a,?_,?_⟩
  · rintro ⟨b,agree,model⟩
    have falsified (l : Lit) (hl : l ∈ target) : b l.1 ≠ l.2 :=
      (agree l.1 (fork.outside l hl)).symm ▸ falseAt l hl
    obtain ⟨l,hl,trueL⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ pos)
    obtain ⟨k,hk,trueR⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ neg)
    rcases List.mem_cons.mp (posPerm.mem_iff.mp hl) with rfl | used
    · rcases List.mem_cons.mp (negPerm.mem_iff.mp hk) with rfl | used
      · exact Bool.noConfusion (trueR.symm.trans trueL)
      · exact falsified k (List.mem_append_right _ used) trueR
    · exact falsified l (List.mem_append_left _ used) trueL
  · intro l hl
    obtain ⟨seed,fill⟩ := fork.filler
    let changeAt := Function.update a l.1 (!(a l.1))
    let b (u : Nat) : Bool := if u = v then !(left.contains l) else if u ∈ s then seed u else changeAt u
    have outsideBlock (u : Nat) (off : u ∉ s) : b u = changeAt u := by
      have neq : u ≠ v := fun eq => off (eq.symm ▸ fork.inside)
      simp [b,neq,off]
    have flipped : b l.1 = l.2 := by
      rw [outsideBlock _ (fork.outside l hl)]
      have bit : ∀ x y : Bool, x ≠ y → (!x) = y := by decide
      rw [show changeAt l.1 = !(a l.1) from Function.update_self _ _ _]
      exact bit _ _ (falseAt l hl)
    refine ⟨b,outsideBlock,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q hq
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases isPos : q.Perm ((v,true) :: left)
    ·
      by_cases used : l ∈ left
      · exact ⟨l,isPos.mem_iff.mpr (List.mem_cons_of_mem _ used),flipped⟩
      · exact ⟨(v,true),isPos.mem_iff.mpr List.mem_cons_self,by simp [b,used]⟩
    by_cases isNeg : q.Perm ((v,false) :: right)
    ·
      by_cases used : l ∈ left
      · exact ⟨(v,false),isNeg.mem_iff.mpr List.mem_cons_self,by simp [b,used]⟩
      · exact ⟨l,isNeg.mem_iff.mpr (List.mem_cons_of_mem _ ((List.mem_append.mp hl).resolve_left used)),flipped⟩
    obtain ⟨k,hk,owned,away,ready⟩ := fill q hq isPos isNeg
    exact ⟨k,hk,by simp [b,owned,away,ready]⟩

theorem Fork.border {f : CNF Nat} {s : List Nat} {v : Nat} {left right : Clause Nat}
    (fork : Fork f s v left right) : (left ++ right).length ≤ (ScopeWindow.border (f,s)).length := by
  have memOfParent {l : Lit} {sign : Bool} {row tail : Clause Nat}
      (parent : row ∈ f) (perm : row.Perm ((v,sign) :: tail)) (used : l ∈ tail) (away : l.1 ∉ s) :
      l.1 ∈ ScopeWindow.border (f,s) := by
    apply ThreePortEdges.mem_boundary.mpr
    refine ⟨CNF.mem_vars.mpr ⟨row,?_,l.2,perm.mem_iff.mpr (List.mem_cons_of_mem _ used)⟩,away⟩
    exact TwoTerminal.mem_local.mpr ⟨parent,(v,sign),perm.mem_iff.mpr List.mem_cons_self,fork.inside⟩
  obtain ⟨p,hp,pos⟩ := fork.positive
  obtain ⟨n,hn,neg⟩ := fork.negative
  have subset : (left ++ right).map Prod.fst ⊆ ScopeWindow.border (f,s) := by
    intro name used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    rcases List.mem_append.mp hl with hl' | hl'
    · exact memOfParent hp pos hl' (fork.outside l hl)
    · exact memOfParent hn neg hl' (fork.outside l hl)
  simpa only [List.length_map] using fork.distinct.length_le_of_subset subset

theorem Fork.append_of_empty_focus {f extra : CNF Nat} {s : List Nat} {v : Nat} {left right : Clause Nat}
    (fork : Fork f s v left right) (outside : focus extra (addNames (left ++ right).contains s) = []) :
    Fork (f ++ extra) s v left right := by
  obtain ⟨p,hp,pos⟩ := fork.positive
  obtain ⟨n,hn,neg⟩ := fork.negative
  refine ⟨fork.inside,fork.outside,fork.distinct,⟨p,List.mem_append_left _ hp,pos⟩,
    ⟨n,List.mem_append_left _ hn,neg⟩,?_⟩
  simpa [focus,List.filter_append,show extra.filter (fun r => r.all (addNames (left ++ right).contains s)) = []
    from outside] using fork.filler

def HasDisjointForks (f : CNF Nat) (s : List Nat) : Prop :=
  ∃ v w : Nat, ∃ a b c d : Clause Nat, 3 < (a ++ b).length ∧ 3 < (c ++ d).length ∧
    List.Disjoint (a ++ b) (c ++ d) ∧ Fork f s v a b ∧ Fork f s w c d

theorem fixed_of_disjoint_forks {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (witnesses : ∀ s ∈ ScopeWindow.catalogue f, HasDisjointForks f s) : step f = f := by
  have holes (s : List Nat) (seen : s ∈ ScopeWindow.catalogue f) : HasDisjointHoles f s := by
    obtain ⟨_,_,a,b,c,d,large,also,gap,first,second⟩ := witnesses s seen
    exact ⟨a ++ b,c ++ d,large,also,gap,first.hole,second.hole⟩
  have window : ScopeWindow.NoWindow f := by
    intro s nonempty small unique used
    obtain ⟨_,_,_,_,_,_,wide,_,_,first,_⟩ :=
      witnesses s (ScopeWindow.candidate_complete nonempty small unique used)
    exact wide.trans_le first.border
  exact (step_fixed_iff width).mpr ⟨window,stalls_of_disjoint_holes holes⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.LocalWitness
