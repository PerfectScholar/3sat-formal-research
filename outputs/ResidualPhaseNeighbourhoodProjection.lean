import ResidualPhaseNeighbourhoodNative

/-! Eliminate a name private to one side without reproducing the other side's phases. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Rectangle (Cut Pair encNames)

def RightFree (s : Split) (v : Nat) : Prop :=
  v ∉ s.1.2.vars ∧ ∀ g ∈ s.2, ∀ f ∈ g.2, v ∉ f.vars

private theorem outside_free {vs : List Nat} {v : Nat} (hv : v ∈ vs) (f : CNF Nat) :
    v ∉ (TwoTerminal.outsideRows f vs).vars := by
  intro seen
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp seen
  exact (TwoTerminal.mem_outside.mp hr).2 (v,b) hb hv

theorem rightFree_compile {p : Cut} {v : Nat} (hv : v ∈ p.2) : RightFree (compile p) v := by
  refine ⟨outside_free hv _,?_⟩
  intro g hg f hf
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨l,_,eq⟩ := mem_states.mp hs
  have hit : (l,f) ∈ Rectangle.pairs p := mem_neighbours.mp (eq.symm ▸ hf)
  obtain ⟨old,_,split⟩ := List.mem_map.mp hit
  have eqRight : (Rectangle.slice p.2 old).2 = f := congrArg Prod.snd split
  exact eqRight ▸ outside_free hv old

def restrictPool (v : Nat) (head : CNF Nat) (fs : List (CNF Nat)) : List (CNF Nat) :=
  fs.flatMap fun f => [(head ++ f).restrict v false, (head ++ f).restrict v true]

def projectLeft (p : Split × Nat) : Split :=
  let h := Rectangle.slice [p.2] p.1.1.1
  ((h.2,p.1.1.2),p.1.2.map fun g => (restrictPool p.2 h.1 g.1,g.2))

theorem projectLeft_preserves_right (p : Split × Nat) :
    (projectLeft p).1.2 = p.1.1.2 ∧ (projectLeft p).2.map Prod.snd = p.1.2.map Prod.snd := by
  simp [projectLeft,List.map_map,Function.comp_def]

def leftCount (s : Split) : Nat := (s.2.map fun g => g.1.length).sum

private theorem restrictPool_length (v : Nat) (head : CNF Nat) (fs : List (CNF Nat)) :
    (restrictPool v head fs).length = 2 * fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [restrictPool] at ih ⊢; omega

theorem leftCount_projectLeft (p : Split × Nat) : leftCount (projectLeft p) = 2 * leftCount p.1 := by
  unfold leftCount projectLeft
  simp only [List.map_map,Function.comp_def,restrictPool_length]
  induction p.1.2 with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,List.sum_cons] at ih ⊢; omega

theorem leftCount_iterate (s : Split) (vs : List Nat) :
    leftCount (vs.foldl (fun net v => projectLeft (net,v)) s) = 2 ^ vs.length * leftCount s := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih => rw [List.foldl_cons,ih,leftCount_projectLeft,List.length_cons,Nat.pow_succ,Nat.mul_assoc]

private theorem eval_update {f : CNF Nat} {v : Nat} (free : v ∉ f.vars) (a : Nat → Bool) (b : Bool) :
    f.eval (Function.update a v b) = f.eval a := by
  apply CNF.eval_congr
  intro x hx
  have ne : x ≠ v := by
    intro same
    subst x
    exact free hx
  exact Function.update_of_ne ne _ _

theorem restrictPool_exact (v : Nat) (head : CNF Nat) (fs : List (CNF Nat)) (a : Nat → Bool) :
    (restrictPool v head fs).any (·.eval a) = true ↔
      ∃ b : Bool, head.eval (Function.update a v b) = true ∧
        fs.any (·.eval (Function.update a v b)) = true := by
  simp only [restrictPool,List.any_eq_true,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨g,⟨f,hf,rfl | rfl⟩,valid⟩
    all_goals
      rw [CNF.eval_restrict,CNF.eval_append,Bool.and_eq_true] at valid
      exact ⟨_,valid.1,f,hf,valid.2⟩
  · rintro ⟨b,h,f,hf,valid⟩
    refine ⟨(head ++ f).restrict v b,⟨f,hf,by cases b <;> simp⟩,?_⟩
    rw [CNF.eval_restrict,CNF.eval_append,Bool.and_eq_true]
    exact ⟨h,valid⟩

theorem projectLeft_exact {s : Split} {v : Nat} (free : RightFree s v) (a : Nat → Bool) :
    eval (projectLeft (s,v)) a = true ↔ ∃ b : Bool, eval s (Function.update a v b) = true := by
  let h := Rectangle.slice [v] s.1.1
  have outsideFree : v ∉ h.2.vars := outside_free List.mem_cons_self s.1.1
  have left (b : Bool) : (s.1.1.eval (Function.update a v b) = true) ↔
      h.1.eval (Function.update a v b) = true ∧ h.2.eval a = true := by
    have norm := PairProjection.eval_filter_split s.1.1 (TwoTerminal.touches [v]) (Function.update a v b)
    change (s.1.1.eval (Function.update a v b) = true) ↔
      h.1.eval (Function.update a v b) = true ∧ h.2.eval (Function.update a v b) = true at norm
    simpa only [eval_update outsideFree] using norm
  have right (g : Group) (hg : g ∈ s.2) (b : Bool) :
      g.2.any (·.eval (Function.update a v b)) = true ↔ g.2.any (·.eval a) = true := by
    simp only [List.any_eq_true]
    exact ⟨fun ⟨f,hf,ok⟩ => ⟨f,hf,by simpa only [eval_update (free.2 g hg f hf)] using ok⟩,
      fun ⟨f,hf,ok⟩ => ⟨f,hf,by simpa only [eval_update (free.2 g hg f hf)] using ok⟩⟩
  simp only [projectLeft,eval,Bool.and_eq_true,List.any_eq_true,List.mem_map,evalGroup]
  constructor
  · rintro ⟨⟨outside,base⟩,_,⟨g,hg,rfl⟩,branch,keep⟩
    obtain ⟨b,frame,hit⟩ := (restrictPool_exact v h.1 g.1 a).mp (List.any_eq_true.mpr branch)
    refine ⟨b,⟨(left b).mpr ⟨frame,outside⟩,?_⟩,g,hg,List.any_eq_true.mp hit,
      List.any_eq_true.mp ((right g hg b).mpr (List.any_eq_true.mpr keep))⟩
    simpa only [eval_update free.1] using base
  · rintro ⟨b,⟨base,other⟩,g,hg,hit,keep⟩
    obtain ⟨frame,outside⟩ := (left b).mp base
    refine ⟨⟨outside,?_⟩,_,⟨g,hg,rfl⟩,List.any_eq_true.mp ?_,
      List.any_eq_true.mp ((right g hg b).mp (List.any_eq_true.mpr keep))⟩
    · simpa only [eval_update free.1] using other
    · exact (restrictPool_exact v h.1 g.1 a).mpr ⟨b,frame,List.any_eq_true.mpr hit⟩

theorem projectLeft_compile_exact {p : Cut} {v : Nat} (hv : v ∈ p.2) (a : Nat → Bool) :
    eval (projectLeft (compile p,v)) a = true ↔
      ∃ b : Bool, evalFactor p.1 (Function.update a v b) = true := by
  simpa only [eval_compile] using projectLeft_exact (rightFree_compile hv) a

theorem projectLeft_poly : ComputableInPolyTime projectLeft (encPair encSplit encNat) encSplit := by
  let context := encPair encNat encCNF
  let input := encPair context encPhases
  let one := encPair input encCNF
  let v := (fst input encCNF).fst'.fst'
  let h := (fst input encCNF).fst'.snd'
  have combined := listAppend' h (snd input encCNF)
  have run (b : Bool) : ComputableInPolyTime
      (fun p : ((Nat × CNF Nat) × List (CNF Nat)) × CNF Nat => (p.1.1.2 ++ p.2).restrict p.1.1.1 b)
      one encCNF := TwoTerminal.restrict_poly.comp (combined.prod (v.prod (const b)))
  let branches (p : (Nat × CNF Nat) × List (CNF Nat)) (f : CNF Nat) :=
    [(p.1.2 ++ f).restrict p.1.1 false,(p.1.2 ++ f).restrict p.1.1 true]
  have branchesPoly : ComputableInPolyTime (fun p => branches p.1 p.2) one encPhases :=
    cons' (run false) (cons' (run true) (const []))
  have casesPoly : ComputableInPolyTime
      (fun p : (Nat × CNF Nat) × List (CNF Nat) => restrictPool p.1.1 p.1.2 p.2) input encPhases :=
    flatMapWithInput (f := branches) (snd context encPhases) branchesPoly
  let encGroup := encPair encPhases encPhases
  let arg := encPair encSplit encNat
  let pivot := snd encSplit encNat
  let base := (fst encSplit encNat).fst'
  let split := Rectangle.slice_poly.comp (base.fst'.prod (cons' pivot (const [])))
  let ctx := fst arg encGroup
  let group := snd arg encGroup
  have projected := casesPoly.comp (((pivot.prod split.fst').comp ctx).prod group.fst')
  have each : ComputableInPolyTime (fun q : (Split × Nat) × Group =>
      (restrictPool q.1.2 (Rectangle.slice [q.1.2] q.1.1.1.1).1 q.2.1,q.2.2)) (encPair arg encGroup) encGroup :=
    projected.prod group.snd'
  exact (split.snd'.prod base.snd').prod
    (mapWithInput (f := fun (p : Split × Nat) g =>
      (restrictPool p.2 (Rectangle.slice [p.2] p.1.1.1).1 g.1,g.2)) (fst encSplit encNat).snd' each)

end CanonicalResidual.PhaseJoin.Neighbourhood

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.projectLeft_compile_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.projectLeft_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.leftCount_iterate
