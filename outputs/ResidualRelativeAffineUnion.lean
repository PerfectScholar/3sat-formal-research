import ResidualSharedXORTwoSAT

/-! Recognize and encode an affine union of two live terms relative to an affine board. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineClauseLearning (pin pin_exact)
open AffineClauseVolume (opposite)
open PrivateXORProjection (Loads)

abbrev Term := Clause Nat
abbrev Probe := (Equations × Term) × Literal Nat
abbrev Pair := Equations × (Term × Term)
abbrev Emit := Probe × Term

def TermHolds (t : Term) (a : Assignment) : Prop := ∀ l ∈ t, a l.1 = l.2

theorem term_pins (t : Term) (a : Assignment) : (Propagation.pins t).Holds a ↔ TermHolds t a := by
  simp only [Propagation.pins_exact,TermHolds,Literal.eval_eq_true_iff]

def WithTerm (F : Equations) (t : Term) (a : Assignment) : Prop := F.Holds a ∧ TermHolds t a

theorem withTerm_eqs (F : Equations) (t : Term) (a : Assignment) : (Propagation.pins t ++ F).Holds a ↔ WithTerm F t a := by
  have parts : (Propagation.pins t ++ F).Holds a ↔ (Propagation.pins t).Holds a ∧ F.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  rw [parts,term_pins,WithTerm,and_comm]

def forces (p : Probe) : Bool := AffineWidthTwo.implies (Propagation.pins p.1.2 ++ p.1.1,pin p.2)

theorem forces_exact (F : Equations) (t : Term) (l : Literal Nat) : forces ((F,t),l) = true ↔
    ∀ a : Assignment, WithTerm F t a → a l.1 = l.2 := by
  simp only [forces,AffineWidthTwo.implies_exact,withTerm_eqs,AffineClauseVolume.pin_holds]

def fixed (p : Probe) : Bool := forces p || forces (p.1,opposite p.2)

def contained (p : Pair) : Bool := p.2.2.all fun l => forces ((p.1,p.2.1),l)

def determines (p : Pair) : Bool := p.2.2.all fun l => fixed ((p.1,p.2.1),l)

theorem contained_exact (F : Equations) (a b : Term) : contained (F,(a,b)) = true ↔
    ∀ x : Assignment, WithTerm F a x → TermHolds b x := by
  simp only [contained,List.all_eq_true,forces_exact,TermHolds]
  exact ⟨fun found x model l hl => found l hl x model,fun found l hl x model => found x model l hl⟩

theorem same_value {F : Equations} {t : Term} {l : Literal Nat} (found : fixed ((F,t),l) = true)
    {a b : Assignment} (ha : WithTerm F t a) (hb : WithTerm F t b) : a l.1 = b l.1 := by
  rcases Bool.or_eq_true_iff.mp found with on | off
  · exact ((forces_exact F t l).mp on a ha).trans ((forces_exact F t l).mp on b hb).symm
  · exact ((forces_exact F t (opposite l)).mp off a ha).trans ((forces_exact F t (opposite l)).mp off b hb).symm

def link (p : Literal Nat × Literal Nat) : Eqn := ⟨[p.1.1,p.2.1],p.1.2 ^^ p.2.2⟩

theorem link_exact (l p : Literal Nat) (a : Assignment) : (link (l,p)).Holds a ↔
    (a l.1 = l.2 ↔ a p.1 = p.2) := by
  have bits (w x y z : Bool) : ((w ^^ x) = (y ^^ z)) ↔ (w = y ↔ x = z) := by
    cases w <;> cases x <;> cases y <;> cases z <;> decide
  change a l.1 + (a p.1 + 0) = (l.2 ^^ p.2) ↔ _
  rw [add_zero,Bool.add_eq_xor]
  exact bits (a l.1) (a p.1) l.2 p.2

def emit (x : Emit) : Equations :=
  x.2.map fun l => if forces (x.1.1,l) then pin l else link (l,x.1.2)

private theorem opposite_of_miss {F : Equations} {t : Term} {l : Literal Nat}
    (isFixed : fixed ((F,t),l) = true) (miss : forces ((F,t),l) = false) {a : Assignment} (model : WithTerm F t a) :
    a l.1 = !l.2 := by
  obtain left | right := Bool.or_eq_true_iff.mp isFixed
  · exact Bool.noConfusion (left.symm.trans miss)
  · exact (forces_exact _ _ _).mp right a model

private theorem term_mixed {F : Equations} {L R : Term} (LR : determines (F,(L,R)) = true)
    {a b c : Assignment} (ha : F.Holds a) (hL : WithTerm F L b) (hR : WithTerm F R c)
    (agree : ∀ l ∈ L, a l.1 = c l.1) : TermHolds R a := by
  let d : Assignment := fun v => a v + c v + b v
  have hd : WithTerm F L d := by
    refine ⟨AffineWidthTwo.mix3 ha hR.1 hL.1,?_⟩
    intro l hl
    change a l.1 + c l.1 + b l.1 = l.2
    rw [agree l hl,← hL.2 l hl]
    cases c l.1 <;> cases b l.1 <;> decide
  intro l hl
  have same := same_value (List.all_eq_true.mp LR l hl) hd hL
  change a l.1 + c l.1 + b l.1 = b l.1 at same
  have eq : a l.1 = c l.1 := by
    cases h₁ : a l.1 <;> cases h₂ : c l.1 <;> cases h₃ : b l.1 <;> simp [h₁,h₂,h₃,Bool.add_eq_xor] at same ⊢
  exact eq.trans (hR.2 l hl)

private theorem emit_exact {F : Equations} {L R : Term} {p : Literal Nat}
    (hp : p ∈ L) (pivot : forces ((F,R),p) = false)
    (LR : determines (F,(L,R)) = true) (RL : determines (F,(R,L)) = true)
    (aL aR : Assignment) (hL : WithTerm F L aL) (hR : WithTerm F R aR) {a : Assignment} (ha : F.Holds a) :
    (emit (((F,R),p),L)).Holds a ↔ TermHolds L a ∨ TermHolds R a := by
  have data : (emit (((F,R),p),L)).Holds a ↔ ∀ l ∈ L,
      if forces ((F,R),l) then a l.1 = l.2 else (a l.1 = l.2 ↔ a p.1 = p.2) := by
    simp only [emit,AffineSystem.Holds,List.forall_mem_map]
    apply forall_congr'
    intro l
    apply imp_congr_right
    intro _
    by_cases eq : forces ((F,R),l) = true <;>
      simp [eq,AffineClauseVolume.pin_holds,link_exact]
  rw [data]
  constructor
  · intro every
    by_cases on : a p.1 = p.2
    · apply Or.inl
      intro l hl
      have fact := every l hl
      by_cases eq : forces ((F,R),l) = true
      · simpa [eq] using fact
      · exact (show a l.1 = l.2 ↔ a p.1 = p.2 from by simpa [eq] using fact).mpr on
    · apply Or.inr
      apply term_mixed LR ha hL hR
      intro l hl
      have fact := every l hl
      cases eq : forces ((F,R),l) with
      | false =>
        have off : a l.1 ≠ l.2 := by
          intro impossible
          exact on ((show a l.1 = l.2 ↔ a p.1 = p.2 from by simpa [eq] using fact).mp impossible)
        have sign := opposite_of_miss (List.all_eq_true.mp RL l hl) eq hR
        cases h : a l.1 <;> cases k : l.2 <;> simp [h,k] at off sign ⊢ <;> assumption
      | true => exact (show a l.1 = l.2 from by simpa [eq] using fact).trans ((forces_exact _ _ _).mp eq aR hR).symm
  · rintro (left | right) l hl
    · by_cases eq : forces ((F,R),l) = true
      · simpa [eq] using left l hl
      · simp [eq,left l hl,left p hp]
    · cases eq : forces ((F,R),l) with
      | true => simpa [eq] using (forces_exact _ _ _).mp eq a ⟨ha,right⟩
      | false =>
        have off := opposite_of_miss (List.all_eq_true.mp RL l hl) eq ⟨ha,right⟩
        have pivotOff := opposite_of_miss (List.all_eq_true.mp RL p hp) pivot ⟨ha,right⟩
        simp [off,pivotOff]

def pair (p : Pair) : Option Equations :=
  let F := p.1
  let L := p.2.1
  let R := p.2.2
  if contained (F,(L,R)) then some (Propagation.pins R)
  else if contained (F,(R,L)) then some (Propagation.pins L)
  else if determines (F,(L,R)) && determines (F,(R,L)) then
    (L.find? (fun l => !forces ((F,R),l))).map fun l => emit (((F,R),l),L)
  else none

theorem pair_row_bound {F : Equations} {L R : Term} {G : Equations} (hit : pair (F,(L,R)) = some G) :
    G.length ≤ max L.length R.length := by
  unfold pair at hit
  dsimp only at hit
  split at hit
  · cases hit
    simpa only [Propagation.pins,List.length_map] using Nat.le_max_right L.length R.length
  · split at hit
    · cases hit
      simpa only [Propagation.pins,List.length_map] using Nat.le_max_left L.length R.length
    · split at hit
      · cases h : L.find? (fun l => !forces ((F,R),l)) with
        | none => simp [h] at hit
        | some l =>
          simp only [h,Option.map_some,Option.some.injEq] at hit
          rw [← hit]
          simpa only [emit,List.length_map] using Nat.le_max_left L.length R.length
      · cases hit

theorem pair_exact {F : Equations} {L R : Term} {G : Equations} (hits : pair (F,(L,R)) = some G)
    (leftLive : ∃ a : Assignment, WithTerm F L a) (rightLive : ∃ a : Assignment, WithTerm F R a)
    {a : Assignment} (h : F.Holds a) : G.Holds a ↔ TermHolds L a ∨ TermHolds R a := by
  by_cases LR : contained (F,(L,R)) = true
  · have eq : Propagation.pins R = G := by simpa only [pair,LR,ite_true,Option.some.injEq] using hits
    rw [← eq,term_pins]
    exact ⟨Or.inr,fun cases => cases.elim (fun yes => (contained_exact F L R).mp LR a ⟨h,yes⟩) id⟩
  · by_cases RL : contained (F,(R,L)) = true
    · have eq : Propagation.pins L = G := by simpa [pair,LR,RL] using hits
      rw [← eq,term_pins]
      exact ⟨Or.inl,fun cases => cases.elim id (fun yes => (contained_exact F R L).mp RL a ⟨h,yes⟩)⟩
    · by_cases directions : (determines (F,(L,R)) && determines (F,(R,L))) = true
      · obtain ⟨dl,dr⟩ := Bool.and_eq_true_iff.mp directions
        cases pick : L.find? (fun l => !forces ((F,R),l)) with
        | none => simp [pair,LR,RL,dl,dr,pick] at hits
        | some p =>
          have eq : emit (((F,R),p),L) = G := by simpa [pair,LR,RL,dl,dr,pick] using hits
          have no := List.find?_some (p := fun l => !forces ((F,R),l)) pick
          have off : forces ((F,R),p) = false := by rwa [Bool.not_eq_true'] at no
          obtain ⟨v,hv⟩ := leftLive
          obtain ⟨w,hw⟩ := rightLive
          rw [← eq]
          exact emit_exact (List.mem_of_find?_eq_some pick) off dl dr v w hv hw h
      · have no : pair (F,(L,R)) = none := by
          simp only [pair,ite_eq_right LR,ite_eq_right RL,ite_eq_right directions]
        rw [no] at hits
        cases hits

def AffineRelative (F : Equations) (L R : Term) : Prop := ∃ G : Equations, ∀ a : Assignment,
  F.Holds a → (G.Holds a ↔ TermHolds L a ∨ TermHolds R a)

private theorem determined_if_affine {F : Equations} {L R : Term} {G : Equations}
    (law : ∀ a : Assignment, F.Holds a → (G.Holds a ↔ TermHolds L a ∨ TermHolds R a))
    (notContained : contained (F,(L,R)) ≠ true) : determines (F,(R,L)) = true := by
  have notAll := (not_congr (contained_exact F L R)).mp notContained
  push Not at notAll
  obtain ⟨a,holdsL,absentR⟩ := notAll
  apply List.all_eq_true.mpr
  intro l hl
  by_contra unknown
  have notForced (m : Literal Nat) (no : forces ((F,R),m) ≠ true) :
      ∃ b : Assignment, WithTerm F R b ∧ b m.1 ≠ m.2 := by
    have denied := (not_congr (forces_exact F R m)).mp no
    push Not at denied
    exact denied
  obtain ⟨b,hb,off⟩ := notForced l (fun yes => unknown (Bool.or_eq_true_iff.mpr (Or.inl yes)))
  obtain ⟨c,hc,off'⟩ := notForced (opposite l) (fun yes => unknown (Bool.or_eq_true_iff.mpr (Or.inr yes)))
  have on : c l.1 = l.2 := by
    change c l.1 ≠ !l.2 at off'
    cases x : c l.1 <;> cases s : l.2 <;> simp [x,s] at off' ⊢
  let d : Assignment := fun v => a v + b v + c v
  have hF : F.Holds d := AffineWidthTwo.mix3 holdsL.1 hb.1 hc.1
  have hG : G.Holds d := AffineWidthTwo.mix3 ((law a holdsL.1).mpr (Or.inl holdsL.2))
    ((law b hb.1).mpr (Or.inr hb.2)) ((law c hc.1).mpr (Or.inr hc.2))
  rcases (law d hF).mp hG with left | right
  · have bit := left l hl
    change a l.1 + b l.1 + c l.1 = l.2 at bit
    rw [holdsL.2 l hl,on] at bit
    cases x : b l.1 <;> cases y : l.2 <;> simp [x,y,Bool.add_eq_xor] at bit off
  · apply absentR
    intro q hq
    have hit := right q hq
    change a q.1 + b q.1 + c q.1 = q.2 at hit
    rw [hb.2 q hq,hc.2 q hq] at hit
    cases x : a q.1 <;> cases y : q.2 <;> simp [x,y,Bool.add_eq_xor] at hit ⊢

theorem pair_complete {F : Equations} {L R : Term} (represented : AffineRelative F L R) : (pair (F,(L,R))).isSome = true := by
  obtain ⟨G,law⟩ := represented
  by_cases LR : contained (F,(L,R)) = true
  · simp [pair,LR]
  · by_cases RL : contained (F,(R,L)) = true
    · simp [pair,LR,RL]
    · have dr := determined_if_affine law LR
      have dl := determined_if_affine (fun a ha => (law a ha).trans or_comm) RL
      cases choice : L.find? (fun l => !forces ((F,R),l)) with
      | some k => simp [pair,LR,RL,dl,dr,choice]
      | none =>
        exfalso
        apply RL
        apply List.all_eq_true.mpr
        intro l hl
        have miss := List.find?_eq_none.mp choice l hl
        cases h : forces ((F,R),l) <;> simp [h] at miss ⊢

theorem pair_recognizes (F : Equations) (L R : Term)
    (leftLive : ∃ a : Assignment, WithTerm F L a) (rightLive : ∃ a : Assignment, WithTerm F R a) :
    (pair (F,(L,R))).isSome = true ↔ AffineRelative F L R := by
  refine ⟨?_,pair_complete⟩
  intro yes
  cases h : pair (F,(L,R)) with
  | none => simp [h] at yes
  | some G => exact ⟨G,fun _ board => pair_exact h leftLive rightLive board⟩

open Binary (Terms live)

def dispatch (p : Equations × Terms) : Option Equations :=
  if p.2.isEmpty then some [⟨[],true⟩]
  else if decide (p.2.length = 1) then some (Propagation.pins (p.2.headD []))
  else if decide (p.2.length = 2) then pair (p.1,(p.2.headD [],p.2.getD 1 []))
  else none

def convert (p : Equations × Loads) : Option Equations := dispatch (p.1,live p)

private theorem viable_term {F : Equations} {f : Loads} {t : Term} (h : t ∈ live (F,f)) :
    ∃ a : Assignment, WithTerm F t a := by
  obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp ((List.mem_filter.mp (List.mem_dedup.mp h)).2)
  exact ⟨a,(withTerm_eqs F t a).mp ha⟩

theorem convert_exact {F : Equations} {f : Loads} {G : Equations} (hit : convert (F,f) = some G) {a : Assignment}
    (ha : F.Holds a) : G.Holds a ↔ PrivateXORProjection.factor f a = true := by
  rw [← Binary.live_exact f ha]
  let ts := live (F,f)
  have ok (t : Term) (ht : t ∈ ts) := viable_term ht
  change dispatch (F,ts) = some G at hit
  change G.Holds a ↔ Binary.TermsTrue ts a
  cases tsShape : ts with
  | nil =>
    have eq : [⟨[],true⟩] = G := by simpa [dispatch,tsShape] using hit
    rw [← eq]
    simp [AffineSystem.Holds,AffineEquation.Holds,Binary.TermsTrue]
  | cons l tl =>
    cases tl with
    | nil =>
      have eq : Propagation.pins l = G := by simpa [dispatch,tsShape] using hit
      rw [← eq,term_pins]
      simp [Binary.TermsTrue,TermHolds,Literal.eval_eq_true_iff]
    | cons r tr =>
      cases tr with
      | nil =>
        have left := ok l (by simp [tsShape])
        have right := ok r (by simp [tsShape])
        have reduced : pair (F,(l,r)) = some G := by simpa [dispatch,tsShape] using hit
        rw [pair_exact reduced left right ha]
        change (TermHolds l a ∨ TermHolds r a) ↔ ∃ t ∈ [l,r], ∀ k ∈ t, k.eval a = true
        simp only [Literal.eval_eq_true_iff,List.mem_cons,List.mem_nil_iff,or_false]
        constructor
        · rintro (left | right)
          · exact ⟨l,Or.inl rfl,left⟩
          · exact ⟨r,Or.inr rfl,right⟩
        · rintro ⟨t,(rfl | rfl),model⟩
          · exact Or.inl model
          · exact Or.inr model
      | cons z rest => simp [dispatch,tsShape] at hit

def ready (s : State) : Bool := s.2.all fun f => (convert (s.1.1,f)).isSome

def joined (s : State) : AffineDenialFusion.Query :=
  ((s.2.flatMap fun f => (convert (s.1.1,f)).getD []) ++ s.1.1,s.1.2)

theorem joined_exact {s : State} (found : ready s = true) (a : Assignment) :
    AffineUnitPropagation.Holds (joined s) a ↔ Holds s a := by
  have each (f : Loads) (hf : f ∈ s.2) : ∃ G, convert (s.1.1,f) = some G := by
    have good := List.all_eq_true.mp found f hf
    cases h : convert (s.1.1,f) with
    | none => simp [h] at good
    | some G => exact ⟨G,rfl⟩
  have models : (joined s).1.Holds a ↔ s.1.1.Holds a ∧
      ∀ f ∈ s.2, ((convert (s.1.1,f)).getD []).Holds a := by
    simp only [joined,AffineSystem.Holds,List.forall_mem_append,List.forall_mem_flatMap,and_comm]
  constructor
  · rintro ⟨F,C⟩
    obtain ⟨base,all⟩ := models.mp F
    refine ⟨⟨base,C⟩,fun f hf => ?_⟩
    obtain ⟨G,done⟩ := each f hf
    exact (convert_exact done base).mp (by simpa [done] using all f hf)
  · rintro ⟨⟨F,C⟩,all⟩
    refine ⟨models.mpr ⟨F,fun f hf => ?_⟩,C⟩
    obtain ⟨G,done⟩ := each f hf
    simpa [done] using (convert_exact done F).mpr (all f hf)

def decideJoined (s : State) : Option Bool := if ready s then AffineClauseVolume.solve (joined s) else none

theorem decideJoined_affine_only {s : State} (good : ready s = true) (empty : s.1.2 = []) :
    decideJoined s = some (XORSAT.solve (joined s).1) := by
  have noClauses : (joined s).2 = [] := empty
  unfold decideJoined AffineClauseVolume.solve
  rw [ite_eq_left good]
  cases XORSAT.solve (joined s).1 <;>
    simp [AffineClauseVolume.fits,AffineClauseVolume.partitioned,AffineClauseVolume.totalWeight,noClauses]

theorem decideJoined_exact {s : State} {b : Bool} (hit : decideJoined s = some b) : b = true ↔ Satisfiable s := by
  by_cases h : ready s = true
  · have localAnswer : AffineClauseVolume.solve (joined s) = some b := by simpa [decideJoined,h] using hit
    exact (AffineClauseVolume.solve_exact localAnswer).trans (exists_congr (joined_exact h))
  · simp [decideJoined,h] at hit

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.pair_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.pair_row_bound
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.pair_recognizes
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.decideJoined_affine_only
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.decideJoined_exact
