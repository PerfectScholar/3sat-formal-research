import ResidualPhaseChoiceFunctionalContract

/-! An anchored elimination can have two possible witnesses. Any failure of
their intersection is detected by one or two other rows. The genuine ternary
test becomes a pair constraint when its result agrees across all locally
compatible choices of the anchor. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport

open Cslib.Logic.PL
open BinaryAffine (Lit)
open FunctionalContract (Arc)

def pool (rel : Relation) (r : Domain) (a : Choice) : Clause Nat :=
  (r.1.filter fun x => allowed rel (offer r x) a).dedup

def fits (rel : Relation) (a : Choice) (e : Edge) : Bool :=
  allowed rel a e.1 && allowed rel a e.2

def hasExtension (rel : Relation) (r : Domain) (a : Choice) (e : Edge) : Bool :=
  (pool rel r a).any fun x => fits rel (offer r x) e

def possible (rel : Relation) (q : Arc) (e : Edge) : Bool :=
  q.1.1.any fun a => fits rel (offer q.1 a) e && hasExtension rel q.2 (offer q.1 a) e

def outside (q : Arc) (a : Choice) : Bool := a.1 != q.1.2 && a.1 != q.2.2

def remote (q : Arc) (e : Edge) : Bool :=
  outside q e.1 && outside q e.2 && e.1.1 != e.2.1

def uniform (rel : Relation) (q : Arc) (e : Edge) : Bool :=
  !(remote q e && possible rel q e) || q.1.1.all fun a =>
    !fits rel (offer q.1 a) e || hasExtension rel q.2 (offer q.1 a) e

def living (ds : List Domain) (e : Edge) : Bool :=
  let cs := options ds
  cs.contains e.1 && cs.contains e.2

def eligible (s : State) (q : Arc) : Bool :=
  (q.1.2 != q.2.2) &&
  (q.1.1.all fun a => decide ((pool s.2 q.2 (offer q.1 a)).length ≤ 2)) &&
  s.2.all (fun e => !living s.1 e || uniform s.2 q e)

def keep (rel : Relation) (q : Arc) (e : Edge) : Bool :=
  FunctionalContract.keep rel q e && (!remote q e || possible rel q e)

def eliminate (s : State) (q : Arc) : State :=
  ((FunctionalContract.substitute s q).1,s.2.filter (keep s.2 q))

def pick (s : State) : Option Arc :=
  (FunctionalContract.pairs s.1).find? (eligible s)

def advance (s : State) : State :=
  if emptyDomain s then s else (pick s).elim (FunctionalContract.advance s) (eliminate s)

def sweep (s : State) : State := advance^[s.1.length] s

def run (table rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true else decideResidual (sweep (start table rows))

theorem pool_exact {rel : Relation} {r : Domain} {a : Choice} {x : Lit} :
    x ∈ pool rel r a ↔ x ∈ r.1 ∧ allowed rel (offer r x) a = true := by
  simp only [pool,List.mem_dedup,List.mem_filter]

theorem common_of_two {α β : Type} {values : List α} (short : values.length ≤ 2)
    (existsValue : ∃ a ∈ values, True) {P : β → α → Prop}
    (pairwise : ∀ d e, ∃ a ∈ values, P d a ∧ P e a) :
    ∃ a ∈ values, ∀ d, P d a := by
  by_contra! no
  cases values with
  | nil => simp at existsValue
  | cons x rest =>
    obtain ⟨d,missD⟩ := no x List.mem_cons_self
    cases rest with
    | nil =>
      obtain ⟨w,hw,takes,_⟩ := pairwise d d
      obtain rfl := List.mem_singleton.mp hw
      exact missD takes
    | cons y tail =>
      have nil : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at short
        omega
      subst tail
      obtain ⟨e,missE⟩ := no y (by simp)
      obtain ⟨w,hw,takesD,takesE⟩ := pairwise d e
      rcases List.mem_cons.mp hw with eq | eq
      · exact missD (eq ▸ takesD)
      · exact missE (List.mem_singleton.mp eq ▸ takesE)

private theorem fits_swap (rel : Relation) (a b c : Choice) : fits rel a (b,c) = fits rel a (c,b) :=
  Bool.and_comm ..

private theorem extends_swap (rel : Relation) (r : Domain) (a b c : Choice) :
    hasExtension rel r a (b,c) = hasExtension rel r a (c,b) :=
  List.any_congr rfl (fun x => fits_swap rel (offer r x) b c)

private theorem possible_swap (rel : Relation) (q : Arc) (b c : Choice) :
    possible rel q (b,c) = possible rel q (c,b) := by
  apply List.any_congr rfl
  intro a
  rw [fits_swap rel (offer q.1 a) b c,extends_swap rel q.2 (offer q.1 a) b c]

private theorem remote_exact {q : Arc} {b c : Choice} :
    remote q (b,c) = true ↔
      ((b.1 ≠ q.1.2 ∧ b.1 ≠ q.2.2) ∧ (c.1 ≠ q.1.2 ∧ c.1 ≠ q.2.2)) ∧ b.1 ≠ c.1 := by
  simp [remote,outside]

private theorem keep_swap (rel : Relation) (q : Arc) (b c : Choice) :
    keep rel q (b,c) = keep rel q (c,b) := by
  have remoteSwap : remote q (b,c) = remote q (c,b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [remote_exact]
    exact ⟨fun ⟨⟨h,k⟩,d⟩ => ⟨⟨k,h⟩,d.symm⟩,fun ⟨⟨h,k⟩,d⟩ => ⟨⟨k,h⟩,d.symm⟩⟩
  unfold keep
  rw [FunctionalContract.keep_symm rel q b c,possible_swap rel q b c,remoteSwap]

private theorem allowed_eliminate {s : State} {q : Arc} {b c : Choice} :
    allowed (eliminate s q).2 b c = true ↔ allowed s.2 b c = true ∧ keep s.2 q (b,c) = true := by
  simp only [eliminate,allowed,Bool.and_eq_true,List.contains_iff_mem,List.mem_filter]
  exact ⟨fun ⟨⟨h,k⟩,⟨h',_⟩⟩ => ⟨⟨h,h'⟩,k⟩,
    fun ⟨⟨h,h'⟩,k⟩ => ⟨⟨h,k⟩,⟨h',(keep_swap _ _ _ _).symm ▸ k⟩⟩⟩

private theorem uniform_extension {rel : Relation} {q : Arc} {b c : Choice} {a : Lit}
    (rule : uniform rel q (b,c) = true) (remotePair : remote q (b,c) = true)
    (pass : possible rel q (b,c) = true) (ha : a ∈ q.1.1)
    (fit : fits rel (offer q.1 a) (b,c) = true) :
    hasExtension rel q.2 (offer q.1 a) (b,c) = true := by
  have valid : (q.1.1.all fun a => !fits rel (offer q.1 a) (b,c) ||
      hasExtension rel q.2 (offer q.1 a) (b,c)) = true := by
    simpa [uniform,remotePair,pass] using rule
  simpa [fit] using List.all_eq_true.mp valid a ha

theorem pick_exact {s : State} {q : Arc} (found : pick s = some q) :
    q.1 ∈ s.1 ∧ q.2 ∈ s.1 ∧ eligible s q = true := by
  have rule := List.find?_some (l := FunctionalContract.pairs s.1) (p := eligible s) found
  obtain ⟨_,hp,used⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp used
  exact ⟨hp,hr,rule⟩

theorem eliminate_exact {s : State} {p r : Domain} (unique : Unique s)
    (hp : p ∈ s.1) (hr : r ∈ s.1) (rule : eligible s (p,r) = true) :
    Model (eliminate s (p,r)) ↔ Model s := by
  let q : Arc := (p,r)
  let t := eliminate s q
  obtain ⟨⟨different,short⟩,allUniform⟩ := Bool.and_eq_true_iff.mp rule |>.imp Bool.and_eq_true_iff.mp id
  have sep : p.2 ≠ r.2 := bne_iff_ne.mp different
  have retained {d : Domain} (hd : d ∈ s.1) (away : d.2 ≠ r.2) :
      FunctionalContract.retain s.2 q d ∈ t.1 :=
    List.mem_map_of_mem (FunctionalContract.member_others.mpr ⟨hd,away⟩)
  let otherRows := {d : Domain // d ∈ s.1 ∧ d.2 ≠ r.2}
  constructor
  · rintro ⟨w,domains,links⟩
    let a := offer p (w p.2)
    let values := pool s.2 r a
    let position (d : otherRows) := offer d.1 (w d.1.2)
    have chosen (d : otherRows) :
        w d.1.2 ∈ d.1.1 ∧ (d.1.2 = p.2 → support s.2 r (position d) = true) := by
      apply (FunctionalContract.retain_mem (rel := s.2) (q := q) (d := d.1)).mp
      simpa only [FunctionalContract.retain_id] using domains _ (retained d.2.1 d.2.2)
    have paired (d e : otherRows) (diff : d.1.2 ≠ e.1.2) :
        allowed t.2 (position d) (position e) = true := by
      have idiff : (FunctionalContract.retain s.2 q d.1).2 ≠ (FunctionalContract.retain s.2 q e.1).2 := by
        simpa only [FunctionalContract.retain_id] using diff
      have pair := links _ (retained d.2.1 d.2.2) _ (retained e.2.1 e.2.2) idiff
      simpa only [position,offer,FunctionalContract.retain_id] using pair
    let anchor : otherRows := ⟨p,hp,sep⟩
    have aMem : w p.2 ∈ p.1 := (chosen anchor).1
    have nonempty : ∃ x ∈ values, True := by
      obtain ⟨x,hx,edge⟩ := List.any_eq_true.mp ((chosen anchor).2 rfl)
      exact ⟨x,pool_exact.mpr ⟨hx,edge⟩,trivial⟩
    have close (d : otherRows) : ∃ x ∈ values, allowed s.2 (offer r x) (position d) = true := by
      by_cases eq : p.2 = d.1.2
      · have row := eq_of_id unique hp d.2.1 eq
        obtain ⟨x,hx,_⟩ := nonempty
        exact ⟨x,hx,by simpa only [position,← row] using (pool_exact.mp hx).2⟩
      · have edge := (allowed_eliminate.mp (paired anchor d eq)).2
        have joined : joint s.2 r a (position d) = true := by
          simpa [keep,FunctionalContract.keep,q,anchor,position,offer,a] using (Bool.and_eq_true_iff.mp edge).1
        obtain ⟨x,hx,tests⟩ := List.any_eq_true.mp joined
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp tests
        exact ⟨x,pool_exact.mpr ⟨hx,left⟩,right⟩
    have allPairs (d e : otherRows) :
        ∃ x ∈ values, allowed s.2 (offer r x) (position d) = true ∧
          allowed s.2 (offer r x) (position e) = true := by
      by_cases da : d.1.2 = p.2
      · have row := eq_of_id unique d.2.1 hp da
        obtain ⟨x,hx,he⟩ := close e
        exact ⟨x,hx,by simpa only [position,row] using (pool_exact.mp hx).2,he⟩
      · by_cases ea : e.1.2 = p.2
        · have row := eq_of_id unique e.2.1 hp ea
          obtain ⟨x,hx,hd⟩ := close d
          exact ⟨x,hx,hd,by simpa only [position,row] using (pool_exact.mp hx).2⟩
        · by_cases same : d.1.2 = e.1.2
          · have row := eq_of_id unique d.2.1 e.2.1 same
            obtain ⟨x,hx,hd⟩ := close d
            exact ⟨x,hx,hd,by simpa only [position,← row] using hd⟩
          · have rem : remote q (position d,position e) = true :=
              remote_exact.mpr ⟨⟨⟨da,d.2.2⟩,⟨ea,e.2.2⟩⟩,same⟩
            obtain ⟨old,preserved⟩ := allowed_eliminate.mp (paired d e same)
            have pass : possible s.2 q (position d,position e) = true := by
              simpa [rem] using (Bool.and_eq_true_iff.mp preserved).2
            have used := (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp old).1)
            have active : living s.1 (position d,position e) = true := Bool.and_eq_true_iff.mpr
              ⟨List.contains_iff_mem.mpr (offer_mem d.2.1 (chosen d).1),
                List.contains_iff_mem.mpr (offer_mem e.2.1 (chosen e).1)⟩
            have uniformHere : uniform s.2 q (position d,position e) = true := by
              simpa [active] using List.all_eq_true.mp allUniform _ used
            have withD := (allowed_eliminate.mp (paired anchor d (Ne.symm da))).1
            have withE := (allowed_eliminate.mp (paired anchor e (Ne.symm ea))).1
            have hit := uniform_extension uniformHere rem pass aMem (Bool.and_eq_true_iff.mpr ⟨withD,withE⟩)
            obtain ⟨x,hx,both⟩ := List.any_eq_true.mp hit
            exact ⟨x,hx,Bool.and_eq_true_iff.mp both⟩
    have atMostTwo : values.length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp short _ aMem)
    obtain ⟨x,hx,joins⟩ := common_of_two atMostTwo nonempty allPairs
    have fit (d : Domain) (hd : d ∈ s.1) (away : d.2 ≠ r.2) :=
      joins (⟨d,hd,away⟩ : otherRows)
    let v (i : Nat) := if i = r.2 then x else w i
    refine ⟨v,?_,?_⟩
    · intro d hd
      by_cases same : d.2 = r.2
      · obtain rfl := eq_of_id unique hd hr same
        simpa [v] using (pool_exact.mp hx).1
      · simpa [v,same] using (chosen ⟨d,hd,same⟩).1
    · intro d hd e he diff
      by_cases da : d.2 = r.2
      · obtain rfl := eq_of_id unique hd hr da
        simpa [v,Ne.symm diff,position] using fit e he diff.symm
      · by_cases ea : e.2 = r.2
        · obtain rfl := eq_of_id unique he hr ea
          rw [allowed_symm]
          simpa [v,da,position] using fit d hd da
        · simpa [v,da,ea,position] using (allowed_eliminate.mp (paired ⟨d,hd,da⟩ ⟨e,he,ea⟩ diff)).1
  · rintro ⟨w,domains,links⟩
    refine ⟨w,?_,?_⟩
    · intro d live
      change d ∈ (others s.1 r).map (FunctionalContract.retain s.2 q) at live
      obtain ⟨e,used,rfl⟩ := List.mem_map.mp live
      obtain ⟨he,away⟩ := FunctionalContract.member_others.mp used
      rw [FunctionalContract.retain_id]
      apply (FunctionalContract.retain_mem (rel := s.2) (q := q) (d := e)).mpr
      exact ⟨domains e he,fun _ => List.any_eq_true.mpr
        ⟨w r.2,domains r hr,links r hr e he away.symm⟩⟩
    · intro d hd e he diff
      change d ∈ (others s.1 r).map (FunctionalContract.retain s.2 q) at hd
      change e ∈ (others s.1 r).map (FunctionalContract.retain s.2 q) at he
      obtain ⟨d,dUsed,rfl⟩ := List.mem_map.mp hd
      obtain ⟨e,eUsed,rfl⟩ := List.mem_map.mp he
      obtain ⟨hd,da⟩ := FunctionalContract.member_others.mp dUsed
      obtain ⟨he,ea⟩ := FunctionalContract.member_others.mp eUsed
      have neq : d.2 ≠ e.2 := by simpa only [FunctionalContract.retain_id] using diff
      let b := offer d (w d.2)
      let c := offer e (w e.2)
      have rd : allowed s.2 (offer r (w r.2)) b = true := links r hr d hd da.symm
      have re : allowed s.2 (offer r (w r.2)) c = true := links r hr e he ea.symm
      have keepBoth : joint s.2 q.2 b c = true :=
        List.any_eq_true.mpr ⟨w r.2,domains r hr,Bool.and_eq_true_iff.mpr ⟨rd,re⟩⟩
      have remoteStep : (!remote q (b,c) || possible s.2 q (b,c)) = true := by
        by_cases rem : remote q (b,c) = true
        · obtain ⟨⟨⟨dp,_⟩,⟨ep,_⟩⟩,_⟩ := remote_exact.mp rem
          have pass : possible s.2 q (b,c) = true := List.any_eq_true.mpr
            ⟨w p.2,domains p hp,Bool.and_eq_true_iff.mpr
              ⟨Bool.and_eq_true_iff.mpr ⟨links p hp d hd dp.symm,links p hp e he ep.symm⟩,
                List.any_eq_true.mpr ⟨w r.2,pool_exact.mpr ⟨domains r hr,links r hr p hp sep.symm⟩,
                  Bool.and_eq_true_iff.mpr ⟨rd,re⟩⟩⟩⟩
          simp [pass]
        · simp [Bool.eq_false_iff.mpr rem]
      have edge : keep s.2 q (b,c) = true := by
        simp only [keep,FunctionalContract.keep,keepBoth,remoteStep,Bool.or_true,Bool.and_self]
      have pair := allowed_eliminate.mpr ⟨links d hd e he neq,edge⟩
      simpa only [b,c,offer,FunctionalContract.retain_id] using pair

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  unfold advance
  split
  · exact ⟨unique,Iff.rfl⟩
  · cases h : pick s with
    | none => exact FunctionalContract.advance_exact unique
    | some q =>
      obtain ⟨hp,hr,rule⟩ := pick_exact h
      exact ⟨FunctionalContract.substitute_unique unique,eliminate_exact unique hp hr rule⟩

theorem sweep_exact {s : State} (unique : Unique s) : Model (sweep s) ↔ Model s := by
  have iter (n : Nat) (t : State) (good : Unique t) : Model (advance^[n] t) ↔ Model t := by
    induction n generalizing t with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih _ (advance_exact good).1).trans (advance_exact good).2
  exact iter _ s unique

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows) {b : Bool}
    (done : run (BinaryAffine.summary base names) rows = some b) : b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base names
  have no := BinaryAffine.summary_blocks_iff width (names := names) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff width (names := names) (pins := []) (by simp)
  by_cases allBlocked : BinaryAffine.blocked table [] = true
  · have eq : b = true := by simpa [run,table,allBlocked] using done.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,core,_⟩ =>
      no.mp allBlocked ⟨a,core,by simp [BoundaryStates.Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr allBlocked)
    have hit : decideResidual (sweep (start table rows)) = some b := by
      change (if BinaryAffine.blocked table [] then some true else decideResidual (sweep (start table rows))) = some b at done
      rwa [ite_eq_right allBlocked] at done
    exact (residual_exact hit).trans
      (not_congr ((sweep_exact (start_unique table rows)).trans (start_exact width ⟨a,core⟩ scope)))

end CanonicalResidual.ProjectionWidth.ChoicePair.TwoSupport
