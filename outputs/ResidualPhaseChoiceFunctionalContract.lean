import ResidualPhaseChoicePairInput

/-! Substitute a menu whose selected value is determined by one other menu.
The determining menu keeps its existing literals, and all new tests filter
the existing pair table. The eliminated menu may have arbitrarily many
neighbors. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FunctionalContract

open Cslib.Logic.PL
open BinaryAffine (Lit blocked summary)
open BoundaryStates (Fits)

abbrev Arc := Domain × Domain

def determined (rel : Relation) (p r : Domain) : Bool :=
  (p.2 != r.2) && p.1.all fun a => r.1.all fun b => r.1.all fun c =>
    (b == c) || !(allowed rel (offer p a) (offer r b) && allowed rel (offer p a) (offer r c))

def pairs (rows : List Domain) : List Arc :=
  rows.flatMap fun p => rows.map (p,·)

def pick (s : State) : Option Arc :=
  (pairs s.1).find? fun q => determined s.2 q.1 q.2

def retain (rel : Relation) (q : Arc) (d : Domain) : Domain :=
  if d.2 == q.1.2 then restrict rel q.2 d else d

def keep (rel : Relation) (q : Arc) (e : Edge) : Bool :=
  !(e.1.1 == q.1.2 || e.2.1 == q.1.2) || joint rel q.2 e.1 e.2

def substitute (s : State) (q : Arc) : State :=
  ((others s.1 q.2).map (retain s.2 q),s.2.filter (keep s.2 q))

def advance (s : State) : State :=
  if emptyDomain s then s else (pick s).elim (ChoicePair.advance s) (substitute s)

def sweep (s : State) : State := advance^[s.1.length] s

def run (table rows : CNF Nat) : Option Bool :=
  if blocked table [] then some true else decideResidual (sweep (start table rows))

theorem determined_exact {rel : Relation} {p r : Domain} :
    determined rel p r = true ↔ p.2 ≠ r.2 ∧
      ∀ a ∈ p.1, ∀ b ∈ r.1, ∀ c ∈ r.1,
        allowed rel (offer p a) (offer r b) = true →
        allowed rel (offer p a) (offer r c) = true → b = c := by
  unfold determined
  simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨different,rule⟩
    refine ⟨different,?_⟩
    intro a ha b hb c hc left right
    simpa [left,right] using rule a ha b hb c hc
  · rintro ⟨different,rule⟩
    refine ⟨different,?_⟩
    intro a ha b hb c hc
    by_cases left : allowed rel (offer p a) (offer r b) = true
    · by_cases right : allowed rel (offer p a) (offer r c) = true
      · exact Or.inl (rule a ha b hb c hc left right)
      · simp [Bool.eq_false_iff.mpr right]
    · simp [Bool.eq_false_iff.mpr left]

theorem pick_exact {s : State} {q : Arc} (found : pick s = some q) :
    q.1 ∈ s.1 ∧ q.2 ∈ s.1 ∧ determined s.2 q.1 q.2 = true := by
  have functional := List.find?_some (l := pairs s.1) (p := fun q : Arc => determined s.2 q.1 q.2) found
  obtain ⟨_,hp,entry⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨_,hr,eq⟩ := List.mem_map.mp entry
  subst q
  exact ⟨hp,hr,functional⟩

theorem retain_id (rel : Relation) (q : Arc) (d : Domain) : (retain rel q d).2 = d.2 := by
  simp [retain, apply_ite Prod.snd, restrict]

theorem retain_sublist (rel : Relation) (q : Arc) (d : Domain) :
    (retain rel q d).1.Sublist d.1 := by
  unfold retain
  split
  · exact restrict_sublist ..
  · exact List.Sublist.refl _

theorem retain_mem {rel : Relation} {q : Arc} {d : Domain} {l : Lit} :
    l ∈ (retain rel q d).1 ↔ l ∈ d.1 ∧ (d.2 = q.1.2 → support rel q.2 (offer d l) = true) := by
  by_cases same : d.2 = q.1.2 <;> simp [retain,same,restrict]

theorem keep_symm (rel : Relation) (q : Arc) (a b : Choice) :
    keep rel q (a,b) = keep rel q (b,a) := by
  have swap : joint rel q.2 a b = joint rel q.2 b a :=
    List.any_congr rfl (fun _ => Bool.and_comm ..)
  unfold keep
  rw [swap,Bool.or_comm (a.1 == q.1.2) (b.1 == q.1.2)]

private theorem allowed_substitute {s : State} {q : Arc} {a b : Choice} :
    allowed (substitute s q).2 a b = true ↔ allowed s.2 a b = true ∧ keep s.2 q (a,b) = true := by
  simp only [substitute,allowed,Bool.and_eq_true,List.contains_iff_mem,List.mem_filter]
  constructor
  · exact fun ⟨⟨h,k⟩,⟨h',_⟩⟩ => ⟨⟨h,h'⟩,k⟩
  · exact fun ⟨⟨h,h'⟩,k⟩ => ⟨⟨h,k⟩,⟨h',(keep_symm _ _ _ _).symm ▸ k⟩⟩

theorem member_others {ds : List Domain} {r d : Domain} :
    d ∈ others ds r ↔ d ∈ ds ∧ d.2 ≠ r.2 := by
  simp [others]

theorem substitute_unique {s : State} {q : Arc} (unique : Unique s) : Unique (substitute s q) := by
  change (((others s.1 q.2).map (retain s.2 q)).map Prod.snd).Nodup
  rw [List.map_map]
  simp only [Function.comp_def,retain_id]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

theorem substitute_decreases {s : State} {q : Arc} (live : q.2 ∈ s.1) :
    (substitute s q).1.length < s.1.length := by
  change ((others s.1 q.2).map (retain s.2 q)).length < s.1.length
  rw [List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨q.2,live,by simp⟩

theorem substitute_exact {s : State} {p r : Domain} (unique : Unique s)
    (hp : p ∈ s.1) (hr : r ∈ s.1) (functional : determined s.2 p r = true) :
    Model (substitute s (p,r)) ↔ Model s := by
  obtain ⟨different,forced⟩ := determined_exact.mp functional
  let q : Arc := (p,r)
  let t := substitute s q
  have retained {d : Domain} (hd : d ∈ s.1) (away : d.2 ≠ r.2) : retain s.2 q d ∈ t.1 :=
    List.mem_map_of_mem (member_others.mpr ⟨hd,away⟩)
  constructor
  · rintro ⟨w,domains,links⟩
    have chosen (d : Domain) (hd : d ∈ s.1) (away : d.2 ≠ r.2) :
        w d.2 ∈ d.1 ∧ (d.2 = p.2 → support s.2 r (offer d (w d.2)) = true) := by
      apply (retain_mem (rel := s.2) (q := (p,r)) (d := d)).mp
      simpa only [retain_id] using domains _ (retained hd away)
    have paired (d e : Domain) (hd : d ∈ s.1) (he : e ∈ s.1) (da : d.2 ≠ r.2)
        (ea : e.2 ≠ r.2) (diff : d.2 ≠ e.2) :
        allowed t.2 (offer d (w d.2)) (offer e (w e.2)) = true := by
      have idiff : (retain s.2 q d).2 ≠ (retain s.2 q e).2 := by simpa only [retain_id] using diff
      have pair := links _ (retained hd da) _ (retained he ea) idiff
      simpa only [offer,retain_id] using pair
    obtain ⟨a,ha,side⟩ := List.any_eq_true.mp ((chosen p hp different).2 rfl)
    have fits (d : Domain) (hd : d ∈ s.1) (away : d.2 ≠ r.2) :
        allowed s.2 (offer r a) (offer d (w d.2)) = true := by
      by_cases atAnchor : p.2 = d.2
      · obtain rfl := eq_of_id unique hp hd atAnchor
        exact side
      · have edge := (allowed_substitute.mp (paired p d hp hd different away atAnchor)).2
        have yes : joint s.2 r (offer p (w p.2)) (offer d (w d.2)) = true := by
          simpa [keep,q,offer] using edge
        obtain ⟨b,hb,both⟩ := List.any_eq_true.mp yes
        obtain ⟨toP,toD⟩ := Bool.and_eq_true_iff.mp both
        have value := forced _ (chosen p hp different).1 a ha b hb
          (allowed_symm .. ▸ side) (allowed_symm .. ▸ toP)
        rwa [value]
    let v (i : Nat) := if i = r.2 then a else w i
    refine ⟨v,?_,?_⟩
    · intro d hd
      by_cases same : d.2 = r.2
      · obtain rfl := eq_of_id unique hd hr same
        simpa [v] using ha
      · simpa [v,same] using (chosen d hd same).1
    · intro d hd e he diff
      by_cases da : d.2 = r.2
      · obtain rfl := eq_of_id unique hd hr da
        simpa [v,Ne.symm diff] using fits e he (Ne.symm diff)
      · by_cases ea : e.2 = r.2
        · obtain rfl := eq_of_id unique he hr ea
          rw [allowed_symm]
          simpa [v,da] using fits d hd da
        · simpa [v,da,ea] using (allowed_substitute.mp (paired d e hd he da ea diff)).1
  · rintro ⟨w,domains,links⟩
    refine ⟨w,?_,?_⟩
    · intro d live
      change d ∈ (others s.1 r).map (retain s.2 q) at live
      obtain ⟨e,used,rfl⟩ := List.mem_map.mp live
      obtain ⟨he,away⟩ := member_others.mp used
      rw [retain_id]
      apply (retain_mem (rel := s.2) (q := (p,r)) (d := e)).mpr
      exact ⟨domains e he,fun _ => List.any_eq_true.mpr
        ⟨w r.2,domains r hr,links r hr e he away.symm⟩⟩
    · intro d hd e he diff
      change d ∈ (others s.1 r).map (retain s.2 q) at hd
      change e ∈ (others s.1 r).map (retain s.2 q) at he
      obtain ⟨d,dUsed,rfl⟩ := List.mem_map.mp hd
      obtain ⟨e,eUsed,rfl⟩ := List.mem_map.mp he
      obtain ⟨hd,da⟩ := member_others.mp dUsed
      obtain ⟨he,ea⟩ := member_others.mp eUsed
      have neq : d.2 ≠ e.2 := by simpa only [retain_id] using diff
      have keepBoth : joint s.2 r (offer d (w d.2)) (offer e (w e.2)) = true :=
        List.any_eq_true.mpr ⟨w r.2,domains r hr,Bool.and_eq_true_iff.mpr
          ⟨links r hr d hd da.symm,links r hr e he ea.symm⟩⟩
      have edge : keep s.2 q (offer d (w d.2),offer e (w e.2)) = true := by
        have h : joint s.2 q.2 (offer d (w d.2)) (offer e (w e.2)) = true := keepBoth
        simp only [keep,h,Bool.or_true]
      simpa only [offer,retain_id] using (allowed_substitute.mpr ⟨links d hd e he neq,edge⟩)

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  unfold advance
  split
  · exact ⟨unique,Iff.rfl⟩
  · cases h : pick s with
    | none => exact ChoicePair.advance_exact unique
    | some q =>
      obtain ⟨hp,hr,func⟩ := pick_exact h
      exact ⟨substitute_unique unique,substitute_exact unique hp hr func⟩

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
    (done : run (summary base names) rows = some b) : b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := summary base names
  have no := BinaryAffine.summary_blocks_iff width (names := names) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff width (names := names) (pins := []) (by simp)
  by_cases allBlocked : blocked table [] = true
  · have eq : b = true := by simpa [run,table,allBlocked] using done.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,core,_⟩ =>
      no.mp allBlocked ⟨a,core,by simp [Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr allBlocked)
    have hit : decideResidual (sweep (start table rows)) = some b := by
      change (if blocked table [] then some true else decideResidual (sweep (start table rows))) = some b at done
      rwa [ite_eq_right allBlocked] at done
    exact (residual_exact hit).trans
      (not_congr ((sweep_exact (start_unique table rows)).trans (start_exact width ⟨a,core⟩ scope)))

end CanonicalResidual.ProjectionWidth.ChoicePair.FunctionalContract
