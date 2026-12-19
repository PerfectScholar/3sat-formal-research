import ResidualPhaseMixedNative
import ResidualHornOrientationNative
import ResidualProbeNative
import ResidualPhaseGuardCoverSymbolic

/-! Recognize the canonical ternary hull by simplifying each possible wide
witness before testing it for a Horn orientation. -/
namespace CanonicalResidual.ProjectionWidth.HornHull

open Cslib.Logic.PL Cslib.Complexity
open Unate (Phases model names emit clause_failed eval_flip consistent consistent_spec)
open Implicate (Binary pair)
open GuardCover.Symbolic (clause_false_iff)
open PhaseJoin.Cofactor.HornBlock.Orientation (Renamable decideHorn decideHorn_spec)

def hull (p : Phases) : CNF Nat := (emit (pair p)).filter consistent

private theorem failed_consistent {r : Clause Nat} {a : Nat → Bool} (bad : r.eval a = false) :
    consistent r = true := by
  apply (consistent_spec r).mpr
  intro l used flip
  have h := clause_failed.mp bad (Unate.flip l) flip
  rw [eval_flip,clause_failed.mp bad l used] at h
  contradiction

theorem hull_covers {p : Phases} (binary : Binary p) (a : Nat → Bool) :
    (hull p).eval a = true ↔ Covered 3 (names p) (model p) a := by
  rw [← Mixed.emit_basis_covers binary,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro sat r hr
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have ok := sat r (List.mem_filter.mpr ⟨hr,failed_consistent bad⟩)
    rw [bad] at ok
    contradiction
  · intro sat r hr
    exact sat r (List.mem_filter.mp hr).1

theorem hull_width {p : Phases} (binary : Binary p) : ∀ r ∈ hull p, r.length ≤ 3 := by
  intro r hr
  obtain ⟨u,hu,tail⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
  have hU := Implicate.pair_width binary false u hu
  have hV := Implicate.pair_width binary true v (List.mem_filter.mp hv).1
  exact (Unate.shortPair_spec hU.1 hV.1 hU.2.1 hV.2.1).mp (List.mem_filter.mp hv).2

def worthy (r : Clause Nat) : Bool := decide (3 < r.length) && consistent r

def pins (p : Phases) : CNF Nat :=
  ((PairProjection.disjoin p.1 p.2).map List.dedup).filter worthy

private theorem mem_pins {p : Phases} {r : Clause Nat} :
    r ∈ pins p ↔ ∃ u ∈ p.1, ∃ v ∈ p.2, (u ++ v).dedup = r ∧ worthy r = true := by
  simp only [pins,PairProjection.disjoin,CrossingProjection.resolve,List.mem_filter,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩,good⟩
    exact ⟨u,hu,v,hv,rfl,good⟩
  · rintro ⟨u,hu,v,hv,rfl,good⟩
    exact ⟨⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩,good⟩

theorem pins_count (p : Phases) : (pins p).length ≤ p.1.length * p.2.length := by
  have n := List.length_filter_le worthy ((PairProjection.disjoin p.1 p.2).map List.dedup)
  simpa only [pins,List.length_map,PairProjection.disjoin_length] using n

theorem pins_width {p : Phases} (binary : Binary p) : ∀ r ∈ pins p, r.length = 4 := by
  intro r hr
  obtain ⟨u,hu,v,hv,rfl,good⟩ := mem_pins.mp hr
  have gt := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
  have le := (List.dedup_sublist (u ++ v)).length_le
  have a := binary.1 u hu
  have b := binary.2 v hv
  rw [List.length_append] at le
  omega

private theorem short_denies {p : Phases} {u v : Clause Nat} (hu : u ∈ p.1) (hv : v ∈ p.2)
    {a : Nat → Bool} (bad : Clause.eval a (u ++ v).dedup = false)
    (h : Covered 3 (names p) (model p) a) : 3 < (u ++ v).dedup.length := by
  by_contra! small
  let xs := (u ++ v).dedup.map Prod.fst
  have scope : xs ⊆ names p := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp (List.mem_dedup.mp hl) with left | right
    · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨u,hu,l.2,left⟩))
    · exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨v,hv,l.2,right⟩))
  obtain ⟨b,hb,agree⟩ := h xs (by simpa [xs] using small) scope
  have still (l : Literal Nat) (inRow : l ∈ u ++ v) : l.eval b = false := by
    have values := agree l.1 (List.mem_map_of_mem (List.mem_dedup.mpr inRow))
    simpa only [Literal.eval,values] using clause_failed.mp bad l (List.mem_dedup.mpr inRow)
  rcases hb with good | good
  · have row := (CNF.eval_eq_true_iff ..).mp good u hu
    have no : u.eval b = false := clause_failed.mpr fun l hl => still l (List.mem_append_left _ hl)
    rw [no] at row
    contradiction
  · have row := (CNF.eval_eq_true_iff ..).mp good v hv
    have no : v.eval b = false := clause_failed.mpr fun l hl => still l (List.mem_append_right _ hl)
    rw [no] at row
    contradiction

theorem hole_iff {p : Phases} (binary : Binary p) :
    (¬ Unate.WidthThree p) ↔ ∃ r ∈ pins p, ∃ a : Nat → Bool,
      (hull p).eval a = true ∧ r.eval a = false := by
  classical
  have basis := fun a => hull_covers binary a
  rw [Unate.WidthThree,representable_iff]
  constructor
  · intro incomplete
    push Not at incomplete
    obtain ⟨a,approx,falseBoth⟩ := incomplete
    have missU : p.1.eval a = false := Bool.eq_false_of_not_eq_true fun h => falseBoth (Or.inl h)
    have missV : p.2.eval a = false := Bool.eq_false_of_not_eq_true fun h => falseBoth (Or.inr h)
    obtain ⟨u,hu,badU⟩ := clause_false_iff.mp missU
    obtain ⟨v,hv,badV⟩ := clause_false_iff.mp missV
    have bad : Clause.eval a (u ++ v).dedup = false := clause_failed.mpr fun l hl =>
      (List.mem_append.mp (List.mem_dedup.mp hl)).elim (clause_failed.mp badU l) (clause_failed.mp badV l)
    have usable := Bool.and_eq_true_iff.mpr ⟨decide_eq_true (short_denies hu hv bad approx),failed_consistent bad⟩
    exact ⟨_,mem_pins.mpr ⟨u,hu,v,hv,rfl,usable⟩,a,(basis a).mpr approx,bad⟩
  · rintro ⟨r,hr,a,ok,bad⟩ complete
    obtain ⟨u,hu,v,hv,rfl,_⟩ := mem_pins.mp hr
    rcases complete a ((basis a).mp ok) with yes | yes
    · have h := (CNF.eval_eq_true_iff ..).mp yes u hu
      have no : u.eval a = false := clause_failed.mpr fun l hl =>
        clause_failed.mp bad l (List.mem_dedup.mpr (List.mem_append_left _ hl))
      rw [no] at h
      contradiction
    · have h := (CNF.eval_eq_true_iff ..).mp yes v hv
      have no : v.eval a = false := clause_failed.mpr fun l hl =>
        clause_failed.mp bad l (List.mem_dedup.mpr (List.mem_append_right _ hl))
      rw [no] at h
      contradiction

def surviving (r c : Clause Nat) : Bool := !(c.any fun l => r.contains (Unate.flip l))

def erasePins (r c : Clause Nat) : Clause Nat := c.filter fun l => !r.contains l

def restrict (f : CNF Nat) (r : Clause Nat) : CNF Nat :=
  (f.filter (surviving r)).map (erasePins r)

private def reset (r : Clause Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if r.contains (v,true) then false else if r.contains (v,false) then true else a v

private theorem reset_denies {r : Clause Nat} (valid : consistent r = true) (a : Nat → Bool) :
    r.eval (reset r a) = false := by
  apply clause_failed.mpr
  rintro ⟨v,b⟩ used
  cases b
  · have apart : (v,true) ∉ r := (consistent_spec r).mp valid (v,false) used
    simp [Literal.eval,reset,apart,used]
  · simp [Literal.eval,reset,used]

private theorem surviving_iff (r c : Clause Nat) :
    surviving r c = true ↔ ∀ l ∈ c, Unate.flip l ∉ r := by
  simp [surviving]

private theorem mem_erasePins {r c : Clause Nat} {l : Literal Nat} :
    l ∈ erasePins r c ↔ l ∈ c ∧ l ∉ r := by
  simp [erasePins]

theorem restrict_agrees (f : CNF Nat) {r : Clause Nat} {a : Nat → Bool}
    (denied : r.eval a = false) : (restrict f r).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro good c hc
    by_cases survives : surviving r c = true
    · obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp
        (good _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc,survives⟩)))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(mem_erasePins.mp hl).1,hit⟩
    · have skipped := (not_congr (surviving_iff r c)).mp survives
      push Not at skipped
      obtain ⟨l,hl,pin⟩ := skipped
      have off := clause_failed.mp denied _ pin
      rw [eval_flip] at off
      have hit : l.eval a = true := by simpa using off
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using hit⟩
  · intro sat out h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp (sat c (List.mem_filter.mp hc).1)
    have off : l ∉ r := by
      intro used
      have no := clause_failed.mp denied l used
      simp [Literal.eval,hit] at no
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,mem_erasePins.mpr ⟨hl,off⟩,hit⟩

theorem restrict_sat (f : CNF Nat) {r : Clause Nat} (valid : consistent r = true) :
    (restrict f r).Satisfiable ↔ ∃ a : Nat → Bool, f.eval a = true ∧ r.eval a = false := by
  constructor
  · rintro ⟨a,model⟩
    have bad := reset_denies valid a
    refine ⟨reset r a,(restrict_agrees f bad).mp ((CNF.eval_eq_true_iff ..).mpr ?_),bad⟩
    intro c hc
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨v,b⟩,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ hc)
    obtain ⟨was,off⟩ := mem_erasePins.mp hl
    have away := (surviving_iff r old).mp (List.mem_filter.mp used).2 (v,b) was
    have first : (v,true) ∉ r := by cases b <;> assumption
    have second : (v,false) ∉ r := by cases b <;> assumption
    have equal : reset r a v = a v := by simp [reset,first,second]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),hl,equal.trans hit⟩
  · rintro ⟨a,yes,bad⟩
    exact ⟨a,(restrict_agrees f bad).mpr yes⟩

def isBinary (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def binaryPart (f : CNF Nat) : CNF Nat := f.filter isBinary

def absorb (f : CNF Nat) : CNF Nat :=
  let b := binaryPart f
  f.filter fun r => isBinary r || !JointPivot.implies (b,[r])

private theorem width_binaryPart (f : CNF Nat) : ∀ r ∈ binaryPart f, r.length ≤ 2 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

theorem absorb_exact (f : CNF Nat) (a : Nat → Bool) : (absorb f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr
    by_cases kept : isBinary r || !JointPivot.implies (binaryPart f,[r]) = true
    · exact yes r (List.mem_filter.mpr ⟨hr,kept⟩)
    · have ent : JointPivot.implies (binaryPart f,[r]) = true := by
        cases h : JointPivot.implies (binaryPart f,[r]) <;> simp_all
      have b : (binaryPart f).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
        yes c (List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1, by
          simp [show isBinary c = true from (List.mem_filter.mp hc).2]⟩)
      exact (CNF.eval_eq_true_iff ..).mp
        ((JointPivot.implies_spec _ _ (width_binaryPart f)).mp ent a b) r List.mem_cons_self
  · exact fun yes r hr => yes r (List.mem_filter.mp hr).1

def reduced (f : CNF Nat) (r : Clause Nat) : CNF Nat := (restrict f r).unitPropagate

def query (f : CNF Nat) (r : Clause Nat) : Option Bool :=
  let body := reduced f r
  if TwoSAT.solve (binaryPart body) then decideHorn (absorb body) else some false

theorem query_sound {f : CNF Nat} {r : Clause Nat} {b : Bool} (valid : consistent r = true)
    (hit : query f r = some b) :
    b = true ↔ ∃ a : Nat → Bool, f.eval a = true ∧ r.eval a = false := by
  rw [← restrict_sat f valid,← CNF.satisfiable_unitPropagate_iff]
  change (if TwoSAT.solve (binaryPart (reduced f r)) then decideHorn (absorb (reduced f r))
    else some false) = some b at hit
  split at hit
  · have val := ((decideHorn_spec _ _).mp hit).2
    exact val.trans (exists_congr fun a => by simp only [absorb_exact,reduced])
  · rename_i no
    have q : ¬ (reduced f r).Satisfiable := by
      intro yes
      obtain ⟨a,ha⟩ := yes
      apply no ((TwoSAT.solve_eq_true_iff_mem _).mpr ?_)
      exact ⟨width_binaryPart _,a,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp ha c (List.mem_filter.mp hc).1⟩
    have val := Option.some.inj hit
    rw [← val]
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (q h).elim⟩

theorem query_total {f : CNF Nat} {r : Clause Nat}
    (orientation : (binaryPart (reduced f r)).Satisfiable → Renamable (absorb (reduced f r))) :
    (query f r).isSome = true := by
  classical
  unfold query
  dsimp only
  split
  · rename_i h
    have sat : (binaryPart (reduced f r)).Satisfiable := ((TwoSAT.solve_eq_true_iff_mem _).mp h).2
    let body := absorb (reduced f r)
    change (decideHorn body).isSome = true
    have known : Renamable body := orientation sat
    by_cases existsModel : body.Satisfiable
    · have val := (decideHorn_spec body true).mpr ⟨known,by simp [existsModel]⟩
      exact congrArg Option.isSome val
    · have val := (decideHorn_spec body false).mpr ⟨known,by simp [existsModel]⟩
      exact congrArg Option.isSome val
  · rfl

def results (p : Phases) (h : CNF Nat) : List (Option Bool) := (pins p).map (query h)

def verdict (cs : List (Option Bool)) : Option Bool :=
  if cs.contains (some true) then some false else if cs.all (· == some false) then some true else none

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then verdict (results p (hull p)) else none

theorem recognize_exact {p : Phases} {b : Bool} (h : recognize p = some b) :
    b = true ↔ Unate.WidthThree p := by
  classical
  unfold recognize at h
  split at h
  · rename_i binary
    have wide := (Mixed.binary_spec p).mp binary
    have solve (r : Clause Nat) (hr : r ∈ pins p) {v : Bool} (check : query (hull p) r = some v) :
        v = true ↔ ∃ a : Nat → Bool, (hull p).eval a = true ∧ r.eval a = false := by
      obtain ⟨_,_,_,_,_,good⟩ := mem_pins.mp hr
      exact query_sound (Bool.and_eq_true_iff.mp good).2 check
    unfold verdict at h
    split at h
    · rename_i yes
      obtain ⟨r,hr,checked⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
      have hole := (hole_iff wide).mpr ⟨r,hr,(solve r hr checked).mp rfl⟩
      exact ⟨fun value => by have same := Option.some.inj h; rw [← same] at value; contradiction,
        fun possible => (hole possible).elim⟩
    · split at h
      · rename_i all
        have no : Unate.WidthThree p := by
          by_contra missing
          obtain ⟨r,hr,obs⟩ := (hole_iff wide).mp missing
          have value := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hr))
          have impossible := (solve r hr value).mpr obs
          contradiction
        exact ⟨fun _ => no,fun _ => (Option.some.inj h).symm⟩
      · contradiction
  · contradiction

theorem recognize_total {p : Phases} (binary : Binary p)
    (solved : ∀ r ∈ pins p, (query (hull p) r).isSome = true) :
    (recognize p).isSome = true := by
  rw [recognize,ite_eq_left ((Mixed.binary_spec p).mpr binary)]
  unfold verdict
  split
  · rfl
  · rename_i no
    have all : (results p (hull p)).all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (solved r hr)
      cases b
      · simp [hit]
      · exact (no (List.contains_iff_mem.mpr (hit ▸ hz))).elim
    rw [ite_eq_left all]
    rfl

def synthesize (p : Phases) : Option (CNF Nat) :=
  if recognize p == some true then some (hull p) else none

theorem synthesize_exact {p : Phases} {g : CNF Nat} (found : synthesize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a, g.eval a = true ↔ model p a := by
  unfold synthesize at found
  split at found
  · rename_i hit
    cases Option.some.inj found
    have got := beq_iff_eq.mp hit
    have wide : Binary p := (Mixed.binary_spec p).mp (by
      unfold recognize at got
      split at got
      · assumption
      · contradiction)
    have represent := (recognize_exact got).mp rfl
    refine ⟨hull_width wide,fun a => (hull_covers wide a).trans ?_⟩
    exact ⟨(representable_iff ..).mp represent a,fun model _ _ _ => ⟨a,model,fun _ _ => rfl⟩⟩
  · contradiction

end CanonicalResidual.ProjectionWidth.HornHull
