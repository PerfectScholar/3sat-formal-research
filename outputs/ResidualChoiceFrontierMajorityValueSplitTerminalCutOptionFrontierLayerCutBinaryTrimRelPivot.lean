import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

open SignedSharing (Form Triple Source rowHolds)
open Pivot (Request setBit mentions incident erase requests pinMatches unpinned)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1500000

def feasible (base : CNF Nat) (rs : List Request) : Bool :=
  Separator.PatternGuard.viable base (rs.map Prod.fst) (rs.map Prod.snd)

private theorem agrees_iff_read (rs : List Request) (a : Nat → Bool) :
    rs.map Prod.snd = (rs.map Prod.fst).map a ↔ Pivot.Agrees rs a := by
  induction rs with
  | nil => simp [Pivot.Agrees]
  | cons r more ih =>
    simp only [List.map_cons,List.cons.injEq,ih,Pivot.Agrees,List.forall_mem_cons]
    rw [eq_comm (a := r.2)]

theorem feasible_exact {base : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2) (rs : List Request) :
    feasible base rs = true ↔ ∃ a : Nat → Bool,base.eval a = true ∧ Pivot.Agrees rs a := by
  rw [feasible,Separator.PatternGuard.viable_exact width (by simp)]
  apply exists_congr
  intro a
  exact and_congr_right (fun _ => agrees_iff_read rs a)

private theorem agrees_update {p : Nat} {rs : List Request} {v : Bool} {a : Nat → Bool} :
    Pivot.Agrees rs (setBit a p v) ↔ pinMatches p v rs = true ∧ Pivot.Agrees (unpinned p rs) a := by
  simp only [pinMatches,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro held
    refine ⟨?_,?_⟩
    · intro r used
      by_cases close : r.1 = p
      · exact .inr (by simpa [setBit,close] using (held r used).symm)
      · exact .inl close
    · intro r used
      obtain ⟨original,away⟩ := List.mem_filter.mp used
      exact (by simpa only [setBit,ite_eq_right (bne_iff_ne.mp away)] using held r original)
  · rintro ⟨localOk,other⟩ r used
    by_cases close : r.1 = p
    · have bit := (localOk r used).resolve_left (fun h => h close)
      simp [setBit,close,bit]
    · have original : r ∈ unpinned p rs := List.mem_filter.mpr ⟨used,bne_iff_ne.mpr close⟩
      simpa only [setBit,ite_eq_right close] using other r original

def compatible (base : CNF Nat) (p : Nat) (left right : List Request) : Bool :=
  (pinMatches p false left && pinMatches p true right) &&
    feasible base (unpinned p (left++right))

theorem compatible_exact {base : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2)
    (p : Nat) (left right : List Request) :
    compatible base p left right = true ↔
      ∃ a : Nat → Bool,base.eval a = true ∧ Pivot.Agrees left (setBit a p false) ∧ Pivot.Agrees right (setBit a p true) := by
  rw [compatible,Bool.and_eq_true,Bool.and_eq_true,feasible_exact width]
  have split (a) : Pivot.Agrees (unpinned p (left++right)) a ↔
      Pivot.Agrees (unpinned p left) a ∧ Pivot.Agrees (unpinned p right) a := by
    simp only [Pivot.Agrees,unpinned,List.filter_append,List.forall_mem_append]
  constructor
  · rintro ⟨⟨lo,hi⟩,a,frame,rest⟩
    obtain ⟨aL,aR⟩ := (split a).mp rest
    exact ⟨a,frame,agrees_update.mpr ⟨lo,aL⟩,agrees_update.mpr ⟨hi,aR⟩⟩
  · rintro ⟨a,frame,lo,hi⟩
    obtain ⟨bitL,aL⟩ := agrees_update.mp lo
    obtain ⟨bitR,aR⟩ := agrees_update.mp hi
    exact ⟨⟨bitL,bitR⟩,a,frame,(split a).mpr ⟨aL,aR⟩⟩

def conflict (base : CNF Nat) (p : Nat) (r s : Triple) : Bool :=
  [false,true].any fun c => [false,true].any fun d => compatible base p (requests r c) (requests s d)

theorem conflict_exact {base : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2) (p : Nat) (r s : Triple) :
    conflict base p r s = true ↔
      ∃ a : Nat → Bool,base.eval a = true ∧ ¬ rowHolds r (setBit a p false) ∧ ¬ rowHolds s (setBit a p true) := by
  simp only [conflict,List.any_eq_true,compatible_exact width,Pivot.failure_exact]
  constructor
  · rintro ⟨c,_,d,_,a,held,lo,hi⟩
    exact ⟨a,held,⟨c,lo⟩,⟨d,hi⟩⟩
  · rintro ⟨a,held,⟨c,lo⟩,⟨d,hi⟩⟩
    have bitMem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
    exact ⟨c,bitMem c,d,bitMem d,a,held,lo,hi⟩

def allowed (base : CNF Nat) (p : Nat) (rows : Form) : Bool :=
  rows.all fun r => rows.all fun s => !conflict base p r s

theorem allowed_exact {base : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2) (p : Nat) (rows : Form) :
    allowed base p rows = true ↔
      ∀ a : Nat → Bool,base.eval a = true → ∃ v, Source rows (setBit a p v) := by
  constructor
  · intro valid a baseOk
    by_cases low : Source rows (setBit a p false)
    · exact ⟨false,low⟩
    · unfold Source at low
      push Not at low
      obtain ⟨r,listed,badLow⟩ := low
      refine ⟨true,fun s present => ?_⟩
      by_contra badHigh
      have fail := (conflict_exact width p r s).mpr ⟨a,baseOk,badLow,badHigh⟩
      have safe := List.all_eq_true.mp (List.all_eq_true.mp valid r listed) s present
      simp [fail] at safe
  · intro universal
    apply List.all_eq_true.mpr
    intro r listed
    apply List.all_eq_true.mpr
    intro s present
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro fail
    obtain ⟨a,baseOk,noLo,noHi⟩ := (conflict_exact width p r s).mp fail
    obtain ⟨v,works⟩ := universal a baseOk
    cases v
    · exact noLo (works r listed)
    · exact noHi (works s present)

theorem already_allowed {base : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2) {p : Nat} {rows : Form}
    (plain : Pivot.accepts rows p = true) : allowed base p rows = true :=
  (allowed_exact width p rows).mpr (fun a _ => (Pivot.accepts_exact ..).mp plain a)

def exterior (q : Query) (p : Nat) : Query := (erase q.1 p,q.2)

def eligible (q : Query) (p : Nat) : Bool :=
  (p != q.2.1 && p != q.2.2) && allowed (seed (exterior q p)) p (incident q.1 p)

theorem eligible_exact (q : Query) (p : Nat) :
    eligible q p = true ↔ p ≠ q.2.1 ∧ p ≠ q.2.2 ∧
      ∀ a : Nat → Bool,(seed (exterior q p)).eval a = true → ∃ v, Source (incident q.1 p) (setBit a p v) := by
  simp only [eligible,Bool.and_eq_true,bne_iff_ne,allowed_exact (seed_width _),and_assoc]

/-- Lift with every name other than the erased pivot unchanged. -/
theorem projects {q : Query} {p : Nat} (safe : eligible q p = true) {a : Nat → Bool}
    (hi : a q.2.1 = true) (lo : a q.2.2 = false) :
    Source (exterior q p).1 a ↔ ∃ v, Source q.1 (setBit a p v) := by
  constructor
  · intro outside
    have baseOk := seed_admits (q := exterior q p) hi lo (fun r used _ _ => outside r used)
    obtain ⟨v,inside⟩ := (eligible_exact q p).mp safe |>.2.2 a baseOk
    refine ⟨v,fun t ht => ?_⟩
    cases h : mentions t p
    · exact (Pivot.untouched h a v).mpr (outside t (List.mem_filter.mpr ⟨ht,by simp [h]⟩))
    · exact inside t (List.mem_filter.mpr ⟨ht,h⟩)
  · rintro ⟨v,model⟩ t used
    obtain ⟨listed,keep⟩ := List.mem_filter.mp used
    have away : mentions t p = false := by simpa only [Bool.not_eq_true'] using keep
    exact (Pivot.untouched away a v).mp (model t listed)

theorem exterior_pinned {q : Query} {p : Nat} (safe : eligible q p = true) :
    Pinned (exterior q p) ↔ Pinned q := by
  obtain ⟨dontHi,dontLo,_⟩ := (eligible_exact q p).mp safe
  constructor
  · rintro ⟨a,outside,hi,lo⟩
    change a q.2.1 = true at hi
    change a q.2.2 = false at lo
    obtain ⟨v,entire⟩ := (projects safe hi lo).mp outside
    exact ⟨setBit a p v,entire,by simpa [setBit,dontHi.symm] using hi,
      by simpa [setBit,dontLo.symm] using lo⟩
  · rintro ⟨a,entire,hi,lo⟩
    exact ⟨a,fun t used => entire t (List.mem_filter.mp used).1,hi,lo⟩

def candidates (q : Query) : List Nat := (Pivot.names q.1).dedup

def pick (q : Query) : Option Nat := (candidates q).find? (eligible q)

def step (q : Query) : Query := (pick q).elim q (exterior q)

theorem pick_none (q : Query) :
    pick q = none ↔ ∀ p ∈ candidates q, eligible q p = false := by
  simp only [pick,List.find?_eq_none,Bool.eq_false_iff]

theorem step_pinned (q : Query) : Pinned (step q) ↔ Pinned q := by
  cases h : pick q with
  | none => simp [step,h]
  | some p => simpa [step,h] using exterior_pinned (List.find?_some (p := eligible q) h)

theorem step_sublist (q : Query) : (step q).1.Sublist q.1 := by
  cases h : pick q with
  | none => simp [step,h]
  | some p => simpa only [step,h,Option.elim_some,exterior,erase] using (List.filter_sublist (l := q.1))

theorem step_pins (q : Query) : (step q).2 = q.2 := by cases h : pick q <;> simp [step,h,exterior]

theorem step_strict {q : Query} {p : Nat} (chosen : pick q = some p) :
    (step q).1.length < q.1.length := by
  have listed : p ∈ candidates q := List.mem_of_find?_eq_some chosen
  obtain ⟨r,hr,on⟩ := Pivot.mem_names.mp (List.mem_dedup.mp listed)
  rw [step,chosen,Option.elim_some,exterior,erase]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simp [on]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
