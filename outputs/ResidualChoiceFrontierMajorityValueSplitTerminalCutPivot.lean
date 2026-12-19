import ResidualChoiceFrontierMajorityValueSplitTerminalCut

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot

open SignedSharing (Form Triple Source rowHolds)

abbrev Request := Nat × Bool

def setBit (b : Nat → Bool) (p : Nat) (v : Bool) (x : Nat) : Bool :=
  if x = p then v else b x

def Agrees (rs : List Request) (b : Nat → Bool) : Prop :=
  ∀ r ∈ rs, b r.1 = r.2

def requests (r : Triple) (c : Bool) : List Request := [(r.1,c),(r.2.1,!c),(r.2.2,!c)]

theorem failure_exact (r : Triple) (b : Nat → Bool) :
    ¬ rowHolds r b ↔ ∃ c, Agrees (requests r c) b := by
  simp only [rowHolds,requests,Agrees,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  cases x : b r.1 <;> cases y : b r.2.1 <;> cases z : b r.2.2 <;> simp_all

def consistent (rs : List Request) : Bool :=
  rs.all fun a => rs.all fun b => a.1 != b.1 || a.2 == b.2

def readRequests (rs : List Request) (v : Nat) : Bool :=
  rs.any fun p => p.1 == v && p.2

theorem consistent_exact (rs : List Request) :
    consistent rs = true ↔ ∃ b,Agrees rs b := by
  simp only [consistent,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro agree
    refine ⟨readRequests rs,fun a used => ?_⟩
    cases bit : a.2 with
    | false =>
      refine Bool.eq_false_iff.mpr ?_
      rintro h
      obtain ⟨b,hb,test⟩ := List.any_eq_true.mp h
      obtain ⟨eq,yes⟩ : (b.1 == a.1) = true ∧ b.2 = true := by simpa only [Bool.and_eq_true] using test
      have same := (agree b hb a used).resolve_left (fun h => h (beq_iff_eq.mp eq))
      simp [same,bit] at yes
    | true =>
      exact List.any_eq_true.mpr ⟨a,used,by simp [bit]⟩
  · rintro ⟨b,h⟩ a ha c hc
    by_cases same : a.1 = c.1
    · exact .inr ((h a ha).symm.trans (same ▸ h c hc))
    · exact .inl same

def pinMatches (p : Nat) (v : Bool) (rs : List Request) : Bool :=
  rs.all fun z => z.1 != p || z.2 == v

def unpinned (p : Nat) (rs : List Request) : List Request :=
  rs.filter fun z => z.1 != p

def compatible (p : Nat) (as bs : List Request) : Bool :=
  pinMatches p false as && pinMatches p true bs && consistent (unpinned p (as ++ bs))

theorem compatible_exact (p : Nat) (as bs : List Request) :
    compatible p as bs = true ↔ ∃ b, Agrees as (setBit b p false) ∧ Agrees bs (setBit b p true) := by
  simp only [compatible,Bool.and_eq_true,pinMatches,List.all_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.or_eq_true,consistent_exact]
  constructor
  · rintro ⟨⟨lo,hi⟩,b,read⟩
    have get (rs : List Request) (inside : rs ⊆ as ++ bs) (v : Bool)
        (okay : ∀ a ∈ rs, a.1 ≠ p ∨ a.2 = v) : Agrees rs (setBit b p v) := by
      intro a used
      by_cases same : a.1 = p
      · simpa only [setBit,same,ite_true] using ((okay a used).resolve_left (fun h => h same)).symm
      · have spare : a ∈ unpinned p (as ++ bs) := List.mem_filter.mpr ⟨inside used,bne_iff_ne.mpr same⟩
        simpa only [setBit,ite_eq_right same] using read a spare
    exact ⟨b,get as (fun _ h => List.mem_append_left _ h) false lo,
      get bs (fun _ h => List.mem_append_right _ h) true hi⟩
  · rintro ⟨b,left,right⟩
    have check {rs : List Request} {v : Bool} (holds : Agrees rs (setBit b p v)) :
        ∀ a ∈ rs,a.1 ≠ p ∨ a.2 = v := by
      intro a used
      by_cases same : a.1 = p
      · exact .inr (by simpa [setBit,same] using (holds a used).symm)
      · exact .inl same
    refine ⟨⟨check left,check right⟩,b,?_⟩
    intro a used
    obtain ⟨prior,off⟩ := List.mem_filter.mp used
    have away : a.1 ≠ p := bne_iff_ne.mp off
    exact (List.mem_append.mp prior).elim
      (fun h => by simpa only [setBit,ite_eq_right away] using left a h)
      (fun h => by simpa only [setBit,ite_eq_right away] using right a h)

def conflict (p : Nat) (r s : Triple) : Bool :=
  [false,true].any fun c => [false,true].any fun d => compatible p (requests r c) (requests s d)

theorem conflict_exact (p : Nat) (r s : Triple) :
    conflict p r s = true ↔
      ∃ b, ¬ rowHolds r (setBit b p false) ∧ ¬ rowHolds s (setBit b p true) := by
  simp only [conflict,List.any_eq_true,compatible_exact,failure_exact]
  constructor
  · rintro ⟨c,_,d,_,b,lo,hi⟩
    exact ⟨b,⟨c,lo⟩,⟨d,hi⟩⟩
  · rintro ⟨b,⟨c,lo⟩,⟨d,hi⟩⟩
    have present (a : Bool) : a ∈ [false,true] := by cases a <;> simp
    exact ⟨c,present c,d,present d,b,lo,hi⟩

def mentions (r : Triple) (p : Nat) : Bool := r.1 == p || r.2.1 == p || r.2.2 == p

theorem mentions_exact (r : Triple) (p : Nat) :
    mentions r p = true ↔ r.1 = p ∨ r.2.1 = p ∨ r.2.2 = p := by
  simp only [mentions,Bool.or_eq_true,beq_iff_eq,or_assoc]

theorem untouched {r : Triple} {p : Nat} (off : mentions r p = false) (b : Nat → Bool) (v : Bool) :
    rowHolds r (setBit b p v) ↔ rowHolds r b := by
  have no : ¬ (r.1 = p ∨ r.2.1 = p ∨ r.2.2 = p) := fun hit => by
    have on := (mentions_exact r p).mpr hit
    rw [off] at on
    contradiction
  push Not at no
  simp [rowHolds,setBit,no.1,no.2.1,no.2.2]

def incident (f : Form) (p : Nat) : Form := f.filter fun r => mentions r p

def erase (f : Form) (p : Nat) : Form := f.filter fun r => !mentions r p

def accepts (rs : Form) (p : Nat) : Bool :=
  rs.all fun r => rs.all fun s => !conflict p r s

def Universal (rs : Form) (p : Nat) : Prop :=
  ∀ b : Nat → Bool, ∃ v, Source rs (setBit b p v)

theorem accepts_exact (rs : Form) (p : Nat) : accepts rs p = true ↔ Universal rs p := by
  constructor
  · intro check b
    by_cases left : Source rs (setBit b p false)
    · exact ⟨false,left⟩
    · unfold Source at left
      push Not at left
      obtain ⟨r,hr,lo⟩ := left
      refine ⟨true,fun s hs => ?_⟩
      by_contra hi
      have bad := (conflict_exact p r s).mpr ⟨b,lo,hi⟩
      have safe := List.all_eq_true.mp (List.all_eq_true.mp check r hr) s hs
      simp [bad] at safe
  · intro universal
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨b,noLo,noHi⟩ := (conflict_exact p r s).mp bad
    obtain ⟨v,yes⟩ := universal b
    cases v
    · exact noLo (yes r hr)
    · exact noHi (yes s hs)

theorem erase_projects {f : Form} {p : Nat} (check : accepts (incident f p) p = true)
    (b : Nat → Bool) : Source (erase f p) b ↔ ∃ v, Source f (setBit b p v) := by
  constructor
  · intro down
    obtain ⟨v,up⟩ := (accepts_exact _ _).mp check b
    refine ⟨v,fun r hr => ?_⟩
    cases h : mentions r p
    · exact (untouched h b v).mpr (down r (List.mem_filter.mpr ⟨hr,by simp [h]⟩))
    · exact up r (List.mem_filter.mpr ⟨hr,h⟩)
  · rintro ⟨v,up⟩ r present
    obtain ⟨hr,skip⟩ := List.mem_filter.mp present
    have off : mentions r p = false := by simpa only [Bool.not_eq_true'] using skip
    exact (untouched off b v).mp (up r hr)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot
