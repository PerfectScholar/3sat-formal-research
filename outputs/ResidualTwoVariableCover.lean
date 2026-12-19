import ResidualPairProjectionNative

/-! A failed two-variable extension has a witness with total boundary width at most five. -/
namespace CanonicalResidual.PairProjection.TwoCover

abbrev Phase := Bool × Bool

def value (major : Bool) (s : Phase) : Bool := if major then s.1 else s.2

def rejectsUnit (major sign : Bool) (s : Phase) : Bool := !(value major s == sign)

def survivor (major sign other : Bool) : Phase := if major then (sign,other) else (other,sign)

private theorem survivor_cases {major sign : Bool} {s : Phase} (no : rejectsUnit major sign s ≠ true) :
    s = survivor major sign false ∨ s = survivor major sign true := by
  obtain ⟨a,b⟩ := s
  cases major <;> cases sign <;> cases a <;> cases b <;> simp_all [rejectsUnit,value,survivor]

private theorem opposing_pair (a b c d e f : Bool) :
    rejectsUnit c d (survivor a b false) = true → rejectsUnit e f (survivor a b true) = true →
    (a = c ∧ b ≠ d) ∨ (a = e ∧ b ≠ f) ∨ (c = e ∧ d ≠ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def Covers (rejects : α → Phase → Bool) (rows : List α) : Prop :=
  ∀ s, ∃ r ∈ rows, rejects r s = true

theorem five_cover (rows : List α) (weight : α → Nat) (rejects : α → Phase → Bool)
    (cap : ∀ r ∈ rows, weight r ≤ 2)
    (heavyUnit : ∀ r ∈ rows, weight r = 2 → ∃ major sign, rejects r = rejectsUnit major sign)
    (covers : Covers rejects rows) :
    ∃ selected, selected ⊆ rows ∧ (selected.map weight).sum ≤ 5 ∧ Covers rejects selected := by
  classical
  by_cases heavy : ∃ r ∈ rows, weight r = 2
  · obtain ⟨r,usedR,weightR⟩ := heavy
    obtain ⟨a,b,unitR⟩ := heavyUnit r usedR weightR
    obtain ⟨q,usedQ,qOn⟩ := covers (survivor a b false)
    obtain ⟨t,usedT,tOn⟩ := covers (survivor a b true)
    have triple : Covers rejects [r,q,t] := by
      intro s
      by_cases on : rejects r s = true
      · exact ⟨r,by simp,on⟩
      · rw [unitR] at on
        rcases survivor_cases on with rfl | rfl
        · exact ⟨q,by simp,qOn⟩
        · exact ⟨t,by simp,tOn⟩
    have pair (x y : α) (usedX : x ∈ rows) (usedY : y ∈ rows) {i j c d : Bool}
        (unitX : rejects x = rejectsUnit i c) (unitY : rejects y = rejectsUnit j d) (same : i = j) (opposite : c ≠ d) :
        ∃ selected, selected ⊆ rows ∧ (selected.map weight).sum ≤ 5 ∧ Covers rejects selected := by
      have hx := cap x usedX
      have hy := cap y usedY
      refine ⟨[x,y],?_,?_,?_⟩
      · intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · exact usedX
        · exact usedY
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · intro s
        by_cases h : value i s = c
        · exact ⟨y,by simp,by rw [unitY,← same]; simp [rejectsUnit,h,opposite]⟩
        · exact ⟨x,by simp,by rw [unitX]; simp [rejectsUnit,h]⟩
    by_cases both : weight q = 2 ∧ weight t = 2
    · obtain ⟨c,d,unitQ⟩ := heavyUnit q usedQ both.1
      obtain ⟨e,f,unitT⟩ := heavyUnit t usedT both.2
      rw [unitQ] at qOn
      rw [unitT] at tOn
      rcases opposing_pair a b c d e f qOn tOn with h | h | h
      · exact pair r q usedR usedQ unitR unitQ h.1 h.2
      · exact pair r t usedR usedT unitR unitT h.1 h.2
      · exact pair q t usedQ usedT unitQ unitT h.1 h.2
    · have aQ := cap q usedQ
      have aT := cap t usedT
      refine ⟨[r,q,t],?_,?_,triple⟩
      · intro x h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl
        · exact usedR
        · exact usedQ
        · exact usedT
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
  · have light (r : α) (used : r ∈ rows) : weight r ≤ 1 := by
      have limit := cap r used
      have no : weight r ≠ 2 := fun eq => heavy ⟨r,used,eq⟩
      omega
    obtain ⟨ff,hff,aff⟩ := covers (false,false)
    obtain ⟨ft,hft,aft⟩ := covers (false,true)
    obtain ⟨tf,htf,atf⟩ := covers (true,false)
    obtain ⟨tt,htt,att⟩ := covers (true,true)
    refine ⟨[ff,ft,tf,tt],?_,?_,?_⟩
    · intro r h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact hff
      · exact hft
      · exact htf
      · exact htt
    · have wff := light ff hff
      have wft := light ft hft
      have wtf := light tf htf
      have wtt := light tt htt
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    · rintro ⟨x,y⟩
      cases x <;> cases y
      · exact ⟨ff,by simp,aff⟩
      · exact ⟨ft,by simp,aft⟩
      · exact ⟨tf,by simp,atf⟩
      · exact ⟨tt,by simp,att⟩

end CanonicalResidual.PairProjection.TwoCover

#print axioms CanonicalResidual.PairProjection.TwoCover.five_cover
