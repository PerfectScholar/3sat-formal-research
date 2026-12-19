import ResidualScopeGuardKnockout

/-! The deletion rule recognizes every exactly one- or two-conflict representation. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout

open Cslib.Logic.PL
open GuardComponents (Block keys)
open GuardComparable (narrow)

private theorem avoids {u ks : CNF Nat} (inside : u ⊆ ks) (p q : Clause Nat) :
    (¬ u ⊆ cut ks p q) ↔ p ∈ u ∨ q ∈ u := by
  classical
  constructor
  · intro wrong
    by_contra! absent
    exact wrong (fun k used => cut_mem.mpr ⟨inside used,
      fun same => absent.1 (same ▸ used),fun same => absent.2 (same ▸ used)⟩)
  · rintro (found | found) keep
    · exact (cut_mem.mp (keep found)).2.1 rfl
    · exact (cut_mem.mp (keep found)).2.2 rfl

private theorem recorded {b : Block} {rs : Probe} (used : rs ∈ records b (keys b)) :
    rs.1.1 ∈ keys b ∧ rs.1.2 ∈ keys b ∧ rs.2 = hit (records b (keys b)) rs.1.1 rs.1.2 := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
  refine ⟨hp,hq,Bool.eq_iff_iff.mpr ?_⟩
  exact ((hit_exact b (keys b) p q).trans (by simp [hp,hq])).symm

theorem classify_complete_one {b : Block} {a : CNF Nat} (short : narrow b = true)
    (inside : a ⊆ keys b) (coverage : Exact b (keys b) [a]) : (classify b).isSome = true := by
  let ks := keys b
  let rs := records b ks
  let must := forced ks rs
  have fail (s : CNF Nat) (sub : s ⊆ ks) : good b s = false ↔ a ⊆ s := by
    simpa using coverage s sub
  have badFull : good b ks = false := (fail ks (fun _ h => h)).mpr inside
  have needed : a ⊆ must := by
    intro p used
    have hp := inside used
    refine List.mem_filter.mpr ⟨hp,(hit_exact b ks p p).mpr ⟨hp,hp,?_⟩⟩
    have excluded := (avoids inside p p).mpr (Or.inl used)
    have inj := (fail (cut ks p p) (fun _ h => (cut_mem.mp h).1)).not.mpr excluded
    cases h : good b (cut ks p p) <;> simp_all
  have badMust : good b must = false := (fail must List.filter_sublist.subset).mpr needed
  simp [classify,short,← show ks = keys b from rfl,badFull,finish,rs,badMust,must]

theorem classify_complete_two {b : Block} {a c : CNF Nat} (short : narrow b = true)
    (inA : a ⊆ keys b) (inC : c ⊆ keys b) (aNotC : ¬ a ⊆ c) (cNotA : ¬ c ⊆ a)
    (coverage : Exact b (keys b) [a,c]) : (classify b).isSome = true := by
  classical
  let ks := keys b
  let rs := records b ks
  let must := forced ks rs
  have fail (s : CNF Nat) (sub : s ⊆ ks) : good b s = false ↔ a ⊆ s ∨ c ⊆ s := by
    rw [coverage s sub]
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
  have pair (p q : Clause Nat) (hp : p ∈ ks) (hq : q ∈ ks) :
      hit rs p q = true ↔ (p ∈ a ∨ q ∈ a) ∧ (p ∈ c ∨ q ∈ c) := by
    rw [hit_exact,and_iff_right hp,and_iff_right hq]
    have none := not_congr (fail (cut ks p q) (fun _ h => (cut_mem.mp h).1))
    have result := none.trans (not_or.trans (and_congr (avoids inA p q) (avoids inC p q)))
    cases h : good b (cut ks p q) <;> simp_all
  have diag (p : Clause Nat) (hp : p ∈ ks) : hit rs p p = true ↔ p ∈ a ∧ p ∈ c := by
    simpa using pair p p hp hp
  have badFull : good b ks = false := (fail ks (fun _ h => h)).mpr (Or.inl inA)
  have goodMust : good b must = true := by
    have never : good b must ≠ false := by
      intro bad
      have msg := (fail must List.filter_sublist.subset).mp bad
      have shared {k : Clause Nat} (used : k ∈ must) : k ∈ a ∧ k ∈ c := by
        have f := List.mem_filter.mp used
        exact (diag k f.1).mp f.2
      exact msg.elim (fun sub => aNotC (fun _ h => (shared (sub h)).2))
        (fun sub => cNotA (fun _ h => (shared (sub h)).1))
    cases h : good b must <;> simp_all
  have missA : ∃ p ∈ a, p ∉ c := by by_contra! no; exact aNotC no
  have missC : ∃ q ∈ c, q ∉ a := by by_contra! no; exact cNotA no
  obtain ⟨u,ua,uc⟩ := missA
  obtain ⟨v,vc,va⟩ := missC
  have hu := inA ua
  have hv := inC vc
  have trial : ((u,v),true) ∈ rs :=
    List.contains_iff_mem.mp ((pair u v hu hv).mpr ⟨Or.inl ua,Or.inr vc⟩)
  have cross : crosses rs ((u,v),true) = true := by
    have missU : hit rs u u = false := Bool.eq_false_of_not_eq_true (fun h => uc ((diag u hu).mp h).2)
    have missV : hit rs v v = false := Bool.eq_false_of_not_eq_true (fun h => va ((diag v hv).mp h).1)
    simp [crosses,missU,missV]
  cases picked : rs.find? (crosses rs) with
  | none =>
    have no := List.find?_eq_none.mp picked _ trial
    simp [cross] at no
  | some p =>
    let i := p.1.1
    let j := p.1.2
    have data := recorded (List.mem_of_find?_eq_some picked)
    have info : (p.2 = true ∧ hit rs i i = false) ∧ hit rs j j = false := by
      have yes := List.find?_some (p := crosses rs) picked
      simpa only [crosses,i,j,Bool.and_eq_true,Bool.not_eq_true'] using yes
    have actual := (pair i j data.1 data.2.1).mp (data.2.2 ▸ info.1.1)
    have left : ¬ (i ∈ a ∧ i ∈ c) := fun h => Bool.false_ne_true (info.1.2.symm.trans ((diag i data.1).mpr h))
    have right : ¬ (j ∈ a ∧ j ∈ c) := fun h => Bool.false_ne_true (info.2.symm.trans ((diag j data.2.1).mpr h))
    have orient : (i ∈ a ∧ i ∉ c ∧ j ∈ c ∧ j ∉ a) ∨ (j ∈ a ∧ j ∉ c ∧ i ∈ c ∧ i ∉ a) := by
      tauto
    have neigh (u v : Clause Nat) (hu : u ∈ ks) (hv : v ∈ ks)
        (ua : u ∈ a) (uc : u ∉ c) (vc : v ∈ c) (va : v ∉ a) :
        (∀ t, t ∈ around ks rs v ↔ t ∈ a) ∧ (∀ t, t ∈ around ks rs u ↔ t ∈ c) := by
      have side (z : Clause Nat) (hz : z ∈ ks) :
          (hit rs z z || hit rs z v) = true ↔ z ∈ a := by rw [Bool.or_eq_true,diag z hz,pair z v hz hv]; tauto
      have other (z : Clause Nat) (hz : z ∈ ks) :
          (hit rs z z || hit rs z u) = true ↔ z ∈ c := by rw [Bool.or_eq_true,diag z hz,pair z u hz hu]; tauto
      constructor
      · intro z
        exact ⟨fun hz => (side z (List.mem_filter.mp hz).1).mp (List.mem_filter.mp hz).2,
          fun ha => List.mem_filter.mpr ⟨inA ha,(side z (inA ha)).mpr ha⟩⟩
      · intro z
        exact ⟨fun hz => (other z (List.mem_filter.mp hz).1).mp (List.mem_filter.mp hz).2,
          fun hc => List.mem_filter.mpr ⟨inC hc,(other z (inC hc)).mpr hc⟩⟩
    have certify (l r : CNF Nat) (dataL : ∀ z, z ∈ l ↔ z ∈ a) (dataR : ∀ z, z ∈ r ↔ z ∈ c) :
        checkPair b rs l r = true ∧ checkPair b rs r l = true := by
      have hl : good b l = false := (fail l (fun z h => inA ((dataL z).mp h))).mpr
        (Or.inl (fun z h => (dataL z).mpr h))
      have hr : good b r = false := (fail r (fun z h => inC ((dataR z).mp h))).mpr
        (Or.inr (fun z h => (dataR z).mpr h))
      simp only [checkPair,hl,hr,Bool.not_false,Bool.true_and,List.all_eq_true]
      refine ⟨fun u hu v hv => ?_,fun v hv u hu => ?_⟩
      · exact (pair u v (inA ((dataL u).mp hu)) (inC ((dataR v).mp hv))).mpr
          ⟨Or.inl ((dataL u).mp hu),Or.inr ((dataR v).mp hv)⟩
      · exact (pair v u (inC ((dataR v).mp hv)) (inA ((dataL u).mp hu))).mpr
          ⟨Or.inr ((dataL u).mp hu),Or.inl ((dataR v).mp hv)⟩
    have check : checkPair b rs (around ks rs j) (around ks rs i) = true := by
      rcases orient with h | h
      · have eq := neigh i j data.1 data.2.1 h.1 h.2.1 h.2.2.1 h.2.2.2
        exact (certify _ _ eq.1 eq.2).1
      · have eq := neigh j i data.2.1 data.1 h.1 h.2.1 h.2.2.1 h.2.2.2
        exact (certify _ _ eq.1 eq.2).2
    change (if narrow b then if good b ks then some [] else finish b ks rs else none).isSome = true
    simp [short,badFull,finish,← show must = forced ks rs from rfl,goodMust,picked,recover,← show i = p.1.1 from rfl,
      ← show j = p.1.2 from rfl,check]

end CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout
