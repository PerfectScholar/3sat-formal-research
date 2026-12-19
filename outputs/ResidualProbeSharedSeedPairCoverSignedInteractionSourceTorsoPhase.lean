import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorNative
import ResidualSignedIncidenceProjectionNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open SourceBackdoor (Names supports Cover)

set_option maxHeartbeats 1250000

abbrev Lit := Literal Nat

def interior (ports chosen : Names) : Names := chosen.filter fun v => !ports.contains v

def bodies (f : CNF Nat) (xs : Names) : List (CNF Nat) :=
  (enumList (min xs.length (SourceBackdoor.budget f))).map (SourceBackdoor.branch f xs)

def phaseYes (bank : List (CNF Nat)) (pins : List Lit) : Bool :=
  bank.any fun body => TwoSAT.solve (body.restrictList pins)

def deny (pins : List Lit) : Clause Nat := pins.map fun l => (l.1,!l.2)

def summarize (ports : Names) (bank : List (CNF Nat)) : CNF Nat :=
  (((enumList (min ports.length 2)).map (ports.zip ·)).filter fun pins => !phaseYes bank pins).map deny

theorem bodies_count (f : CNF Nat) (xs : Names) : (bodies f xs).length ≤ f.length + 1 := by
  simpa only [bodies,List.length_map] using SourceBackdoor.branch_count f xs

theorem summary_count (p : Names) (bank : List (CNF Nat)) :
    (summarize p bank).length ≤ 2 ^ min p.length 2 := by
  unfold summarize
  simp only [List.length_map]
  simpa only [List.length_map,Cslib.BitString.length_enumList] using
    (List.length_filter_le (fun pins => !phaseYes bank pins) ((enumList (min p.length 2)).map (p.zip ·)))

private theorem interior_outside {p xs : Names} {v : Nat} (h : v ∈ interior p xs) : v ∉ p := by
  simpa [interior] using (List.mem_filter.mp h).2

private theorem hit_union {f : CNF Nat} {p xs : Names} (h : Cover (supports f) xs) :
    Cover (supports f) (interior p xs ++ p) := by
  intro r hr
  obtain ⟨v,used,chosen⟩ := h r hr
  refine ⟨v,used,List.mem_append.mpr ?_⟩
  by_cases kept : v ∈ p
  · exact .inr kept
  · exact .inl (by simp [interior,chosen,kept])

private theorem apply_outside {pins : List Lit} {v : Nat} (h : v ∉ pins.map Prod.fst)
    (a : Nat → Bool) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons l rest ih =>
    have facts : v ≠ l.1 ∧ v ∉ rest.map Prod.fst := by simpa using h
    rw [CNF.applyAssignList_cons,Function.update_of_ne facts.1,ih facts.2]

theorem phase_exact {f : CNF Nat} {p xs : Names} {pins : List Lit}
    (wide : ∀ r ∈ f, r.length ≤ 3) (hit : Cover (supports f) xs)
    (cap : xs.length ≤ SourceBackdoor.budget f) (fixed : pins.map Prod.fst = p) (distinct : p.Nodup) :
    phaseYes (bodies f (interior p xs)) pins = true ↔
      ∃ a : Nat → Bool, f.eval a = true ∧ ∀ l ∈ pins, a l.1 = l.2 := by
  let inner := interior p xs
  have fits : inner.length ≤ SourceBackdoor.budget f := (List.length_filter_le _ _).trans cap
  have ok {bits : List Bool} (len : bits.length = inner.length) :
      TwoSAT.solve ((SourceBackdoor.branch f inner bits).restrictList pins) = true ↔
        ((SourceBackdoor.branch f inner bits).restrictList pins).Satisfiable := by
    have binary : ∀ r ∈ (SourceBackdoor.branch f inner bits).restrictList pins, r.length ≤ 2 := by
      change ∀ r ∈ (f.restrictList (inner.zip bits)).restrictList pins, r.length ≤ 2
      have order : f.restrictList (inner.zip bits ++ pins) =
          (f.restrictList (inner.zip bits)).restrictList pins := by simp [CNF.restrictList,List.foldl_append]
      rw [← order]
      apply SourceBackdoor.restrict_cover_binary wide (hit_union (p := p) hit)
      rw [List.map_append,List.map_fst_zip len.ge,fixed]
    exact (TwoSAT.solve_eq_true_iff_mem _).trans (mem_TwoSAT.trans (and_iff_right binary))
  constructor
  · intro yes
    obtain ⟨body,seen,solved⟩ := List.any_eq_true.mp yes
    obtain ⟨bits,used,rfl⟩ := List.mem_map.mp seen
    have len : bits.length = inner.length := by
      have h := Cslib.BitString.mem_enumList.mp used
      change bits.length = min inner.length (SourceBackdoor.budget f) at h
      simpa only [min_eq_left fits] using h
    obtain ⟨a,keeps,model⟩ := (CNF.satisfiable_restrictList_iff (SourceBackdoor.branch f inner bits)
      (by rw [fixed]; exact distinct)).mp ((ok len).mp solved)
    refine ⟨CNF.applyAssignList (inner.zip bits) a,?_,?_⟩
    · simpa only [SourceBackdoor.branch,CNF.eval_restrictList] using model
    · intro l hl
      have port : l.1 ∈ p := fixed ▸ List.mem_map_of_mem (f := Prod.fst) hl
      have none : l.1 ∉ (inner.zip bits).map Prod.fst := by
        rw [List.map_fst_zip len.ge]
        exact fun chosen => interior_outside chosen port
      rw [apply_outside none a]
      exact keeps l hl
  · rintro ⟨a,model,keeps⟩
    let bits := inner.map a
    have len : bits.length = inner.length := List.length_map _
    have used : bits ∈ enumList (min inner.length (SourceBackdoor.budget f)) := by
      rw [min_eq_left fits]
      exact Cslib.BitString.mem_enumList.mpr len
    have privateModel : (SourceBackdoor.branch f inner bits).eval a = true := by
      have zipped : inner.zip bits = inner.map (fun v => (v,a v)) := by
        simpa only [List.append_nil] using SourceBackdoor.model_zip inner a []
      have truePins : ∀ l ∈ inner.zip bits, a l.1 = l.2 := by
        intro l seen
        rw [zipped] at seen
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp seen
        rfl
      simpa only [SourceBackdoor.branch,CNF.eval_restrictList,SourceBackdoor.assignment_fixes _ _ truePins]
        using model
    have sat := (CNF.satisfiable_restrictList_iff (SourceBackdoor.branch f inner bits)
      (by rw [fixed]; exact distinct)).mpr ⟨a,keeps,privateModel⟩
    exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨bits,used,rfl⟩,(ok len).mpr sat⟩

private theorem deny_rejects (pins : List Lit) (a : Nat → Bool) :
    (deny pins).eval a = true ↔ ¬ ∀ l ∈ pins, a l.1 = l.2 := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,seen,yes⟩ all
    obtain ⟨old,held,rfl⟩ := List.mem_map.mp seen
    have same := all old held
    cases h : old.2 <;> simp [same,h] at yes
  · intro no
    push Not at no
    obtain ⟨l,seen,wrong⟩ := no
    exact ⟨(l.1,!l.2),List.mem_map_of_mem seen,Bool.eq_not_of_ne wrong⟩

theorem summarize_exact {f : CNF Nat} {p xs : Names} (wide : ∀ r ∈ f, r.length ≤ 3)
    (hit : Cover (supports f) xs) (cap : xs.length ≤ SourceBackdoor.budget f)
    (small : p.length ≤ 2) (distinct : p.Nodup) (a : Nat → Bool) :
    (summarize p (bodies f (interior p xs))).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ p, b v = a v := by
  let bank := bodies f (interior p xs)
  constructor
  · intro yes
    let pins : List Lit := p.zip (p.map a)
    have names : pins.map Prod.fst = p := List.map_fst_zip (by simp)
    have built : pins ∈ (enumList (min p.length 2)).map (p.zip ·) :=
      List.mem_map.mpr ⟨p.map a,Cslib.BitString.mem_enumList.mpr (by simp [min_eq_left small]),rfl⟩
    have validPins : ∀ l ∈ pins, a l.1 = l.2 := by
      have eq : pins = p.map (fun v => (v,a v)) := by simpa [pins] using SourceBackdoor.model_zip p a []
      intro l used
      rw [eq] at used
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
      rfl
    have accepts : phaseYes bank pins = true := by
      cases checked : phaseYes bank pins with
      | true => rfl
      | false =>
        have rejected : deny pins ∈ summarize p bank :=
          List.mem_map.mpr ⟨pins,List.mem_filter.mpr ⟨built,by simp [checked]⟩,rfl⟩
        exact (((deny_rejects pins a).mp ((CNF.eval_eq_true_iff _ _).mp yes _ rejected)) validPins).elim
    obtain ⟨b,good,hasBits⟩ := (phase_exact wide hit cap names distinct).mp accepts
    refine ⟨b,good,?_⟩
    intro v hv
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp (names.symm ▸ hv)
    exact (hasBits l used).trans (validPins l used).symm
  · rintro ⟨b,model,agrees⟩
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro row hr
    obtain ⟨pins,checked,rfl⟩ := List.mem_map.mp hr
    obtain ⟨made,bad⟩ := List.mem_filter.mp checked
    obtain ⟨word,wordMem,rfl⟩ := List.mem_map.mp made
    have names : (p.zip word).map Prod.fst = p := List.map_fst_zip (by
      simpa [min_eq_left small] using (Cslib.BitString.mem_enumList.mp wordMem).ge)
    apply (deny_rejects (p.zip word) a).mpr
    intro validPins
    have preserves : ∀ l ∈ p.zip word, b l.1 = l.2 := by
      intro l used
      exact (agrees _ (names ▸ List.mem_map_of_mem (f := Prod.fst) used)).trans (validPins l used)
    have good := (phase_exact wide hit cap names distinct).mpr ⟨b,model,preserves⟩
    rw [good] at bad
    contradiction

theorem summary_width (p : Names) (bank : List (CNF Nat)) (small : p.length ≤ 2) :
    ∀ r ∈ summarize p bank, r.length ≤ 2 := by
  intro r hr
  obtain ⟨pins,checked,rfl⟩ := List.mem_map.mp hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp checked).1
  simp only [deny,List.length_map,List.length_zip]
  exact (min_le_left _ _).trans small

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
