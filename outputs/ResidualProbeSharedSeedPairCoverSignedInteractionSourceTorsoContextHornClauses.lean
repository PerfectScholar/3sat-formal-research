import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContext
import ResidualHornOrientation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn

open Cslib.Logic.PL
open SourceBackdoor (Names)

set_option maxHeartbeats 1600000

def erase (r : Clause Nat) (l : Lit) : Clause Nat := r.filter (· != l)

def valid (positive : Phases) (r : Clause Nat) : Bool :=
  positive.all (rowYes · r)

def shorten (positive : Phases) (r : Clause Nat) (l : Lit) : Clause Nat :=
  if valid positive (erase r l) then erase r l else r

def shrink (positive : Phases) (r : Clause Nat) : Clause Nat :=
  r.foldl (shorten positive) r

def summarize (phases positive : Phases) : CNF Nat :=
  (phases.filter fun pins => !positive.contains pins).map fun pins => shrink positive (deny pins)

def TableModel (ports : Names) (positive : Phases) (a : Nat → Bool) : Prop :=
  (ports.map fun v => (v,a v)) ∈ positive

def WellFormed (ports : Names) (phases : Phases) : Prop :=
  ∀ pins ∈ phases, ∃ a : Nat → Bool, pins = ports.map (fun v => (v,a v))

def MeetClosed (mask : Nat → Bool) (R : (Nat → Bool) → Prop) : Prop :=
  ∀ a b, R (PolarityChange.assignment mask a) → R (PolarityChange.assignment mask b) →
    R (PolarityChange.assignment mask (fun v => a v && b v))

theorem erase_mem {r : Clause Nat} {l k : Lit} : k ∈ erase r l ↔ k ∈ r ∧ k ≠ l := by
  simp [erase]

theorem shorten_sublist (positive : Phases) (r : Clause Nat) (l : Lit) :
    (shorten positive r l).Sublist r := by
  unfold shorten
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem fold_sublist (positive : Phases) (scan : List Lit) (r : Clause Nat) :
    (scan.foldl (shorten positive) r).Sublist r := by
  induction scan generalizing r with
  | nil => exact List.Sublist.refl _
  | cons l tail ih => exact (ih _).trans (shorten_sublist positive r l)

theorem shrink_sublist (positive : Phases) (r : Clause Nat) : (shrink positive r).Sublist r :=
  fold_sublist _ _ _

private theorem valid_mono {positive : Phases} {r t : Clause Nat} (subset : r ⊆ t)
    (passed : valid positive r = true) : valid positive t = true := by
  apply List.all_eq_true.mpr
  intro pins hp
  obtain ⟨l,used,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp passed pins hp)
  exact List.any_eq_true.mpr ⟨l,subset used,yes⟩

private theorem shorten_valid {positive : Phases} {r : Clause Nat} (l : Lit)
    (good : valid positive r = true) : valid positive (shorten positive r l) = true := by
  unfold shorten
  split
  · assumption
  · exact good

theorem shrink_valid {positive : Phases} {r : Clause Nat} (good : valid positive r = true) :
    valid positive (shrink positive r) = true := by
  suffices ∀ scan : List Lit, ∀ c, valid positive c = true →
      valid positive (scan.foldl (shorten positive) c) = true from this r r good
  intro scan
  induction scan with
  | nil => exact fun _ h => h
  | cons l tail ih => exact fun c h => ih _ (shorten_valid l h)

private theorem fold_essential {positive : Phases} {scan : List Lit} {r : Clause Nat} {l : Lit}
    (tested : l ∈ scan) (survives : l ∈ scan.foldl (shorten positive) r) :
    valid positive (erase (scan.foldl (shorten positive) r) l) = false := by
  induction scan generalizing r with
  | nil => simp at tested
  | cons head tail ih =>
    rcases List.mem_cons.mp tested with same | later
    · subst head
      have kept : l ∈ shorten positive r l := (fold_sublist positive tail _).subset survives
      have fails : valid positive (erase r l) = false := by
        apply Bool.eq_false_iff.mpr
        intro valid
        have erases : l ∈ erase r l := by simpa only [shorten,valid,ite_true] using kept
        exact (erase_mem.mp erases).2 rfl
      apply Bool.eq_false_iff.mpr
      intro valid
      have inside : erase ((l::tail).foldl (shorten positive) r) l ⊆ erase r l := by
        intro k hk
        obtain ⟨live,apart⟩ := erase_mem.mp hk
        exact erase_mem.mpr ⟨(fold_sublist positive (l::tail) r).subset live,apart⟩
      exact Bool.false_ne_true (fails.symm.trans (valid_mono inside valid))
    · exact ih later survives

theorem shrink_essential {positive : Phases} {r : Clause Nat} {l : Lit}
    (survives : l ∈ shrink positive r) : valid positive (erase (shrink positive r) l) = false :=
  fold_essential ((shrink_sublist positive r).subset survives) survives

private theorem deny_eval (ports : Names) (a b : Nat → Bool) :
    (deny (ports.map fun v => (v,b v))).eval a = true ↔ ¬ ∀ v ∈ ports, a v = b v := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,hv⟩ agree
    obtain ⟨pin,hp,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,inside,rfl⟩ := List.mem_map.mp hp
    have bad : b v = !b v := (agree v inside).symm.trans hv
    cases value : b v <;> simp [value] at bad
  · intro no
    push Not at no
    obtain ⟨v,inside,apart⟩ := no
    exact ⟨(v,!b v),List.mem_map_of_mem (List.mem_map_of_mem inside),Bool.eq_not_of_ne apart⟩

private theorem deny_scope {ports : Names} {p : Pins}
    (well : ∃ a : Nat → Bool, p = ports.map (fun v => (v,a v))) :
    ∀ l ∈ deny p, l.1 ∈ ports := by
  obtain ⟨a,rfl⟩ := well
  intro l hl
  obtain ⟨pin,hp,rfl⟩ := List.mem_map.mp hl
  obtain ⟨v,inside,rfl⟩ := List.mem_map.mp hp
  exact inside

private theorem deny_exact {ports : Names} {p q : Pins}
    (hp : ∃ a : Nat → Bool, p = ports.map (fun v => (v,a v)))
    (hq : ∃ b : Nat → Bool, q = ports.map (fun v => (v,b v))) :
    rowYes p (deny q) = true ↔ p ≠ q := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  rw [row_yes_exact (deny_scope ⟨b,rfl⟩),deny_eval]
  apply not_congr
  constructor
  · intro agree
    exact List.map_congr_left (fun v hv => congrArg (v,·) (agree v hv))
  · intro eq v hv
    have pairs := List.mem_map_of_mem (f := fun u => (u,a u)) hv
    rw [eq] at pairs
    obtain ⟨u,_,he⟩ := List.mem_map.mp pairs
    have same : u = v := congrArg Prod.fst he
    subst u
    exact (congrArg Prod.snd he).symm

theorem summary_count (phases positive : Phases) :
    (summarize phases positive).length ≤ phases.length := by
  change ((phases.filter _).map _).length ≤ _
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem summary_scope {ports : Names} {phases positive : Phases} (shaped : WellFormed ports phases) :
    ∀ r ∈ summarize phases positive, ∀ l ∈ r, l.1 ∈ ports := by
  intro r used l hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  exact deny_scope (shaped p (List.mem_filter.mp hp).1) l ((shrink_sublist _ _).subset hl)

private theorem deny_valid {ports : Names} {phases positive : Phases} (shaped : WellFormed ports phases)
    (included : positive ⊆ phases) {p : Pins} (seen : p ∈ phases) (no : p ∉ positive) :
    valid positive (deny p) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply (deny_exact (shaped q (included hq)) (shaped p seen)).mpr
  intro eq
  exact no (eq ▸ hq)

theorem summary_exact {ports : Names} {phases positive : Phases} (shaped : WellFormed ports phases)
    (included : positive ⊆ phases) {p : Pins} (present : p ∈ phases) :
    accepts (summarize phases positive) p = true ↔ p ∈ positive := by
  constructor
  · intro yes
    by_contra no
    have row : shrink positive (deny p) ∈ summarize phases positive :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨present,by simp [no]⟩)
    obtain ⟨l,hl,value⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes _ row)
    have wide : rowYes p (deny p) = true :=
      List.any_eq_true.mpr ⟨l,(shrink_sublist _ _).subset hl,value⟩
    exact (deny_exact (shaped p present) (shaped p present)).mp wide rfl
  · intro includedP
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨q,seen,rfl⟩ := List.mem_map.mp hr
    have reject : q ∉ positive := by simpa using (List.mem_filter.mp seen).2
    have covers := shrink_valid (deny_valid shaped included (List.mem_filter.mp seen).1 reject)
    exact List.all_eq_true.mp covers p includedP


private theorem literal_not_satisfied {r : Clause Nat} {a : Nat → Bool}
    (no : r.eval a = false) {l : Lit} (inside : l ∈ r) : a l.1 ≠ l.2 := by
  intro yes
  exact Bool.false_ne_true (no.symm.trans ((Clause.eval_eq_true_iff _ _).mpr ⟨l,inside,yes⟩))

private theorem essential_isHorn {r : Clause Nat} {R : (Nat → Bool) → Prop} (distinct : r.Nodup)
    (closed : ∀ a b, R a → R b → R (fun v => a v && b v))
    (good : ∀ a, R a → r.eval a = true)
    (essential : ∀ l ∈ r, ∃ a, R a ∧ (erase r l).eval a = false) : r.IsHorn := by
  classical
  by_contra bad
  have two : ∃ l ∈ r, ∃ k ∈ r, l.2 = true ∧ k.2 = true ∧ l ≠ k := by
    cases h : r.filter Prod.snd with
    | nil => simp [Clause.IsHorn,h] at bad
    | cons l rest =>
      cases rest with
      | nil => simp [Clause.IsHorn,h] at bad
      | cons k tail =>
        have hl := List.mem_filter.mp (show l ∈ r.filter Prod.snd by rw [h]; simp)
        have hk := List.mem_filter.mp (show k ∈ r.filter Prod.snd by rw [h]; simp)
        have unique := distinct.filter Prod.snd
        rw [h,List.nodup_cons] at unique
        exact ⟨l,hl.1,k,hk.1,hl.2,hk.2,fun eq => unique.1 (eq ▸ List.mem_cons_self)⟩
  obtain ⟨l,hl,k,hk,lpos,kpos,apart⟩ := two
  obtain ⟨a,ha,ma⟩ := essential l hl
  obtain ⟨b,hb,mb⟩ := essential k hk
  obtain ⟨t,ht,value⟩ := (Clause.eval_eq_true_iff _ _).mp (good _ (closed a b ha hb))
  have missA (different : t ≠ l) := literal_not_satisfied ma (erase_mem.mpr ⟨ht,different⟩)
  have missB (different : t ≠ k) := literal_not_satisfied mb (erase_mem.mpr ⟨ht,different⟩)
  change (a t.1 && b t.1) = t.2 at value
  cases sign : t.2 with
  | false =>
    have aTrue : a t.1 = true := Bool.eq_true_of_not_eq_false (sign ▸ missA (by
      intro eq
      exact Bool.false_ne_true (sign.symm.trans ((congrArg Prod.snd eq).trans lpos))))
    have bTrue : b t.1 = true := Bool.eq_true_of_not_eq_false (sign ▸ missB (by
      intro eq
      exact Bool.false_ne_true (sign.symm.trans ((congrArg Prod.snd eq).trans kpos))))
    simp [aTrue,bTrue,sign] at value
  | true =>
    have both : a t.1 = true ∧ b t.1 = true := by simpa only [sign,Bool.and_eq_true] using value
    by_cases eq : t = l
    · exact missB (fun other => apart (eq.symm.trans other)) (both.2.trans sign.symm)
    · exact missA eq (both.1.trans sign.symm)

private theorem lit_inj (m : Nat → Bool) : Function.Injective (PolarityChange.lit m) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ same
  have names : x = y := congrArg Prod.fst same
  subst y
  cases mx : m x <;> cases a <;> cases b <;>
    simp_all [PolarityChange.lit,SignedPropagationSubstitution.signedValue]

private theorem rename_erase (m : Nat → Bool) (r : Clause Nat) (l : Lit) :
    erase (PolarityChange.row m r) (PolarityChange.lit m l) = PolarityChange.row m (erase r l) := by
  simp only [erase,PolarityChange.row,List.filter_map]
  congr 1
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,bne_iff_ne]
  exact not_congr ⟨fun h => lit_inj m h,congrArg (PolarityChange.lit m)⟩

private theorem shrink_horn {ports : Names} {positive : Phases} {r : Clause Nat} (mask : Nat → Bool)
    (shape : WellFormed ports positive) (supported : ∀ l ∈ r, l.1 ∈ ports)
    (distinct : r.Nodup) (good : valid positive r = true)
    (closed : MeetClosed mask (TableModel ports positive)) :
    (PolarityChange.row mask (shrink positive r)).IsHorn := by
  let body := shrink positive r
  have scope (l : Lit) (hl : l ∈ body) : l.1 ∈ ports :=
    supported l ((shrink_sublist _ _).subset hl)
  apply essential_isHorn (((shrink_sublist positive r).nodup distinct).map (lit_inj mask)) closed
  · intro a yes
    change (PolarityChange.row mask body).eval a = true
    rw [PolarityChange.row_eval,← row_yes_exact scope]
    exact List.all_eq_true.mp (shrink_valid good) _ yes
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    obtain ⟨p,hp,no⟩ := List.all_eq_false.mp (shrink_essential hk)
    obtain ⟨a,rfl⟩ := shape p hp
    refine ⟨PolarityChange.assignment mask a,?_ ,?_⟩
    · simpa only [PolarityChange.assignment_inverse,TableModel] using hp
    · change (erase (PolarityChange.row mask body) (PolarityChange.lit mask k)).eval
        (PolarityChange.assignment mask a) = false
      rw [rename_erase,PolarityChange.row_eval,PolarityChange.assignment_inverse]
      exact (row_yes_exact (fun l hl => scope l (erase_mem.mp hl).1) a).symm.trans (Bool.eq_false_iff.mpr no)

theorem summary_horn {ports : Names} {phases positive : Phases} (mask : Nat → Bool)
    (shaped : WellFormed ports phases) (included : positive ⊆ phases) (distinct : ports.Nodup)
    (closed : MeetClosed mask (TableModel ports positive)) :
    (PolarityChange.formula mask (summarize phases positive)).IsHorn := by
  intro r hr
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hrow
  have present := (List.mem_filter.mp hp).1
  have no : p ∉ positive := by simpa using (List.mem_filter.mp hp).2
  have formed := shaped p present
  have unique : (deny p).Nodup := by
    obtain ⟨a,rfl⟩ := formed
    simpa only [deny,List.map_map,Function.comp_def] using
      (distinct.map (f := fun v => (v,!a v)) (fun x y eq => congrArg Prod.fst eq))
  exact shrink_horn mask (fun q hq => shaped q (included hq)) (deny_scope formed)
    unique (deny_valid shaped included present no) closed

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn
