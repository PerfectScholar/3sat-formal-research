import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathComb

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Comb

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph Proper ShortCycleFree adjacent)
open ColourApexFold.DegreeAttachment

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def pins (n : Nat) : List Pin :=
  (cap 0,1) :: (cap (n-1),1) :: (List.range n).map (fun i => (tooth i,2))

def Extends (g : Graph) (p : List Pin) : Prop :=
  ∃ a : Nat → Color,Proper g a ∧ ∀ pin ∈ p,a pin.1 = pin.2

theorem pins_length (n : Nat) : (pins n).length = n+2 := by simp [pins]

theorem pins_nodup {n : Nat} (large : 2 ≤ n) : (pins n).Nodup := by
  have keys : Function.Injective (fun i : Nat => (tooth i,(2 : Color))) := by
    intro i j same
    have eq := congrArg Prod.fst same
    simp only [tooth] at eq
    omega
  have add (i : Nat) : (cap i,(1 : Color)) ∉ (List.range n).map (fun j => (tooth j,(2 : Color))) := by
    intro h
    obtain ⟨j,_,same⟩ := List.mem_map.mp h
    exact (by decide : (2 : Color) ≠ 1) (congrArg Prod.snd same)
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨add _,List.nodup_range.map keys⟩⟩
  intro h
  rcases List.mem_cons.mp h with same | clash
  · have eq := congrArg Prod.fst same
    simp only [cap] at eq
    omega
  · exact add 0 clash

theorem pin_type {n : Nat} {p : Pin} :
    p ∈ pins n ↔ p = (cap 0,1) ∨ p = (cap (n-1),1) ∨ ∃ i,i < n ∧ p = (tooth i,2) := by
  simp [pins,eq_comm]

theorem pin_listed {n : Nat} (positive : 0 < n) {p : Pin} (used : p ∈ pins n) :
    p.1 ∈ (graph n).1 ∧ p.1 % 3 ≠ 0 := by
  rcases pin_type.mp used with rfl | rfl | ⟨i,hi,rfl⟩ <;>
    simp only [graph,List.mem_range,cap,tooth] <;> omega

def parity (i : Nat) : Color := ⟨i % 2,by omega⟩

private theorem parity_ne_two (i : Nat) : parity i ≠ 2 := by
  intro eq
  have values := congrArg Fin.val eq
  change i % 2 = 2 at values
  omega

private theorem parity_step (i : Nat) : parity i ≠ parity (i+1) := by
  intro eq
  have values := congrArg Fin.val eq
  change i % 2 = (i+1) % 2 at values
  omega

private theorem parity_even {i : Nat} (h : i % 2 = 0) : parity i = 0 := Fin.ext h

private theorem propagates {n : Nat} {f : Nat → Color} (initial : f 0 = 0)
    (inTwo : ∀ i,i < n → f i ≠ 2) (step : ∀ i,i+1 < n → f i ≠ f (i+1)) :
    ∀ i,i < n → f i = parity i := by
  intro i
  induction i with
  | zero => exact fun _ => initial
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    have left := inTwo i (by omega)
    have right := inTwo (i+1) hi
    have unlike := step i hi
    have toggles := parity_step i
    have clean := parity_ne_two (i+1)
    generalize x : f i = x' at prev left unlike
    generalize y : f (i+1) = y' at right unlike ⊢
    generalize z : parity (i+1) = z' at toggles clean ⊢
    rw [← prev] at toggles
    fin_cases x' <;> fin_cases y' <;> fin_cases z' <;> simp_all

private theorem is_zero {c : Color} (h₁ : c ≠ 1) (h₂ : c ≠ 2) : c = 0 := by
  fin_cases c <;> simp_all

theorem all_pins_fail {n : Nat} (large : 2 ≤ n) (even : n % 2 = 0) :
    ¬ Extends (graph n) (pins n) := by
  rintro ⟨a,proper,same⟩
  obtain ⟨walk,branches,left,right⟩ := (proper_iff (n := n) (by omega) a).mp proper
  have tooth₂ (i : Nat) (hi : i < n) : a (stem i) ≠ 2 := by
    have fixed := same (tooth i,2) (pin_type.mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))
    exact fun eq => branches i hi (eq.trans fixed.symm)
  have left₁ : a (stem 0) ≠ 1 := by
    have eq := same (cap 0,1) (by simp [pins])
    exact fun h => left (h.trans eq.symm)
  have right₁ : a (stem (n-1)) ≠ 1 := by
    have eq := same (cap (n-1),1) (by simp [pins])
    exact fun h => right (h.trans eq.symm)
  have l : a (stem 0) = 0 := is_zero left₁ (tooth₂ 0 (by omega))
  have r : a (stem (n-1)) = 0 := is_zero right₁ (tooth₂ (n-1) (by omega))
  have last := propagates (f := fun i => a (stem i)) l tooth₂ walk (n-1) (by omega)
  have values := congrArg Fin.val (last.symm.trans r)
  change (n-1) % 2 = 0 at values
  omega

def paint (f : Nat → Color) (u : Nat) : Color :=
  if u % 3 = 0 then f (u/3)
  else if u % 3 = 1 then if f (u/3) = 2 then 0 else 2
  else if f (u/3) = 1 then 0 else 1

private theorem paint_stem (f : Nat → Color) (i : Nat) : paint f (stem i) = f i := by
  have rem : stem i % 3 = 0 := by unfold stem; omega
  have div : stem i / 3 = i := by unfold stem; omega
  simp [paint,rem,div]

private theorem paint_tooth (f : Nat → Color) (i : Nat) :
    paint f (tooth i) = (if f i = 2 then 0 else 2) := by
  have rem : tooth i % 3 = 1 := by unfold tooth; omega
  have div : tooth i / 3 = i := by unfold tooth; omega
  simp [paint,rem,div]

private theorem paint_cap (f : Nat → Color) (i : Nat) :
    paint f (cap i) = (if f i = 1 then 0 else 1) := by
  have rem : cap i % 3 = 2 := by unfold cap; omega
  have div : cap i / 3 = i := by unfold cap; omega
  simp [paint,rem,div]

private theorem realise {n : Nat} {q : List Pin} (positive : 0 < n) (sub : q ⊆ pins n)
    (f : Nat → Color) (walk : ∀ i,i+1 < n → f i ≠ f (i+1))
    (left : (cap 0,1) ∈ q → f 0 ≠ 1)
    (right : (cap (n-1),1) ∈ q → f (n-1) ≠ 1)
    (interior : ∀ i,i < n → (tooth i,2) ∈ q → f i ≠ 2) :
    Extends (graph n) q := by
  refine ⟨paint f,(proper_iff positive (paint f)).mpr ⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    simpa only [paint_stem] using walk i hi
  · intro i _
    rw [paint_stem,paint_tooth]
    split <;> simp_all
  · rw [paint_stem,paint_cap]
    split <;> simp_all
  · rw [paint_stem,paint_cap]
    split <;> simp_all
  · intro p hp
    rcases pin_type.mp (sub hp) with rfl | rfl | ⟨i,hi,rfl⟩
    · exact (paint_cap f 0).trans (ite_eq_right (left hp))
    · exact (paint_cap f (n-1)).trans (ite_eq_right (right hp))
    · exact (paint_tooth f i).trans (ite_eq_right (interior i hi hp))

def cutPaint (k i : Nat) : Color :=
  if i < k then parity i else if i = k then 2 else parity (i+1)

private theorem cut_step (k i : Nat) : cutPaint k i ≠ cutPaint k (i+1) := by
  by_cases a : i+1 < k
  · have b : i < k := by omega
    simpa [cutPaint,a,b] using parity_step i
  by_cases b : i+1 = k
  · have c : i < k := by omega
    simpa [cutPaint,a,b,c] using parity_ne_two i
  by_cases c : i = k
  · simpa [cutPaint,a,b,c] using (parity_ne_two (i+2)).symm
  have d : ¬ i < k := by omega
  simpa [cutPaint,a,b,c,d] using parity_step (i+1)

private theorem cut_other {k i : Nat} (different : i ≠ k) : cutPaint k i ≠ 2 := by
  unfold cutPaint
  split
  · exact parity_ne_two i
  · exact parity_ne_two (i+1)

private theorem cut_left (k : Nat) : cutPaint k 0 ≠ 1 := by
  cases k <;> simp [cutPaint,parity]

private theorem cut_right {n k : Nat} (positive : 0 < n) (even : n % 2 = 0) (bound : k < n) :
    cutPaint k (n-1) ≠ 1 := by
  have no : ¬ n-1 < k := by omega
  have next : n-1+1 = n := by omega
  by_cases atEnd : n-1 = k <;> simp [cutPaint,no,next,parity_even even,atEnd]

theorem missing_pin_extends {n : Nat} (large : 2 ≤ n) (even : n % 2 = 0)
    {q : List Pin} (sub : q ⊆ pins n) {p : Pin} (used : p ∈ pins n) (missing : p ∉ q) :
    Extends (graph n) q := by
  have positive : 0 < n := by omega
  rcases pin_type.mp used with rfl | rfl | ⟨k,hk,rfl⟩
  · have next : n-1+1 = n := by omega
    exact realise positive sub (fun i => parity (i+1)) (fun i _ => parity_step (i+1))
      (fun h => False.elim (missing h)) (fun _ => by simp [next,parity_even even])
      (fun i _ _ => parity_ne_two (i+1))
  · exact realise positive sub parity (fun i _ => parity_step i) (fun _ => by decide)
      (fun h => False.elim (missing h)) (fun i _ _ => parity_ne_two i)
  · refine realise positive sub (cutPaint k) (fun i _ => cut_step k i)
      (fun _ => cut_left k) (fun _ => cut_right positive even hk) (fun i _ h => cut_other ?_)
    intro same
    exact missing (same ▸ h)

theorem small_subpins_extend {n : Nat} (large : 2 ≤ n) (even : n % 2 = 0)
    {q : List Pin} (sub : q ⊆ pins n) (small : q.length < n+2) :
    Extends (graph n) q := by
  classical
  have dropped : ∃ p ∈ pins n,p ∉ q := by
    by_contra no
    have back : pins n ⊆ q := fun _ used => by_contra fun h => no ⟨_,used,h⟩
    have size := (pins_nodup large).length_le_of_subset back
    rw [pins_length] at size
    omega
  obtain ⟨p,hp,no⟩ := dropped
  exact missing_pin_extends large even sub hp no

theorem padding_exact {n : Nat} (positive : 0 < n) {q : List Pin} (sub : q ⊆ pins n) :
    Extends (attach 4 (graph n)) q ↔ Extends (graph n) q := by
  constructor
  · rintro ⟨a,proper,agrees⟩
    exact ⟨a,(attach_models_exact (graph_scoped positive) a).mpr ⟨a,proper,fun _ _ => rfl⟩,agrees⟩
  · rintro ⟨a,proper,agrees⟩
    obtain ⟨f,good,source⟩ := (attach_models_exact (d := 4) (graph_scoped positive) a).mp proper
    exact ⟨f,good,fun p hp => (source p.1 (pin_listed positive (sub hp)).1).trans (agrees p hp)⟩

theorem path_masks_exact {n : Nat} (positive : 0 < n) {q : List Pin} (sub : q ⊆ pins n) :
    Extends (graph n) q ↔ ∃ f : Nat → Color,
      (∀ i,i < n → openAt (graph n) q (stem i) (f i) = true) ∧
      ∀ i,i+1 < n → f i ≠ f (i+1) := by
  constructor
  · rintro ⟨a,proper,agrees⟩
    refine ⟨fun i => a (stem i),?_,((proper_iff positive a).mp proper).1⟩
    intro i hi
    have stemIn : stem i ∈ (graph n).1 := by
      change stem i ∈ List.range (3*n)
      apply List.mem_range.mpr
      unfold stem
      omega
    apply open_iff.mpr
    intro p hp
    cases edge : adjacent (graph n) (stem i) p.1
    · exact Or.inl rfl
    · exact Or.inr (fun same =>
        proper _ stemIn _ (pin_listed positive (sub hp)).1 edge (same.symm.trans (agrees p hp).symm))
  · rintro ⟨f,openSet,walk⟩
    have respects (i : Nat) (hi : i < n) (p : Pin) (used : p ∈ q)
        (edge : adjacent (graph n) (stem i) p.1 = true) : f i ≠ p.2 := by
      exact (((open_iff.mp (openSet i hi)) p used).resolve_left
        (fun off => Bool.noConfusion (off.symm.trans edge))).symm
    refine realise positive sub f walk (fun inQ => respects 0 positive (cap 0,1) inQ ?_)
      (fun inQ => respects (n-1) (by omega) (cap (n-1),1) inQ ?_)
      (fun i hi inQ => respects i hi (tooth i,2) inQ ?_)
    · exact ColourApexFold.adjacent_iff.mpr (Or.inl (edge_type.mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact ColourApexFold.adjacent_iff.mpr (Or.inl (edge_type.mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
    · exact ColourApexFold.adjacent_iff.mpr (Or.inl (edge_type.mpr (Or.inr (Or.inl ⟨i,hi,rfl,rfl⟩))))

theorem unbounded_declined_pins (k : Nat) :
    ∃ g : Graph,∃ p : List Pin,
      k ≤ p.length ∧ ShortCycleFree g ∧ Dense g ∧ ChoiceCoherent.attempt (raw g) = none ∧
      ¬ Extends g p ∧ ∀ q : List Pin,q ⊆ p → q.length < p.length → Extends g q := by
  let n := 2*(k+1)
  let g := attach 4 (graph n)
  have large : 2 ≤ n := by omega
  have positive : 0 < n := by omega
  have even : n % 2 = 0 := by omega
  have free : ShortCycleFree g := attach_short_cycle_free (graph_scoped positive) (short_cycle_free n)
  have dense : Dense g := attach_min_degree 4 (graph n)
  have listed : 0 ∈ g.1 := source_vertex (List.mem_range.mpr (show 0 < 3*n by omega))
  refine ⟨g,pins n,?_,free,dense,raw_declines free dense (fun no => List.not_mem_nil (no ▸ listed)),?_,?_⟩
  · rw [pins_length]
    omega
  · exact fun all => all_pins_fail large even ((padding_exact positive (fun _ x => x)).mp all)
  · intro q sub small
    rw [pins_length] at small
    exact (padding_exact positive sub).mpr (small_subpins_extend large even sub small)

theorem no_bounded_pin_rules (k : Nat)
    (deny : Graph → List Pin → Prop) (short : ∀ g q,deny g q → q.length ≤ k)
    (exactly : ∀ g p,ShortCycleFree g → Dense g → ChoiceCoherent.attempt (raw g) = none →
      (Extends g p ↔ ¬ ∃ q : List Pin,q ⊆ p ∧ deny g q)) : False := by
  classical
  obtain ⟨g,p,long,free,dense,declines,bad,small⟩ := unbounded_declined_pins (k+1)
  have hit : ∃ q : List Pin,q ⊆ p ∧ deny g q := by
    by_contra no
    exact bad ((exactly g p free dense declines).mpr no)
  obtain ⟨q,sub,denied⟩ := hit
  have length := short g q denied
  exact (exactly g q free dense declines).mp (small q sub (by omega)) ⟨q,fun _ h => h,denied⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Comb
