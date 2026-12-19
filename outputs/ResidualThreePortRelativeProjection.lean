import ResidualThreePortRelativeEdges
import ResidualPhaseRelativeBorderNative

namespace CanonicalResidual.ThreePortRelative

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open ThreePortEdges (Ports Phase Table names view Offer boundary asPorts candidates rejected)

abbrev BorderFrame := ProjectionWidth.RelativeBorder.pin

def frame (exterior : CNF Nat) (e : Ports) (p : Phase) : CNF Nat :=
  ProjectionWidth.HornHull.binaryPart (BorderFrame exterior e p)

def ignored (exterior : CNF Nat) (e : Ports) : Table :=
  ThreePortEdges.phases.filter fun p => !TwoSAT.solve (frame exterior e p)

private theorem frame_width (exterior : CNF Nat) (e : Ports) (p : Phase) :
    ∀ r ∈ frame exterior e p, r.length ≤ 2 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

private theorem mem_ignored (exterior : CNF Nat) (e : Ports) (p : Phase) :
    p ∈ ignored exterior e ↔ TwoSAT.solve (frame exterior e p) = false := by
  simp [ignored,ThreePortEdges.phases_complete]

theorem ignored_sound {exterior : CNF Nat} {e : Ports} {a : Nat → Bool} (model : exterior.eval a = true) :
    view e a ∉ ignored exterior e := by
  let p := view e a
  have pinned : (BorderFrame exterior e p).eval a = true := by
    rw [ProjectionWidth.RelativeBorder.pin_eval]
    change exterior.eval (ProjectionWidth.RelativeBorder.patch e a (ProjectionWidth.RelativeBorder.phaseOf e a)) = true
    rwa [ProjectionWidth.RelativeBorder.patch_self]
  have short : (frame exterior e p).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    fun r hr => (CNF.eval_eq_true_iff ..).mp pinned r (List.mem_filter.mp hr).1
  have yes : TwoSAT.solve (frame exterior e p) = true := by
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact ⟨frame_width exterior e p,a,short⟩
  intro bad
  have no := (mem_ignored exterior e p).mp bad
  rw [yes] at no
  contradiction

theorem ignored_exact {exterior : CNF Nat} {e : Ports} {p : Phase}
    (distinct : ProjectionWidth.RelativeBorder.Distinct e) (small : ∀ r ∈ BorderFrame exterior e p, r.length ≤ 2) :
    p ∈ ignored exterior e ↔ ¬ ∃ a, exterior.eval a = true ∧ view e a = p := by
  have eq : frame exterior e p = BorderFrame exterior e p := List.filter_eq_self.mpr (fun r hr => decide_eq_true (small r hr))
  have yes : TwoSAT.solve (frame exterior e p) = true ↔ ∃ a, exterior.eval a = true ∧ view e a = p := by
    rw [eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right small]
    exact ProjectionWidth.RelativeBorder.pin_sat distinct
  rw [mem_ignored,← yes]
  cases TwoSAT.solve (frame exterior e p) <;> simp

theorem frame_contains_prefilter (exterior : CNF Nat) (e : Ports) (p : Phase) :
    BorderFrame (ProjectionWidth.HornHull.binaryPart exterior) e p ⊆ frame exterior e p := by
  have inductionWidth {g : CNF Nat} {v : Nat} {b : Bool} (small : ∀ r ∈ g, r.length ≤ 2) :
      ∀ r ∈ g.restrict v b, r.length ≤ 2 := by
    intro r hr
    obtain ⟨original,present,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact (List.length_filter_le ..).trans (small original present)
  have startWidth : ∀ r ∈ ProjectionWidth.HornHull.binaryPart exterior, r.length ≤ 2 :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have width : ∀ r ∈ BorderFrame (ProjectionWidth.HornHull.binaryPart exterior) e p, r.length ≤ 2 :=
    inductionWidth (inductionWidth (inductionWidth startWidth))
  have sub : ProjectionWidth.HornHull.binaryPart exterior ⊆ exterior := List.filter_sublist.subset
  have found := Probe.restrict_mono (Probe.restrict_mono (Probe.restrict_mono sub e.1 p.1) e.2.1 p.2.1) e.2.2 p.2.2
  exact fun r hr => List.mem_filter.mpr ⟨found hr,decide_eq_true (width r hr)⟩

theorem ignored_extends_prefilter {exterior : CNF Nat} {e : Ports} {p : Phase}
    (pre : TwoSAT.solve (BorderFrame (ProjectionWidth.HornHull.binaryPart exterior) e p) = false) :
    p ∈ ignored exterior e := by
  apply (mem_ignored exterior e p).mpr
  apply Bool.eq_false_iff.mpr
  intro yes
  have subset := frame_contains_prefilter exterior e p
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT] at yes
  obtain ⟨_,a,ha⟩ := yes
  have narrow : TwoSAT.solve (BorderFrame (ProjectionWidth.HornHull.binaryPart exterior) e p) = true := by
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact ⟨fun r hr => frame_width exterior e p r (subset hr),a,
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp ha r (subset hr))⟩
  rw [pre] at narrow
  contradiction

def rejectedActive (body : CNF Nat) (e : Ports) (known : Table) : Table :=
  ThreePortEdges.phases.filter fun p =>
    if known.contains p then false else Probe.scan 3 (BorderFrame body e p)

theorem rejectedActive_exact {body : CNF Nat} {e : Ports} {known : Table} {p : Phase} (live : p ∉ known) :
    p ∈ rejectedActive body e known ↔ p ∈ rejected body e := by
  have query : BorderFrame body e p = body.restrictList (ThreePortEdges.pins e p) := rfl
  simp [rejectedActive,rejected,live,query]

def check (body exterior : CNF Nat) (e : Ports) : Option (CNF Nat) :=
  let known := ignored exterior e
  summarize e (rejectedActive body e known) known

theorem check_exact {body exterior : CNF Nat} {inside : Names} {e : Ports} {s : CNF Nat}
    (ports : names e = boundary body inside) (small : inside.length ≤ 3)
    (found : check body exterior e = some s) {a : Nat → Bool} (outside : exterior.eval a = true) :
    s.eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ body.eval b = true := by
  have live : view e a ∉ ignored exterior e := ignored_sound outside
  rw [show s.eval a = true ↔ view e a ∉ rejectedActive body e (ignored exterior e) from summarize_exact found live]
  rw [show view e a ∈ rejectedActive body e (ignored exterior e) ↔ _ from rejectedActive_exact live]
  exact (ThreePortEdges.rejected_exact ports small a).trans (ThreePortEdges.project_full_outside ports a)

def offer (f : CNF Nat) (inside : Names) : Option Offer :=
  let body := localRows f inside
  (asPorts (boundary body inside)).bind fun e => (check body (outsideRows f inside) e).map fun s => (inside,s)

def proposals (f : CNF Nat) : List Offer := (candidates f).flatMap fun i => (offer f i).toList

def first (f : CNF Nat) : Option Offer := (proposals f).head?

theorem first_spec {f : CNF Nat} {o : Offer} (hit : first f = some o) :
    o.1.length = 3 ∧ o.1 ⊆ f.distinctVars ∧ o.2.length ≤ 12 ∧
    (∀ r ∈ o.2, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ f.distinctVars ∧ l.1 ∉ o.1) ∧
    ∀ a, (outsideRows f o.1).eval a = true →
      (o.2.eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ o.1, b v = a v) ∧ (localRows f o.1).eval b = true) := by
  have listed : o ∈ proposals f := by
    cases h : proposals f with
    | nil => simp [first,h] at hit
    | cons x xs =>
      have same : x = o := by simpa [first,h] using hit
      simp [← same]
  obtain ⟨i,hi,filled⟩ := List.mem_flatMap.mp listed
  have got : offer f i = some o := Option.mem_toList.mp filled
  obtain ⟨size,active⟩ := ThreePortEdges.candidate_spec hi
  let g := localRows f i
  cases h : asPorts (boundary g i) with
  | none => simp [offer,g,h] at got
  | some e =>
    have ports := ThreePortEdges.asPorts_spec h
    cases checked : check g (outsideRows f i) e with
    | none => simp [offer,g,h,checked] at got
    | some s =>
      have heq : (i,s) = o := by simpa [offer,g,h,checked] using got
      subst o
      obtain ⟨count,shape⟩ := summarize_shape checked
      refine ⟨size,active,count,?_,fun _ a => check_exact ports (le_of_eq size) checked a⟩
      intro r hr
      obtain ⟨short,scope⟩ := shape r hr
      refine ⟨short,fun l hl => ?_⟩
      have border := ThreePortEdges.mem_boundary.mp (ports ▸ scope l hl)
      obtain ⟨q,hq,b,hL⟩ := CNF.mem_vars.mp border.1
      exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,(mem_local.mp hq).1,b,hL⟩),border.2⟩

def replace (f : CNF Nat) (o : Offer) : CNF Nat := outsideRows f o.1 ++ o.2

theorem replace_exact {f : CNF Nat} {o : Offer} (hit : first f = some o) (a : Nat → Bool) :
    (replace f o).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ o.1, b v = a v) ∧ f.eval b = true := by
  cases found : (outsideRows f o.1).eval a with
  | true => exact TwoTerminal.combine_exact a ((first_spec hit).2.2.2.2 a found)
  | false =>
    simp only [replace,CNF.eval_append,found,Bool.false_and,Bool.false_eq_true,false_iff]
    rintro ⟨b,same,model⟩
    have meaning : (outsideRows f o.1).eval b = true := (CNF.eval_eq_true_iff ..).mpr
      fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1
    have outsideEq : (outsideRows f o.1).eval b = (outsideRows f o.1).eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨r,hr,c,hl⟩ := CNF.mem_vars.mp hv
      exact same v ((mem_outside.mp hr).2 (v,c) hl)
    rw [outsideEq,found] at meaning
    contradiction

theorem replace_vars {f : CNF Nat} {o : Offer} (hit : first f = some o) {v : Nat}
    (hv : v ∈ (replace f o).distinctVars) : v ∈ f.distinctVars ∧ v ∉ o.1 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with old | new
  · exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,b,hl⟩),
      (mem_outside.mp old).2 _ hl⟩
  · exact ((first_spec hit).2.2.2.1 r new).2 _ hl

end CanonicalResidual.ThreePortRelative
