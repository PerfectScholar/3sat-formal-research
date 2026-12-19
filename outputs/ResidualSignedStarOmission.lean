import ResidualBinaryOmissionGraphNative

namespace CanonicalResidual.SeedAutarky.OmissionGraph

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AutarkyWidth (Autarky)
open ReciprocalAutarky (bad bad_mem)

def star (f : CNF Nat) (p : Lit) : CNF Nat :=
  (bad f p).map (fun r => r.filter (fun l => l.1 != p.1))

theorem star_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (p : Lit) :
    ∀ r ∈ star f p,r.length ≤ 2 := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨source,touched,_⟩ := bad_mem.mp hs
  have drop : (s.filter (fun l => l.1 != p.1)).length < s.length := by
    have sub : (s.filter (fun l => l.1 != p.1)).Sublist s := List.filter_sublist
    apply lt_of_le_of_ne sub.length_le
    intro size
    have same := sub.eq_of_length size
    have stays : p.negate ∈ s.filter (fun l => l.1 != p.1) := same.symm ▸ touched
    exact (bne_iff_ne.mp (List.mem_filter.mp stays).2) rfl
  have cap := width s source
  omega

theorem star_payment {f : CNF Nat} {p : Lit} {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f d a) (chosen : Consensus.Holds d a p) :
    ∀ r ∈ star f p,∃ l ∈ r,Consensus.Holds d a l := by
  intro r hr
  obtain ⟨original,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨source,touched,unpaid⟩ := bad_mem.mp used
  obtain ⟨l,hl,inside,value⟩ := safe original source ⟨p.negate,touched,chosen.1⟩
  have different : l.1 ≠ p.1 := by
    intro same
    have polarity : l.2 = p.2 := value.symm.trans ((congrArg a same).trans chosen.2)
    exact unpaid ((Prod.ext same polarity) ▸ hl)
  exact ⟨l,List.mem_filter.mpr ⟨hl,bne_iff_ne.mpr different⟩,inside,value⟩

def starReport (f : CNF Nat) (p : Lit) : Report := summarize (star f p)

theorem star_report_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (p : Lit) (omitted : Names) :
    allows (starReport f p) omitted = true ↔ PaysWithout (star f p) omitted :=
  summarize_exact (star_width width p) omitted

theorem autarky_passes {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {d : Finset Nat}
    {p : Lit} {a : Nat → Bool} (safe : Autarky f d a) (chosen : Consensus.Holds d a p)
    {omitted : Names} (off : ∀ v ∈ omitted,v ∉ d) :
    allows (starReport f p) omitted = true := by
  apply (star_report_exact width p omitted).mpr
  refine ⟨a,(cut_eval ..).mpr (fun r hr => ?_)⟩
  obtain ⟨l,hl,assigned,good⟩ := star_payment safe chosen r hr
  exact ⟨l,hl,fun dropped => off l.1 dropped assigned,(Literal.eval_eq_true_iff ..).mpr good⟩

theorem mandatory_name {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {d : Finset Nat}
    {p : Lit} {a : Nat → Bool} (safe : Autarky f d a) (chosen : Consensus.Holds d a p)
    {v : Nat} (blocked : allows (starReport f p) [v] = false) : v ∈ d := by
  by_contra unused
  have yes := autarky_passes width safe chosen (omitted := [v]) (fun w hw =>
    (List.mem_singleton.mp hw).symm ▸ unused)
  rw [blocked] at yes
  contradiction

theorem mandatory_one_of_two {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {d : Finset Nat}
    {p : Lit} {a : Nat → Bool} (safe : Autarky f d a) (chosen : Consensus.Holds d a p)
    {v w : Nat} (blocked : allows (starReport f p) [v,w] = false) : v ∈ d ∨ w ∈ d := by
  by_contra! both
  have yes := autarky_passes width safe chosen (omitted := [v,w]) (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    exact hx.elim (fun eq => eq.symm ▸ both.1) (fun eq => eq.symm ▸ both.2))
  rw [blocked] at yes
  contradiction

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev A := encPair C L

private theorem select_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => bad p.1 p.2) A C := by
  let l := (fst A R).snd'
  let r := snd A R
  have test := bool_and' (contains r (SeedAutarky.negate_poly.comp l)) (bool_not.comp (contains r l))
  exact filterWithInput (test := fun (p : CNF Nat × Lit) r =>
    r.contains p.2.negate && !(r.contains p.2)) (fst C L) test

theorem star_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => star p.1 p.2) A C := by
  let E := encPair A R
  let var := (fst E L).fst'.snd'.fst'
  let q := (snd E L).fst'
  have row := filterWithInput (test := fun (p : (CNF Nat × Lit) × Clause Nat) l => l.1 != p.1.2.1)
    (snd A R) (bool_not.comp (beq q var))
  exact mapWithInput (f := fun (p : CNF Nat × Lit) r => r.filter (fun l => l.1 != p.2.1)) select_poly row

theorem star_report_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => starReport p.1 p.2) A encReport :=
  summarize_poly.comp star_poly

open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_poly)

def catalog (f : CNF Nat) : List (Lit × Report) :=
  (vertices f).map (fun l => (l,starReport f l))

theorem catalog_poly : ComputableInPolyTime catalog C (encList (encPair L encReport)) :=
  mapWithInput (f := fun (f : CNF Nat) l => (l,starReport f l)) vertices_poly
    ((snd C L).prod star_report_poly)

end CanonicalResidual.SeedAutarky.OmissionGraph
