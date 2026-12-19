import ResidualReciprocalAutarky

/-! Combining verified domains does not require their partial assignments to agree. -/
namespace CanonicalResidual.ReciprocalAutarky

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (Autarky)

set_option maxHeartbeats 650000

private theorem erase_one_exact {f : CNF Nat} {d : List Nat} {value : Nat → Bool}
    (safe : Autarky f d.toFinset value) (a : Nat → Bool) :
    (UniformAutarky.erase d f).eval a = true ↔ ∃ b, f.eval b = true ∧ ∀ v ∉ d,b v = a v := by
  constructor
  · intro yes
    let b (v : Nat) := if v ∈ d.toFinset then value v else a v
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,fun v h => ite_eq_right (by simpa using h)⟩
    intro r hr
    cases touch : UniformAutarky.touches d r with
    | false =>
      have kept : r ∈ UniformAutarky.erase d f := List.mem_filter.mpr ⟨hr,by simp [touch]⟩
      have agrees : r.eval b = r.eval a := Clause.eval_congr (fun l h => ite_eq_right ((UniformAutarky.mem_erase.mp kept).2 l h))
      exact agrees.trans ((CNF.eval_eq_true_iff ..).mp yes r kept)
    | true =>
      obtain ⟨l,used,inside,hit⟩ := safe r hr ((UniformAutarky.touches_iff ..).mp touch)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp only [b,ite_eq_left inside,hit]⟩
  · rintro ⟨b,model,agrees⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨orig,off⟩ := UniformAutarky.mem_erase.mp hr
    have same : r.eval b = r.eval a :=
      Clause.eval_congr (fun l h => agrees l.1 (by simpa using off l h))
    exact same.symm.trans ((CNF.eval_eq_true_iff ..).mp model r orig)

abbrev Certificate := List Nat × (Nat → Bool)

theorem erase_family_exact {f : CNF Nat} (ds : List Certificate)
    (all : ∀ d ∈ ds,Autarky f d.1.toFinset d.2) (a : Nat → Bool) :
    (UniformAutarky.erase (ds.flatMap Prod.fst) f).eval a = true ↔
      ∃ b,f.eval b = true ∧ ∀ v ∉ ds.flatMap Prod.fst,b v = a v := by
  induction ds generalizing f a with
  | nil =>
    have same : UniformAutarky.erase [] f = f := by
      apply List.filter_eq_self.mpr
      intro _ _
      simp [UniformAutarky.touches]
    rw [List.flatMap_nil,same]
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,fun ⟨b,yes,agree⟩ => by
      have same : f.eval b = f.eval a := CNF.eval_congr (fun v _ => agree v (List.not_mem_nil))
      exact same.symm.trans yes⟩
  | cons d rest ih =>
    simp only [List.flatMap_cons,AutarkyProfile.erase_append]
    have one := erase_one_exact (all d List.mem_cons_self)
    have inherited : ∀ p ∈ rest,Autarky (UniformAutarky.erase d.1 f) p.1.toFinset p.2 :=
      fun p hp r hr => all p (List.mem_cons_of_mem _ hp) r (UniformAutarky.mem_erase.mp hr).1
    rw [ih inherited]
    constructor
    · rintro ⟨c,model,outer⟩
      obtain ⟨b,source,inner⟩ := (one c).mp model
      exact ⟨b,source,fun v outside =>
        (inner v (fun h => outside (List.mem_append_left _ h))).trans
          (outer v (fun h => outside (List.mem_append_right _ h)))⟩
    · rintro ⟨b,model,agrees⟩
      let c (v : Nat) : Bool := if v ∈ d.1 then a v else b v
      refine ⟨c,(one c).mpr ⟨b,model,fun v h => (ite_eq_right h).symm⟩,?_⟩
      intro v off
      by_cases on : v ∈ d.1
      · exact ite_eq_left on
      · exact (ite_eq_right on).trans (agrees v (fun h => (List.mem_append.mp h).elim on off))

theorem erase_covered_exact {f : CNF Nat} {names : List Nat}
    (covered : ∀ v ∈ names, ∃ p : Certificate,
      v ∈ p.1 ∧ p.1 ⊆ names ∧ Autarky f p.1.toFinset p.2) (a : Nat → Bool) :
    (UniformAutarky.erase names f).eval a = true ↔ ∃ b,f.eval b = true ∧ ∀ v ∉ names,b v = a v := by
  classical
  have pick (v : Nat) : ∃ p : Certificate,v ∈ names →
      v ∈ p.1 ∧ p.1 ⊆ names ∧ Autarky f p.1.toFinset p.2 := by
    by_cases active : v ∈ names
    · obtain ⟨p,safe⟩ := covered v active
      exact ⟨p,fun _ => safe⟩
    · exact ⟨([],fun _ => false),fun h => (active h).elim⟩
  choose picks valid using pick
  let ds := names.map picks
  have all (p : Certificate) (h : p ∈ ds) : Autarky f p.1.toFinset p.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact (valid v hv).2.2
  have same (v : Nat) : v ∈ ds.flatMap Prod.fst ↔ v ∈ names := by
    constructor
    · intro used
      obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp used
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      exact (valid u hu).2.1 h
    · intro used
      exact List.mem_flatMap.mpr ⟨picks v,List.mem_map_of_mem used,(valid v used).1⟩
  have equal (v : Nat) : names.contains v = (ds.flatMap Prod.fst).contains v :=
    Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using (same v).symm)
  have erased : UniformAutarky.erase names f = UniformAutarky.erase (ds.flatMap Prod.fst) f := by
    simp only [UniformAutarky.erase,UniformAutarky.touches,equal]
  rw [erased,erase_family_exact ds all a]
  simp only [same]

#print axioms erase_covered_exact

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b,f.eval b = true ∧ ∀ v ∉ domain f,b v = a v := by
  apply erase_covered_exact (f := f)
  intro v used
  obtain ⟨ds,values,hit,within,_,safe⟩ := domain_certificate used
  exact ⟨(ds,values),hit,within,safe⟩

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,yes⟩ => let ⟨b,model,_⟩ := (step_exact f a).mp yes; ⟨b,model⟩,
    fun ⟨a,model⟩ => ⟨a,(step_exact f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩⟩

theorem step_drops {f : CNF Nat} (someName : domain f ≠ []) : (step f).length < f.length := by
  apply lt_of_le_of_ne (step_sublist f).length_le
  intro eq
  have same := (step_sublist f).eq_of_length eq
  obtain ⟨v,chosen⟩ := List.exists_mem_of_ne_nil _ someName
  obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp (domain_live chosen)
  have kept : r ∈ step f := same.symm ▸ used
  exact ((UniformAutarky.mem_erase.mp kept).2 (v,b) hit) (List.mem_toFinset.mpr chosen)

theorem step_eq_iff (f : CNF Nat) : step f = f ↔ domain f = [] := by
  constructor
  · intro h
    by_contra! ne
    have := step_drops ne
    simp [h] at this
  · intro h
    simp [step,h,UniformAutarky.erase,UniformAutarky.touches]

def closure (f : CNF Nat) : CNF Nat := (step^[f.length]) f

theorem rounds_sublist (f : CNF Nat) (n : Nat) : ((step^[n]) f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

theorem rounds_sat (f : CNF Nat) (n : Nat) : ((step^[n]) f).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih

theorem closure_sat (f : CNF Nat) : (closure f).Satisfiable ↔ f.Satisfiable := rounds_sat f _

private theorem fixed_after (n : Nat) (f : CNF Nat) (bound : f.length ≤ n) : domain ((step^[n]) f) = [] := by
  induction n generalizing f with
  | zero =>
    change domain f = []
    by_contra! ne
    have drop := step_drops ne
    omega
  | succ n ih =>
    by_cases none : domain f = []
    · rw [Function.iterate_fixed ((step_eq_iff f).mpr none)]
      exact none
    · have drop := step_drops none
      rw [Function.iterate_succ_apply]
      exact ih (step f) (by omega)

theorem closure_fixed (f : CNF Nat) : domain (closure f) = [] := fixed_after _ f (Nat.le_refl _)

end CanonicalResidual.ReciprocalAutarky
