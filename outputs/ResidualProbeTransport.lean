import ResidualProbeAutarky

/-! Transfer bounded refutations through coordinate changes and both recovery layers. -/
namespace CanonicalResidual.Probe

open Cslib.Logic.PL AutarkyWidth
open SignedPropagationSubstitution (signedValue)

private def renameLit (rename : Nat → Nat) (flip : Nat → Bool) (l : Literal Nat) : Literal Nat :=
  (rename l.1,signedValue l.2 (flip l.1))

def transform (rename : Nat → Nat) (flip : Nat → Bool) (f : CNF Nat) : CNF Nat :=
  f.map (List.map (renameLit rename flip))

theorem transform_eq (rename : Nat → Nat) (flip : Nat → Bool) (f : CNF Nat) :
    transform rename flip f = (PolarityChange.formula flip f).relabel rename := by
  simp [transform,renameLit,PolarityChange.formula,PolarityChange.row,PolarityChange.lit,
    CNF.relabel,Clause.relabel,List.map_map,Function.comp_def]

private theorem renameLit_inj (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) : Function.Injective (renameLit rename flip) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ same
  have eq : v = w := inj (congrArg Prod.fst same)
  subst w
  have bit : signedValue b (flip v) = signedValue c (flip v) := congrArg Prod.snd same
  cases h : flip v <;> cases b <;> cases c <;> simp [signedValue,h] at bit ⊢

private theorem renamed_neg (rename : Nat → Nat) (flip : Nat → Bool) (v : Nat) (b : Bool) :
    renameLit rename flip (v,!b) = (rename v,!signedValue b (flip v)) := by
  cases h : flip v <;> cases b <;> simp [renameLit,signedValue,h]

private theorem restrict_transform (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (f : CNF Nat) (v : Nat) (b : Bool) :
    (transform rename flip f).restrict (rename v) (signedValue b (flip v)) =
      transform rename flip (f.restrict v b) := by
  let atLit := renameLit rename flip
  have same (l q : Literal Nat) : atLit l = atLit q ↔ l = q := (renameLit_inj rename flip inj).eq_iff
  have hit (r : Clause Nat) : atLit (v,b) ∈ r.map atLit ↔ (v,b) ∈ r := by
    simp [List.mem_map,same]
  unfold transform CNF.restrict
  change ((f.map (List.map atLit)).filter (fun r => decide (atLit (v,b) ∉ r))).map
    (List.filter (· ≠ (rename v,!signedValue b (flip v)))) =
      ((f.filter (fun r => decide ((v,b) ∉ r))).map (List.filter (· ≠ (v,!b)))).map (List.map atLit)
  rw [← renamed_neg rename flip]
  simp only [List.filter_map,List.map_map,Function.comp_def,hit]
  apply List.map_congr_left
  intro r _
  apply congrArg (List.map atLit)
  apply List.filter_congr
  intro l _
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using not_congr (same l (v,!b))

theorem Trace.transform {k : Nat} {f : CNF Nat} (h : Trace k f)
    (rename : Nat → Nat) (flip : Nat → Bool) (inj : Function.Injective rename) :
    Trace k (Probe.transform rename flip f) := by
  induction h with
  | empty found => exact .empty (List.mem_map_of_mem found)
  | @unit k f l found _ ih =>
    obtain ⟨v,b⟩ := l
    have row := List.mem_map_of_mem (f := List.map (renameLit rename flip)) found
    exact .unit (rename v,signedValue b (flip v)) row ((restrict_transform rename flip inj f v b).symm ▸ ih)
  | @split k f v _ _ ih0 ih1 =>
    have lo := (restrict_transform rename flip inj f v false).symm ▸ ih0
    have hi := (restrict_transform rename flip inj f v true).symm ▸ ih1
    cases h : flip v
    · exact .split (rename v) (by simpa [signedValue,h] using lo) (by simpa [signedValue,h] using hi)
    · exact .split (rename v) (by simpa [signedValue,h] using hi) (by simpa [signedValue,h] using lo)

theorem Trace.relabel {k : Nat} {f : CNF Nat} (h : Trace k f) (fn : Nat → Nat) (inj : Function.Injective fn) :
    Trace k (f.relabel fn) := by
  have same : Probe.transform fn (fun _ => false) f = f.relabel fn := by
    simp [Probe.transform,renameLit,signedValue,CNF.relabel,Clause.relabel]
  rw [← same]
  exact h.transform fn _ inj

theorem Trace.change {k : Nat} {f : CNF Nat} (h : Trace k f) (flip : Nat → Bool) :
    Trace k (PolarityChange.formula flip f) := by
  have moved := h.transform id flip Function.injective_id
  simpa [transform_eq] using moved

private theorem erase_plans {k : Nat} {f g : CNF Nat} (h : Trace k g) (sub : g ⊆ f)
    (ps : List FenceLinks.Plan)
    (plans : ∀ p ∈ ps, Autarky f p.1.toFinset (FenceLinks.value f p)) :
    Trace k (UniformAutarky.erase (ps.flatMap Prod.fst) g) := by
  induction ps generalizing g with
  | nil =>
    have same : UniformAutarky.erase [] g = g :=
      List.filter_eq_self.mpr (fun _ _ => by simp [UniformAutarky.touches])
    simpa only [List.flatMap_nil,same] using h
  | cons p rest ih =>
    rw [List.flatMap_cons,AutarkyProfile.erase_append]
    exact ih (h.erase (fun r hr => plans p List.mem_cons_self r (sub hr)))
      (fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1)
      (fun q hq => plans q (List.mem_cons_of_mem _ hq))

private theorem erase_certifiedPair {k : Nat} {f g : CNF Nat} (h : Trace k g) (sub : g ⊆ f) :
    Trace k (UniformAutarky.erase (TwoLayerRecovery.certifiedPair f) g) := by
  have first : Autarky f (GuardAlignment.certified f).toFinset (GuardDiscovery.value f) := by
    unfold GuardAlignment.certified
    split
    · exact (GuardDiscovery.safe_iff f).mp (by assumption)
    · simp [Autarky]
  unfold TwoLayerRecovery.certifiedPair FenceLinks.chosen
  rw [AutarkyProfile.erase_append]
  exact erase_plans (h.erase (fun r hr => first r (sub hr)))
    (fun _ hr => UniformAutarky.mem_erase.mpr ⟨sub (UniformAutarky.mem_erase.mp hr).1,
      (UniformAutarky.mem_erase.mp hr).2⟩)
    _ (fun p hp => (FenceLinks.check_iff ..).mp (List.mem_filter.mp hp).2)

private theorem erase_change (mask : Nat → Bool) (d : List Nat) (g : CNF Nat) :
    UniformAutarky.erase d (PolarityChange.formula mask g) =
      PolarityChange.formula mask (UniformAutarky.erase d g) := by
  unfold UniformAutarky.erase PolarityChange.formula
  rw [List.filter_map]
  apply congrArg (List.map (PolarityChange.row mask))
  apply List.filter_congr
  intro r _
  simp only [PolarityChange.row,UniformAutarky.touches,List.any_map,Function.comp_def]
  rfl

private theorem erase_trial {k : Nat} {f g : CNF Nat} (h : Trace k g) (sub : g ⊆ f) (extra : List Nat) :
    Trace k (UniformAutarky.erase (TwoLayerRecovery.trial f extra) g) := by
  let mask := GuardAlignment.inferred f extra
  have sub' : PolarityChange.formula mask g ⊆ PolarityChange.formula mask f := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact List.mem_map_of_mem (sub hq)
  have moved := erase_certifiedPair (h.change mask) sub'
  rw [erase_change] at moved
  have after := moved.change mask
  rw [PolarityChange.formula_inverse] at after
  simpa only [TwoLayerRecovery.trial,TwoLayerRecovery.orient_eq,mask] using after

theorem Trace.twoLayer {k : Nat} {f : CNF Nat} (h : Trace k f) :
    Trace k (TwoLayerRecovery.step f) := by
  have trials (g : CNF Nat) (sub : g ⊆ f) (hg : Trace k g) (extra : List (List Nat)) :
      Trace k (UniformAutarky.erase (extra.flatMap (TwoLayerRecovery.trial f)) g) := by
    induction extra generalizing g with
    | nil =>
      have same : UniformAutarky.erase [] g = g :=
        List.filter_eq_self.mpr (fun _ _ => by simp [UniformAutarky.touches])
      simpa only [List.flatMap_nil,same] using hg
    | cons x xs ih =>
      rw [List.flatMap_cons,AutarkyProfile.erase_append]
      exact ih _ (fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1) (erase_trial hg sub x)
  unfold TwoLayerRecovery.step TwoLayerRecovery.selected
  rw [AutarkyProfile.erase_append]
  exact trials _ (UniformAutarky.erase_sublist _ _).subset (erase_certifiedPair h (fun _ v => v)) _

end CanonicalResidual.Probe

#print axioms CanonicalResidual.Probe.Trace.transform
#print axioms CanonicalResidual.Probe.Trace.twoLayer
