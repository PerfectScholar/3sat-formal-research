import ResidualSingletonScope
import ResidualHornPairNative

namespace CanonicalResidual.SingletonScope

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open SignedPropagationSubstitution (tautology tautology_true)

def normalize (f : CNF Nat) : CNF Nat :=
  (f.map List.dedup).filter (fun r => !tautology r)

private theorem dedup_eval (r : Clause Nat) (a : Nat → Bool) : Clause.eval a r.dedup = r.eval a := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem normalize_eval (f : CNF Nat) (a : Nat → Bool) : (normalize f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    rw [← dedup_eval]
    cases hit : tautology r.dedup with
    | true => exact tautology_true _ a hit
    | false => exact model _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hr,by simp [hit]⟩)
  · intro model r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    exact (dedup_eval q a).trans (model q hq)

theorem normalize_clean (f : CNF Nat) : Clean (normalize f) := by
  intro r hr
  obtain ⟨seen,notTaut⟩ := List.mem_filter.mp hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp seen
  apply (List.nodup_map_iff_inj_on (List.nodup_dedup _)).mpr
  rintro ⟨v,b⟩ hL ⟨w,c⟩ hR eq
  change v = w at eq
  subst w
  by_cases bit : b = c
  · subst c
    rfl
  · have flipped : PropagationRepair.opposite (v,b) = (v,c) := by
      cases b <;> cases c <;> simp_all [PropagationRepair.opposite]
    have yes : tautology q.dedup = true := List.any_eq_true.mpr ⟨(v,b),hL,
      List.contains_iff_mem.mpr (by rwa [flipped])⟩
    simp [yes] at notTaut

theorem normalize_fixed {f : CNF Nat} (clean : Clean f) : normalize f = f := by
  have unique : f.map List.dedup = f := by
    conv_rhs => rw [← List.map_id f]
    apply List.map_congr_left
    intro r hr
    exact List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (clean r hr))
  rw [normalize,unique]
  apply List.filter_eq_self.mpr
  intro r hr
  have no : tautology r = false := Bool.eq_false_iff.mpr (by
    intro bad
    obtain ⟨l,hl,flip⟩ := List.any_eq_true.mp bad
    have n := clean r hr
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst n)).mp n
    have eq := inj l hl _ (List.contains_iff_mem.mp flip) rfl
    obtain ⟨v,b⟩ := l
    cases b <;> simp [PropagationRepair.opposite] at eq)
  simp [no]

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev P := encPair C N

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  (filter (bool_not.comp HornPair.tautology_poly)).comp (map (AutarkyProfile.dedup_poly L))

theorem neighbors_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => neighbors p.1 p.2) P Ns := by
  let f := fst C N
  let v := snd C N
  let localPart := TwoTerminal.localRows_poly.comp (f.prod (cons' v (const [])))
  let names := (CNF.computableInPolyTime_distinctVars N).comp localPart
  exact filterWithInput (test := fun (p : CNF Nat × Nat) w => w != p.2) names
    (bool_not.comp (beq (snd P N) (fst P N).snd'))

theorem pool_poly : ComputableInPolyTime pool C Ns := by
  have small := unary_le' ((length_list N).comp neighbors_poly) (const 2)
  exact filterWithInput (test := low) (CNF.computableInPolyTime_distinctVars N) small

private theorem pick_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => pick p.1 p.2) (encPair Ns R) (encOption N) := by
  let Q := encPair Ns R
  exact findWithInput (test := fun (p : Names × Clause Nat) v => CommonPivot.touches v p.2)
    (fst Ns R) (UniformAutarky.touchesAt_poly.comp ((snd Q N).prod (fst Q N).snd'))

theorem removed_poly : ComputableInPolyTime removed C Ns := by
  let X := encPair C Ns
  let W := encPair X R
  have wide : ComputableInPolyTime (fun r : Clause Nat => decide (2 < r.length)) R encBool := by fun_prop
  have batch : ComputableInPolyTime (fun f : CNF Nat => (f.filter (fun r => decide (2 < r.length)),pool f))
      C X := (filter wide).prod pool_poly
  have choose := pick_poly.comp ((fst X R).snd'.prod (snd X R))
  have one := cons' (snd W N) (const (encOut := Ns) [])
  have list := optionElimWithInput (body := fun (_ : (CNF Nat × Names) × Clause Nat) v => [v])
    choose (const []) one
  have toList : ComputableInPolyTime (fun p : (CNF Nat × Names) × Clause Nat => (pick p.1.2 p.2).toList)
      W Ns := list.of_enc_eq (fun p => by
        simp only [Function.comp_apply]
        cases pick p.1.2 p.2 <;> rfl)
  have emit := flatMapWithInput (f := fun (p : CNF Nat × Names) (r : Clause Nat) => (pick p.2 r).toList)
    (fst C Ns) toList
  exact (emit.comp batch).of_enc_eq (fun f => by simp [removed,List.filterMap_eq_flatMap_toList])

theorem scope_poly : ComputableInPolyTime scope C Ns := by
  let Q := encPair C Ns
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)
  have fresh := filterWithInput (test := fun (p : CNF Nat × Names) v => !p.2.contains v) names
    (bool_not.comp (contains (fst Q N).snd' (snd Q N)))
  exact fresh.comp (id'.prod removed_poly)

def runClean (f : CNF Nat) : Option Bool := ScopedComponentProjection.run 1 (f,scope f)
def run (f : CNF Nat) : Option Bool := runClean (normalize f)

theorem clean_finishes_iff {f : CNF Nat} (clean : Clean f) :
    (runClean f).isSome = true ↔ Criterion f := by
  change (ScopedComponentProjection.run 1 (f,scope f)).isSome = true ↔ _
  rw [ScopedComponentProjection.run_finishes]
  exact ⟨criterion_of_covered,inferred_covers clean⟩

theorem run_finishes_iff (f : CNF Nat) :
    (run f).isSome = true ↔ ∃ scope : Names, ScopedParallelProjection.Covered 1 (normalize f,scope) :=
  (clean_finishes_iff (normalize_clean f)).trans (scope_exists_iff (normalize_clean f)).symm

theorem run_finishes_clean_iff {f : CNF Nat} (clean : Clean f) :
    (run f).isSome = true ↔ ∃ scope : Names, ScopedParallelProjection.Covered 1 (f,scope) := by
  simpa only [normalize_fixed clean] using run_finishes_iff f

theorem run_exact {f : CNF Nat} {b : Bool} (reply : run f = some b) :
    b = true ↔ f.Satisfiable :=
  (ScopedComponentProjection.run_exact (p := (normalize f,scope (normalize f))) reply).trans
    (exists_congr (fun a => by rw [normalize_eval]))

theorem runClean_poly : ComputableInPolyTime runClean C (encOption encBool) :=
  (ScopedComponentProjection.run_poly 1).comp (id'.prod scope_poly)

theorem run_poly : ComputableInPolyTime run C (encOption encBool) := runClean_poly.comp normalize_poly

end CanonicalResidual.SingletonScope
