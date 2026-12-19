import ResidualNAEQuadraticCliqueDensePairsSoftRetraction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible evalInteger evalInteger_exact)

set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

private theorem live_perm {es fs : List Coupling} (perm : es.Perm fs) :
    (liveNames es).Perm (liveNames fs) := by
  apply (List.perm_ext_iff_of_nodup (Iteration.live_nodup _) (Iteration.live_nodup _)).mpr
  intro v
  rw [Iteration.live_hit,Iteration.live_hit]
  exact exists_congr (fun r => and_congr perm.mem_iff Iff.rfl)

private theorem mass_perm {es fs : List Coupling} (perm : es.Perm fs) : magnitude es = magnitude fs := by
  have h : Budget.edgeMass es = Budget.edgeMass fs := (perm.map _).sum_eq
  rw [magnitude,magnitude,h]

private theorem sum_perm {ns ms : List Nat} (perm : ns.Perm ms) (a : Nat → Bool) :
    total a ns = total a ms := (perm.map _).sum_eq

private theorem defects_perm {ns ms : List Nat} (perm : ns.Perm ms) (a : Nat → Bool) :
    defects a ns = defects a ms := by
  simp only [defects,List.countP_eq_length_filter]
  exact (perm.filter _).length_eq

theorem pad_same_energy {e f : Energy} (ec : Fixed.Canonical e.2) (fc : Fixed.Canonical f.2)
    (same : SameEnergy e f) : SameEnergy (pad e) (pad f) := by
  let aRaw := rawAt (strength e.2) e
  let bRaw := rawAt (strength f.2) f
  have left : pad e = Budget.normalize aRaw := by unfold pad; rw [Fixed.normalize_id ec]
  have right : pad f = Budget.normalize bRaw := by unfold pad; rw [Fixed.normalize_id fc]
  have mass := mass_perm same.2
  have weight : strength e.2 = strength f.2 := by simp only [strength,mass]
  have own : (owners e.2).Perm (owners f.2) :=
    List.Perm.append (List.Perm.refl _) ((live_perm same.2).map (· + 16))
  have neg : (band (owners e.2)).Perm (band (owners f.2)) := own.filter signBand
  have target : aRaw.1 = bRaw.1 := by simp only [aRaw,bRaw,rawAt,weight,own.length_eq,same.1]
  rw [left,right]
  apply same_energy_of_scores (Fixed.normalize_canonical _) (Fixed.normalize_canonical _)
  intro a
  rw [normalize_score,normalize_score,target]
  have source : energyCost a (e.2.map sourceRow) = energyCost a (f.2.map sourceRow) :=
    ((same.2.map sourceRow).map (couplingCost a)).sum_eq
  have locked : energyCost a ((owners e.2).map (lockRow (strength e.2))) =
      energyCost a ((owners f.2).map (lockRow (strength f.2))) := by
    rw [weight]
    exact ((own.map (lockRow (strength f.2))).map (couplingCost a)).sum_eq
  have neutral : energyCost a (neutralRows (magnitude e.2) (owners e.2)) =
      energyCost a (neutralRows (magnitude f.2) (owners f.2)) := by
    rw [neutral_formula,neutral_formula,mass,sum_perm own a,sum_perm neg a,defects_perm own a,defects_perm neg a]
  have append (xs ys : List Coupling) : energyCost a (xs ++ ys) = energyCost a xs + energyCost a ys := by
    simp [energyCost]
  have value : energyCost a aRaw.2 = energyCost a bRaw.2 := by
    simp only [aRaw,bRaw,rawAt,append,source,locked,neutral]
  rw [← evalInteger_exact,← evalInteger_exact] at value
  exact congrArg (fun z : Int => z - bRaw.1) (by exact_mod_cast value)

private theorem pad_clean (e : Energy) : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _

private theorem pad_normalize (e : Energy) : pad (Budget.normalize e) = pad e := by
  unfold pad
  rw [Fixed.normalize_id (Fixed.normalize_canonical e)]

private theorem collapse_clean (e : Energy) : Fixed.Canonical (collapse e).2 :=
  Fixed.transport_canonical _ _

attribute [local irreducible] pad collapse

def sameEnergyCheck (e f : Energy) : Bool := (e.1 == f.1) && ParityQuotient.fits e.2 f.2

def recognize (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  let r := collapse c
  if sameEnergyCheck c (pad r) then some r else none

theorem same_energy_check_exact {e f : Energy} (ec : Fixed.Canonical e.2) :
    sameEnergyCheck e f = true ↔ SameEnergy e f := by
  change ((e.1 == f.1) && ParityQuotient.fits e.2 f.2) = true ↔ SameEnergy e f
  constructor
  · intro h
    obtain ⟨t,rows⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨beq_iff_eq.mp t,ParityQuotient.fits_perm ec rows⟩
  · rintro ⟨t,rows⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr t, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rows.length_eq,?_⟩⟩
    exact List.all_eq_true.mpr (fun r hr => List.contains_iff_mem.mpr (rows.subset hr))

theorem recognize_exact {e r : Energy} (hit : recognize e = some r) : Feasible r ↔ Feasible e := by
  let c := Budget.normalize e
  let q := collapse c
  change (if sameEnergyCheck c (pad q) then some q else none) = some r at hit
  cases accepted : sameEnergyCheck c (pad q)
  · simp only [accepted,Bool.false_eq_true,ite_false] at hit
    cases hit
  · have eq : q = r := Option.some.inj (by simpa only [accepted,ite_true] using hit)
    obtain ⟨t,rows⟩ := (same_energy_check_exact (Fixed.normalize_canonical e)).mp accepted
    have same : Feasible c ↔ Feasible (pad q) := by
      apply exists_congr
      intro a
      have equal : energyCost a c.2 = energyCost a (pad q).2 := (rows.map _).sum_eq
      rw [t,equal]
    exact eq ▸ ((pad_exact q).symm.trans (same.symm.trans (Budget.normalize_feasible e)))

theorem recognize_pad (e : Energy) : recognize (pad e) = some (collapse (pad e)) := by
  have clean := pad_clean e
  have qclean := collapse_clean (pad e)
  have same := pad_same_energy qclean (Fixed.normalize_canonical e) (collapse_pad e)
  rw [pad_normalize] at same
  have hit : sameEnergyCheck (pad e) (pad (collapse (pad e))) = true :=
    (same_energy_check_exact clean).mpr ⟨same.1.symm,same.2.symm⟩
  simp only [recognize,Fixed.normalize_id clean,hit,ite_true]

private abbrev N := encNat
private abbrev E := encEnergy
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev B := encBool

theorem collapse_poly : ComputableInPolyTime collapse E E := by
  unfold collapse
  let ns := live_poly.comp (snd encIntBin Ws)
  let rep := binary_sub' (binary_div' (id' (encIn := N)) (const 2)) (const 16)
  let entry := (id' (encIn := N)).prod (rep.prod (const (encOut := B) false))
  exact Budget.transport_poly.comp (((map entry).comp ns).prod (id' (encIn := E)))

theorem recognize_poly : ComputableInPolyTime recognize E (encOption E) := by
  let c := Recover.normalize_poly
  let q := collapse_poly.comp c
  let restored := pad_poly.comp q
  let equal := beq c.fst' restored.fst'
  let fits := ParityQuotient.fits_poly.comp (c.snd'.prod restored.snd')
  exact (bool_and' equal fits).ite ((optionSome E).comp q) (const none)

def retract (e : Energy) : Energy := (recognize e).getD e

theorem retract_exact (e : Energy) : Feasible (retract e) ↔ Feasible e := by
  cases hit : recognize e with
  | none => simp only [retract,hit,Option.getD_none]
  | some r => simpa only [retract,hit,Option.getD_some] using recognize_exact hit

theorem retract_poly : ComputableInPolyTime retract E E := by
  have step := optionElimWithInput (body := fun (_ : Energy) r => r) recognize_poly
    (id' (encIn := E)) (snd E E)
  exact step.of_enc_eq (fun e => by cases hit : recognize e <;> simp [retract,hit])

private def control (target : Int) : Energy := (target,[((1,2),3),((1,3),-2),((2,3),1)])

private def observed (target : Int) : Nat × Option (Int × Nat) :=
  let e := pad (control target)
  (e.2.length,(recognize e).map (fun q => (q.1,q.2.length)))

#guard observed (-6) == (703,some (-6,3))
#guard observed (-7) == (703,some (-7,3))
#guard (let e := pad (control (-6)); recognize (e.1,e.2.tail)).isNone

#print axioms pad_same_energy
#print axioms recognize_exact
#print axioms recognize_pad
#print axioms collapse_poly
#print axioms recognize_poly
#print axioms retract_exact
#print axioms retract_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
