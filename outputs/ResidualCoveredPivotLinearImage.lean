import ResidualCoveredPivotLinear
import ResidualSilentPivotCross
import ResidualHornOrientation

namespace CanonicalResidual.CoveredPivot.Linear

open Cslib.Logic.PL Finset DistinctSupports
open SignedPropagationSubstitution (Substitution signedValue)
open SilentPivot (mappedRow mem_mappedRow)
open HornPair (LinearThree)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 740000

def image (s : Substitution Nat) (f : CNF Nat) : CNF Nat := (f.map (mappedRow s)).dedup

def LiveInjective (s : Substitution Nat) (f : CNF Nat) : Prop :=
  ∀ {x y}, x ∈ f.vars → y ∈ f.vars → (s x).1 = (s y).1 → x = y

theorem image_mem {s : Substitution Nat} {f : CNF Nat} {r : Clause Nat} :
    r ∈ image s f ↔ ∃ old ∈ f,mappedRow s old = r := by
  simp only [image,List.mem_dedup,List.mem_map]

private theorem mapped_support (s : Substitution Nat) (r : Clause Nat) :
    support (mappedRow s r) = (support r).image (fun n => (s n).1) := by
  ext v
  simp only [support_mem,Finset.mem_image]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_mappedRow.mp hl
    exact ⟨p.1,⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨x,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨SignedPropagationSubstitution.rename s p,mem_mappedRow.mpr ⟨p,hp,rfl⟩,rfl⟩

private theorem support_live {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {v : Nat} (hv : v ∈ support r) : v ∈ f.vars := by
  obtain ⟨p,hp,rfl⟩ := support_mem.mp hv
  exact CNF.mem_vars.mpr ⟨r,hr,p.2,by simpa only [Prod.eta] using hp⟩

theorem image_linear {s : Substitution Nat} {f : CNF Nat} (shape : LinearThree f) (inj : LiveInjective s f) :
    LinearThree (image s f) := by
  constructor
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := image_mem.mp hr
    obtain ⟨width,names⟩ := shape.1 p hp
    refine ⟨by simpa [mappedRow] using width,?_⟩
    rw [mapped_support,Finset.card_image_of_injOn (fun _ hx _ hy => inj (support_live hp hx) (support_live hp hy)),names]
  · intro r hr t ht different
    obtain ⟨p,hp,rfl⟩ := image_mem.mp hr
    obtain ⟨q,hq,rfl⟩ := image_mem.mp ht
    have apart : p ≠ q := fun same => different (congrArg (mappedRow s) same)
    rw [mapped_support,mapped_support]
    have sub : ((support p).image (fun n => (s n).1) ∩ (support q).image (fun n => (s n).1)) ⊆
        ((support p) ∩ (support q)).image (fun n => (s n).1) := by
      intro w hw
      obtain ⟨first,second⟩ := Finset.mem_inter.mp hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp first
      obtain ⟨y,hy,same⟩ := Finset.mem_image.mp second
      have eq : y = x := inj (support_live hq hy) (support_live hp hx) same
      exact Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,eq ▸ hy⟩,rfl⟩
    exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans (shape.2 p hp q hq apart)

private theorem mapped_vars {s : Substitution Nat} {f : CNF Nat} {v : Nat} :
    v ∈ (image s f).vars ↔ ∃ x ∈ f.vars,(s x).1 = v := by
  constructor
  · intro seen
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
    obtain ⟨p,hp,rfl⟩ := image_mem.mp hr
    obtain ⟨l,used,eq⟩ := mem_mappedRow.mp hl
    exact ⟨l.1,support_live hp (support_mem.mpr ⟨l,used,rfl⟩),congrArg Prod.fst eq⟩
  · rintro ⟨x,used,rfl⟩
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    have mapped : ((s x).1,signedValue b (s x).2) ∈ mappedRow s r := mem_mappedRow.mpr ⟨(x,b),hl,rfl⟩
    exact CNF.mem_vars.mpr ⟨_,image_mem.mpr ⟨r,hr,rfl⟩,_,mapped⟩

theorem image_name_count {s : Substitution Nat} {f : CNF Nat} (inj : LiveInjective s f) :
    (image s f).distinctVars.length = f.distinctVars.length := by
  have names : (image s f).distinctVars.toFinset = f.distinctVars.toFinset.image (fun x => (s x).1) := by
    ext v
    simp only [Finset.mem_image,List.mem_toFinset,CNF.mem_distinctVars,mapped_vars]
  have counts := congrArg Finset.card names
  have injects : Set.InjOn (fun n => (s n).1) ↑f.distinctVars.toFinset := fun _ hx _ hy =>
    inj (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hx)) (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hy))
  rwa [Finset.card_image_of_injOn injects,List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at counts

private theorem signed_twice (b flip : Bool) : signedValue (signedValue b flip) flip = b := by
  cases b <;> cases flip <;> rfl

theorem image_both {s : Substitution Nat} {f : CNF Nat} (both : PureSweep.BothSigns f) : PureSweep.BothSigns (image s f) := by
  intro v live b
  obtain ⟨x,hx,rfl⟩ := mapped_vars.mp live
  obtain ⟨r,hr,used⟩ := both x hx (signedValue b (s x).2)
  refine ⟨mappedRow s r,image_mem.mpr ⟨r,hr,rfl⟩,mem_mappedRow.mpr ⟨_,used,?_⟩⟩
  exact Prod.ext rfl (signed_twice b (s x).2)

private theorem signed_combine (b c d : Bool) : signedValue (signedValue b c) d = signedValue b (c != d) := by
  cases b <;> cases c <;> cases d <;> rfl

private theorem positives_count (r : Clause Nat) : (r.filter Prod.snd).length = r.countP Prod.snd := by
  induction r with
  | nil => rfl
  | cons l tail ih => cases h : l.2 <;> simp [h,ih]

theorem image_horn_reflects {s : Substitution Nat} {f : CNF Nat} (h : Orientation.Renamable (image s f)) :
    Orientation.Renamable f := by
  obtain ⟨m,oriented⟩ := h
  let orig (v : Nat) := (s v).2 != m (s v).1
  refine ⟨orig,?_⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have horn : (PolarityChange.row m (mappedRow s q)).IsHorn := oriented _
    (List.mem_map_of_mem (image_mem.mpr ⟨q,hq,rfl⟩))
  change ((PolarityChange.row orig q).filter Prod.snd).length ≤ 1
  change ((PolarityChange.row m (mappedRow s q)).filter Prod.snd).length ≤ 1 at horn
  simpa only [positives_count,List.countP_map,List.countP_reverse,Function.comp_def,PolarityChange.row,
    PolarityChange.lit,mappedRow,SignedPropagationSubstitution.rename,signed_combine,orig] using horn

end CanonicalResidual.CoveredPivot.Linear
