import ResidualPairCoveredErasePhases
import ResidualCoveredPivotLinearImage

namespace CanonicalResidual.PairCoveredErase

open Cslib.Logic.PL
open PairProjection (phase outsideRows localRows)
open SilentPivot (mappedRow mem_mappedRow)
open CoveredPivot.Linear (image image_mem LiveInjective)
open SignedPropagationSubstitution (Substitution signedValue rename)
open CoveredPivot (coveredPair pair_exact)

set_option maxHeartbeats 920000

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem signed_twice (b flip : Bool) : signedValue (signedValue b flip) flip = b := by
  cases b <;> cases flip <;> rfl

private theorem negate_image (s : Substitution Nat) (l : Literal Nat) :
    SignedPropagationSubstitution.rename s l.negate = (SignedPropagationSubstitution.rename s l).negate := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : (s v).2 <;> simp [SignedPropagationSubstitution.rename,signedValue,Std.Sat.Literal.negate,h]

private theorem strip_image {s : Substitution Nat} {f : CNF Nat} (injective : LiveInjective s f) {u v : Nat}
    (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) {r : Clause Nat} (hr : r ∈ f) :
    strip ((s u).1,(s v).1) (mappedRow s r) = mappedRow s (strip (u,v) r) := by
  simp only [strip,SilentPivot.eraseName,mappedRow,List.filter_filter,List.filter_map,← List.filter_reverse]
  apply congrArg (List.map (SignedPropagationSubstitution.rename s))
  apply List.filter_congr
  intro l used
  have live := literal_live hr (List.mem_reverse.mp used)
  have left : (s l.1).1 = (s u).1 ↔ l.1 = u := ⟨injective live uLive,fun eq => eq ▸ rfl⟩
  have right : (s l.1).1 = (s v).1 ↔ l.1 = v := ⟨injective live vLive,fun eq => eq ▸ rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,SignedPropagationSubstitution.rename,Bool.and_eq_true,bne_iff_ne,ne_eq,left,right]

theorem phase_image_source {s : Substitution Nat} {f : CNF Nat} {u v : Nat} (injective : LiveInjective s f)
    (apart : u ≠ v) (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) {x y : Bool} {r : Clause Nat}
    (used : r ∈ phase (image s f,((s u).1,(s v).1)) x y) :
    ∃ old ∈ phase (f,(u,v)) (signedValue x (s u).2) (signedValue y (s v).2),mappedRow s old = r := by
  have distinct : (s u).1 ≠ (s v).1 := fun same => apart (injective uLive vLive same)
  obtain ⟨mapped,hm,noX,noY,trim⟩ := (phase_mem_distinct distinct).mp used
  obtain ⟨present,l,hl,atEnd⟩ := PairUniversalErase.local_mem.mp hm
  obtain ⟨old,hOld,rfl⟩ := image_mem.mp present
  obtain ⟨literal,original,rfl⟩ := mem_mappedRow.mp hl
  have live := literal_live hOld original
  have atSource : old ∈ localRows (f,(u,v)) := PairUniversalErase.local_mem.mpr
    ⟨hOld,literal,original,atEnd.imp (injective live uLive) (injective live vLive)⟩
  have absent {w : Nat} {b : Bool} (no : ((s w).1,b) ∉ mappedRow s old) : (w,signedValue b (s w).2) ∉ old := by
    intro hit
    apply no
    exact mem_mappedRow.mpr ⟨(w,signedValue b (s w).2),hit,Prod.ext rfl (signed_twice b (s w).2)⟩
  refine ⟨strip (u,v) old,(phase_mem_distinct apart).mpr ⟨old,atSource,absent noX,absent noY,rfl⟩,?_⟩
  exact (strip_image injective uLive vLive hOld).symm.trans trim

private theorem outside_image {s : Substitution Nat} {f : CNF Nat} {u v : Nat} (injective : LiveInjective s f)
    (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) {r : Clause Nat} (hr : r ∈ outsideRows (f,(u,v))) :
    mappedRow s r ∈ outsideRows (image s f,((s u).1,(s v).1)) := by
  rw [PairUniversalErase.outside_eq_erase] at hr ⊢
  obtain ⟨seen,no⟩ := UniformAutarky.mem_erase.mp hr
  refine UniformAutarky.mem_erase.mpr ⟨image_mem.mpr ⟨r,seen,rfl⟩,?_⟩
  intro l hl hName
  obtain ⟨original,used,rfl⟩ := mem_mappedRow.mp hl
  have live := literal_live seen used
  have who : (s original.1).1 = (s u).1 ∨ (s original.1).1 = (s v).1 := by simpa [SignedPropagationSubstitution.rename] using hName
  exact no original used (by simpa using who.imp (injective live uLive) (injective live vLive))

private theorem covered_image {s : Substitution Nat} {f : CNF Nat} {u v : Nat} (injective : LiveInjective s f)
    (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) {r t : Clause Nat}
    (mapped : ∀ l ∈ r,SignedPropagationSubstitution.rename s l ∈ t) (ready : coveredPair (outsideRows (f,(u,v))) r = true) :
    coveredPair (outsideRows (image s f,((s u).1,(s v).1))) t = true := by
  apply pair_exact.mpr
  rcases pair_exact.mp ready with ⟨l,hl,op⟩ | ⟨old,hOld,sub⟩
  · apply Or.inl
    refine ⟨SignedPropagationSubstitution.rename s l,List.mem_toFinset.mpr (mapped l (List.mem_toFinset.mp hl)),?_⟩
    have flipped := List.mem_toFinset.mpr (mapped l.negate (List.mem_toFinset.mp op))
    rw [negate_image] at flipped
    exact flipped
  · refine .inr ⟨mappedRow s old,outside_image injective uLive vLive hOld,?_⟩
    intro l hl
    obtain ⟨t,used,rfl⟩ := mem_mappedRow.mp hl
    exact mapped t (sub used)

theorem safe_image {s : Substitution Nat} {f : CNF Nat} {u v : Nat} (injective : LiveInjective s f)
    (apart : u ≠ v) (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (ready : safe (f,(u,v)) = true) :
    safe (image s f,((s u).1,(s v).1)) = true := by
  apply (safe_iff_four _).mpr
  intro a ha b hb c hc d hd
  obtain ⟨r,hr,rfl⟩ := phase_image_source injective apart uLive vLive ha
  obtain ⟨q,hq,rfl⟩ := phase_image_source injective apart uLive vLive hb
  obtain ⟨p,hp,rfl⟩ := phase_image_source injective apart uLive vLive hc
  obtain ⟨t,ht,rfl⟩ := phase_image_source injective apart uLive vLive hd
  have certify := (safe_iff_four _).mp ready
  have complete : coveredPair (outsideRows (f,(u,v))) (r ++ q ++ p ++ t) = true := by
    cases hU : (s u).2 <;> cases hV : (s v).2 <;> simp [signedValue,hU,hV] at hr hq hp ht
    · exact certify r hr q hq p hp t ht
    · exact cover_mono (by intro l hl; simpa only [List.mem_append,or_assoc,or_left_comm,or_comm] using hl)
        (certify q hq r hr t ht p hp)
    · exact cover_mono (by intro l hl; simpa only [List.mem_append,or_assoc,or_left_comm,or_comm] using hl)
        (certify p hp t ht r hr q hq)
    · exact cover_mono (by intro l hl; simpa only [List.mem_append,or_assoc,or_left_comm,or_comm] using hl)
        (certify t ht p hp q hq r hr)
  refine covered_image injective uLive vLive ?_ complete
  intro l used
  rcases List.mem_append.mp used with first | fourth
  · rcases List.mem_append.mp first with before | third
    · rcases List.mem_append.mp before with one | two
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (mem_mappedRow.mpr ⟨l,one,rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_mappedRow.mpr ⟨l,two,rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_mappedRow.mpr ⟨l,third,rfl⟩))
  · exact List.mem_append_right _ (mem_mappedRow.mpr ⟨l,fourth,rfl⟩)

end CanonicalResidual.PairCoveredErase
