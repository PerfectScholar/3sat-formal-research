import ResidualColourPaletteBoundaryGateWitnessExchange

/-! Collect each option's demand incidence and binary conflict profile once.
Equal profiles admit one representative shared by all the demand rows. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Quotient

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Census := Oracle × CNF Nat × Clause Nat
abbrev Signature := List Bool × List Bool
abbrev Entry := Lit × Signature

def census (p : Oracle × CNF Nat) : Census := (p.1,p.2,p.2.flatten.dedup)

def signature (q : Census × Lit) : Signature :=
  (q.1.2.1.map (fun r => r.contains q.2),q.1.2.2.map (fun t => conflict (q.1.1,q.2,t)))

def entries (q : Census) : List Entry := q.2.2.map (fun l => (l,signature (q,l)))

def reduceBank (xs : List Entry) : List Entry := xs.eraseDupsBy (fun x y => x.2 == y.2)

def representatives (q : Census) : Clause Nat := (reduceBank (entries q)).map Prod.fst

def projectRow (p : Clause Nat × Clause Nat) : Clause Nat :=
  p.1.filter p.2.contains

def project (p : Oracle × CNF Nat) : CNF Nat :=
  let kept := representatives (census p)
  p.2.map (fun r => projectRow (kept,r))

theorem signature_exact {q : Census} {l m : Lit} :
    signature (q,l) = signature (q,m) ↔
      (∀ r ∈ q.2.1,r.contains l = r.contains m) ∧
      (∀ t ∈ q.2.2,conflict (q.1,l,t) = conflict (q.1,m,t)) := by
  simp only [signature,Prod.mk.injEq,List.map_inj_left]

private theorem keep_profile (xs : List Entry) {x : Entry} (used : x ∈ xs) :
    ∃ y ∈ reduceBank xs,x.2 = y.2 := by
  obtain ⟨y,hy,either⟩ := List.exists_mem_eraseDupsBy (r := fun x y : Entry => x.2 == y.2) used
  exact ⟨y,hy,either.elim (congrArg Prod.snd) LawfulBEq.eq_of_beq⟩

theorem representatives_subset (q : Census) : representatives q ⊆ q.2.2 := by
  intro x present
  obtain ⟨entry,retained,rfl⟩ := List.mem_map.mp present
  have before : entry ∈ entries q := (List.eraseDupsBy_sublist _).subset retained
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp before
  exact hl

theorem representative_exists {q : Census} {l : Lit} (used : l ∈ q.2.2) :
    ∃ x ∈ representatives q,signature (q,l) = signature (q,x) := by
  have inBank : (l,signature (q,l)) ∈ entries q := List.mem_map_of_mem used
  obtain ⟨entry,keep,same⟩ := keep_profile (entries q) inBank
  have before : entry ∈ entries q := (List.eraseDupsBy_sublist _).subset keep
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp before
  exact ⟨x,List.mem_map_of_mem keep,same⟩

theorem representatives_profiles_nodup (q : Census) :
    ((representatives q).map (fun l => signature (q,l))).Nodup := by
  have same : (reduceBank (entries q)).map (fun entry => signature (q,entry.1)) =
      (reduceBank (entries q)).map Prod.snd := by
    apply List.map_inj_left.mpr
    intro entry used
    have original : entry ∈ entries q := (List.eraseDupsBy_sublist _).subset used
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp original
    rfl
  have distinct := List.pairwise_eraseDupsBy (r := fun x y : Entry => x.2 == y.2) (entries q)
  have keys : ((reduceBank (entries q)).map Prod.snd).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp
    intro x y edge sameKey
    exact Bool.false_ne_true (edge.symm.trans (beq_iff_eq.mpr sameKey.symm))
  unfold representatives
  rw [List.map_map]
  change ((reduceBank (entries q)).map (fun entry => signature (q,entry.1))).Nodup
  rw [same]
  exact keys

theorem projectRow_exact {p : Clause Nat × Clause Nat} {l : Lit} :
    l ∈ projectRow p ↔ l ∈ p.2 ∧ l ∈ p.1 := by
  simp [projectRow,and_comm]

theorem projectRow_sublist (p : Clause Nat × Clause Nat) : (projectRow p).Sublist p.1 :=
  List.filter_sublist

theorem project_width {p : Oracle × CNF Nat} {k : Nat} (width : ∀ r ∈ p.2,r.length ≤ k) :
    ∀ r ∈ project p,r.length ≤ k := by
  intro r hr
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  have nodup := (representatives_profiles_nodup (census p)).of_map _
  have localNodup := nodup.sublist (projectRow_sublist (representatives (census p),old))
  exact (localNodup.length_le_of_subset (fun _ h => (projectRow_exact.mp h).1)).trans (width old used)

theorem project_binary_of_profiles {p : Oracle × CNF Nat}
    (two : ∀ r ∈ p.2, ∃ a b : Signature, ∀ l ∈ r,signature (census p,l) ∈ [a,b]) :
    ∀ r ∈ project p,r.length ≤ 2 := by
  intro r hr
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,b,profile⟩ := two old used
  let short := projectRow (representatives (census p),old)
  let label := fun l => signature (census p,l)
  have nodup : (short.map label).Nodup := (representatives_profiles_nodup (census p)).sublist
    ((projectRow_sublist _).map label)
  have onlyTwo : short.map label ⊆ [a,b] := by
    intro x hx
    obtain ⟨l,has,rfl⟩ := List.mem_map.mp hx
    exact profile l (projectRow_exact.mp has).1
  have size := nodup.length_le_of_subset onlyTwo
  rw [List.length_map] at size
  exact size

private theorem conflict_symm {b : CNF Nat} (thin : Binary b) (l m : Lit) :
    conflict (build b,l,m) = conflict (build b,m,l) := by
  have swap (x y : Lit) (p : BinaryClauseMinimum.Model b [x,y]) : BinaryClauseMinimum.Model b [y,x] := by
    obtain ⟨a,base,fits⟩ := p
    exact ⟨a,base,fun z hz => fits z (by simpa [List.mem_cons,or_comm] using hz)⟩
  have same := (pair_compatible thin l m).trans
    ((Iff.intro (swap l m) (swap m l)).trans (pair_compatible thin m l).symm)
  cases first : conflict (build b,l,m) <;> cases next : conflict (build b,m,l) <;>
    simp [first,next] at same ⊢

theorem project_exact {b rows : CNF Nat} (thin : Binary b) :
    (b ++ project (build b,rows)).Satisfiable ↔ (b ++ rows).Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨base,projected⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans ok)
    have truth : rows.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have short := (CNF.eval_eq_true_iff ..).mp projected _ (List.mem_map_of_mem hr)
      obtain ⟨l,kept,value⟩ := (Clause.eval_eq_true_iff ..).mp short
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(projectRow_exact.mp kept).1,value⟩
    exact ⟨a,by simp [CNF.eval_append,base,truth]⟩
  · rintro ⟨a,ok⟩
    obtain ⟨base,original⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans ok)
    let q := census (build b,rows)
    let marked (y : Lit) : Prop :=
      ∃ x ∈ q.2.2, a x.1 = x.2 ∧ signature (q,x) = signature (q,y)
    classical
    let pins := (representatives q).filter (fun l => Decidable.decide (marked l))
    have hitRows : covers (project (build b,rows),pins) = true := by
      apply covers_exact.mpr
      intro r hr
      obtain ⟨old,found,rfl⟩ := List.mem_map.mp hr
      obtain ⟨l,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp original _ found)
      have inAlphabet : l ∈ q.2.2 := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨old,found,here⟩)
      obtain ⟨y,retained,profile⟩ := representative_exists (q := q) inAlphabet
      have litThere : y ∈ old := List.contains_iff_mem.mp
        (((signature_exact.mp profile).1 old found).symm.trans (List.contains_iff_mem.mpr here))
      exact ⟨y,projectRow_exact.mpr ⟨litThere,retained⟩,
        List.mem_filter.mpr ⟨retained,decide_eq_true ⟨l,inAlphabet,on,profile⟩⟩⟩
    have compatible : clashes (build b,pins) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨l,hl,m,hm,bad⟩ := clashes_exact.mp hit
      obtain ⟨lRet,inL⟩ := List.mem_filter.mp hl
      obtain ⟨mRet,inM⟩ := List.mem_filter.mp hm
      obtain ⟨x,hx,onX,px⟩ : marked l := of_decide_eq_true inL
      obtain ⟨y,hy,onY,py⟩ : marked m := of_decide_eq_true inM
      have fitsOriginal : BinaryClauseMinimum.Model b [y,x] := ⟨a,base,by
        intro z membership
        rcases List.mem_cons.mp membership with rfl | right
        · exact onY
        · obtain rfl := List.mem_singleton.mp right
          exact onX⟩
      have eq : conflict (build b,l,m) = false := calc
        _ = conflict (build b,x,m) :=
          ((signature_exact.mp px).2 m (representatives_subset q mRet)).symm
        _ = conflict (build b,m,x) := conflict_symm thin _ _
        _ = conflict (build b,y,x) := ((signature_exact.mp py).2 x hx).symm
        _ = false := (pair_compatible thin y x).mpr fitsOriginal
      exact Bool.false_ne_true (eq.symm.trans bad)
    exact cover_extends thin ⟨a,base⟩ hitRows compatible

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Quotient