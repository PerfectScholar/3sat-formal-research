import ResidualChainResourceTicketParityGuards

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 730000

private def imageName (cap : Nat) (f : CNF Nat) (v : Nat) : Nat :=
  (sourceMap (Barrier.pad cap f) (v+(cap+3))).1

private def imageLit (cap : Nat) (f : CNF Nat) (l : Literal Nat) : Literal Nat :=
  SignedPropagationSubstitution.rename (sourceMap (Barrier.pad cap f)) (l.1+(cap+3),l.2)

private def imageRow (cap : Nat) (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  r.reverse.map (imageLit cap f)

attribute [local irreducible] sourceMap prepare

private theorem image_row_exact (cap : Nat) (f : CNF Nat) (r : Clause Nat) :
    residualRow (Barrier.pad cap f) (r.relabel (fun v => v+(cap+3))) = imageRow cap f r := by
  simp only [residualRow,Clause.relabel,← List.map_reverse,List.map_map,Function.comp_def,imageRow]
  rfl

private theorem payload_row_iff {cap : Nat} {f : CNF Nat} {r : Clause Nat} :
    r ∈ AutarkyRecovery.payload cap f ↔ ∃ orig ∈ f, imageRow cap f orig = r := by
  rw [AutarkyRecovery.payload,List.mem_dedup]
  change r ∈ ((f.relabel (fun v => v+(cap+3))).map (residualRow (Barrier.pad cap f))) ↔ _
  simp only [CNF.relabel,List.map_map,Function.comp_def,image_row_exact,List.mem_map]

private theorem image_lit_iff {cap : Nat} {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ imageRow cap f r ↔ ∃ orig ∈ r,imageLit cap f orig = l := by
  simp only [imageRow,List.mem_map,List.mem_reverse]

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem shift_live {cap : Nat} {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) :
    v+(cap+3) ∈ (Barrier.pad cap f).vars := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  refine CNF.mem_vars.mpr ⟨r.relabel (fun n => n+(cap+3)),List.mem_append_right _ (List.mem_map_of_mem hr),b,?_⟩
  exact List.mem_map.mpr ⟨(v,b),hb,rfl⟩

private theorem name_injective {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {x y : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) (same : imageName cap f x = imageName cap f y) : x = y := by
  have shifted := source_rep_injective (Barrier.pad_width cap shape) (shift_live hx) (shift_live hy) same
  omega

private theorem lit_injective {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {l q : Literal Nat} (hl : l.1 ∈ f.vars) (hq : q.1 ∈ f.vars) (eq : imageLit cap f l = imageLit cap f q) : l = q := by
  have mappedNames := congrArg Prod.fst eq
  have same : l.1 = q.1 := name_injective (cap := cap) shape hl hq mappedNames
  obtain ⟨x,a⟩ := l
  obtain ⟨y,b⟩ := q
  change x = y at same
  subst y
  apply Prod.ext
  · rfl
  have sign := congrArg Prod.snd eq
  change signedValue a (sourceMap (Barrier.pad cap f) (x+(cap+3))).2 =
    signedValue b (sourceMap (Barrier.pad cap f) (x+(cap+3))).2 at sign
  generalize (sourceMap (Barrier.pad cap f) (x+(cap+3))).2 = flip at sign
  change a = b
  cases flip <;> simpa [signedValue] using sign

private theorem image_negate (cap : Nat) (f : CNF Nat) (l : Literal Nat) :
    imageLit cap f l.negate = (imageLit cap f l).negate := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases flip : (sourceMap (Barrier.pad cap f) (v+(cap+3))).2 <;>
    simp [imageLit,SignedPropagationSubstitution.rename,signedValue,Std.Sat.Literal.negate,flip]

private theorem payload_adverse {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (p : Literal Nat) (live : p.1 ∈ (AutarkyRecovery.payload cap (guarded cap f)).vars) :
    ∃ r ∈ ReciprocalAutarky.bad (AutarkyRecovery.payload cap (guarded cap f)) p,
      ∃ s ∈ ReciprocalAutarky.bad (AutarkyRecovery.payload cap (guarded cap f)) p,
      ∀ q ∈ r,q ∈ s → q.1 = p.1 := by
  let g := guarded cap f
  have gshape : g.IsExactThreeDistinct := guarded_exact shape
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
  obtain ⟨orig,ho,rfl⟩ := payload_row_iff.mp hr
  obtain ⟨t,ht,mappedT⟩ := image_lit_iff.mp hb
  have source : ∃ l : Literal Nat, l.1 ∈ g.vars ∧ imageLit cap g l = p := by
    rcases p with ⟨v,c⟩
    have oldLive := literal_live ho ht
    by_cases eq : b = c
    · subst b
      exact ⟨t,oldLive,mappedT⟩
    · refine ⟨t.negate,oldLive,?_⟩
      rw [image_negate,mappedT]
      cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]
  obtain ⟨l,oldLive,mapped⟩ := source
  obtain ⟨first,hFirst,second,hSecond,negFirst,negSecond,noFirst,noSecond,common⟩ := guarded_opposite_rows l oldLive
  have adverse {r : Clause Nat} (used : r ∈ g) (denied : l.negate ∈ r) (none : l ∉ r) :
      imageRow cap g r ∈ ReciprocalAutarky.bad (AutarkyRecovery.payload cap g) p := by
    apply ReciprocalAutarky.bad_mem.mpr
    refine ⟨payload_row_iff.mpr ⟨r,used,rfl⟩,image_lit_iff.mpr ⟨l.negate,denied,?_⟩,?_⟩
    · rw [image_negate,mapped]
    · intro seen
      obtain ⟨q,hq,same⟩ := image_lit_iff.mp seen
      have eql := lit_injective gshape (literal_live used hq) oldLive (same.trans mapped.symm)
      exact none (eql ▸ hq)
  refine ⟨imageRow cap g first,adverse hFirst negFirst noFirst,imageRow cap g second,
    adverse hSecond negSecond noSecond,?_⟩
  intro q hq hp
  obtain ⟨u,hu,eqU⟩ := image_lit_iff.mp hq
  obtain ⟨v,hv,eqV⟩ := image_lit_iff.mp hp
  have same := lit_injective gshape (literal_live hFirst hu) (literal_live hSecond hv) (eqU.trans eqV.symm)
  subst v
  calc
    q.1 = imageName cap g u.1 := (congrArg Prod.fst eqU).symm
    _ = imageName cap g l.1 := congrArg (imageName cap g) (common u hu hv)
    _ = p.1 := by have names := congrArg Prod.fst mapped; exact names

theorem payload_domain_empty {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ReciprocalAutarky.domain (AutarkyRecovery.payload cap (guarded cap f)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨p,_,marked⟩ := ReciprocalAutarky.mem_domain.mp hv
  obtain ⟨live,choice⟩ := (ReciprocalAutarky.marked_exact _ p).mp marked
  obtain ⟨r,hr,s,hs,shared⟩ := payload_adverse shape p live
  rcases choice with single | ⟨q,_,distinct,needed,_⟩
  · exact List.not_mem_nil (single ▸ hr)
  · exact distinct (shared q (needed r hr) (needed s hs))

theorem payload_fixed {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ReciprocalAutarky.closure (AutarkyRecovery.payload cap (guarded cap f)) = AutarkyRecovery.payload cap (guarded cap f) := by
  have stable := (ReciprocalAutarky.step_eq_iff _).mpr (payload_domain_empty (cap := cap) shape)
  exact Function.iterate_fixed stable _

theorem payload_over_cap {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    cap < (AutarkyRecovery.payload cap (guarded cap f)).distinctVars.length := by
  let g := guarded cap f
  let picked := (List.range (cap+1)).map (fun v => imageName cap g (base v))
  have live {v : Nat} (hv : v ∈ List.range (cap+1)) : base v ∈ g.vars := root_live (by have := List.mem_range.mp hv; omega)
  have count : picked.Nodup := by
    apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro x hx y hy same
    have eq := name_injective (guarded_exact shape) (live hx) (live hy) same
    unfold base at eq
    omega
  have names : picked.toFinset ⊆ (AutarkyRecovery.payload cap g).distinctVars.toFinset := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (live hv)
    apply List.mem_toFinset.mpr
    apply CNF.mem_distinctVars.mpr
    have mapped : imageLit cap g (base v,b) ∈ imageRow cap g r := image_lit_iff.mpr ⟨(base v,b),hl,rfl⟩
    exact literal_live (l := imageLit cap g (base v,b)) (payload_row_iff.mpr ⟨r,hr,rfl⟩) mapped
  have bound := Finset.card_le_card names
  rw [List.toFinset_card_of_nodup count,List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at bound
  have size : picked.length = cap+1 := by simp [picked]
  change cap < (AutarkyRecovery.payload cap g).distinctVars.length
  omega

private theorem orient_flip (a b : Bool) : signedValue (signedValue true a) b = !(signedValue (signedValue false a) b) := by
  cases a <;> cases b <;> rfl

theorem payload_not_horn (cap : Nat) (f : CNF Nat) :
    ¬ Orientation.Renamable (AutarkyRecovery.payload cap (guarded cap f)) := by
  rintro ⟨mask,oriented⟩
  let g := guarded cap f
  let x := base 0
  let y := base 0+1
  let z := base 0+2
  have used : (0 : Nat) ∈ f.distinctVars ++ List.range (cap+1) :=
    List.mem_append_right _ (List.mem_range.mpr (Nat.zero_lt_succ _))
  have horn (a b c : Bool) (member : row x y z a b c ∈ block x y z) :
      (PolarityChange.row mask (imageRow cap g (row x y z a b c))).IsHorn :=
    oriented _ (List.mem_map_of_mem (payload_row_iff.mpr ⟨_,guard_subset used member,rfl⟩))
  have h0 := horn false false false (by simp [block])
  have h1 := horn false true true (by simp [block])
  have h2 := horn true false true (by simp [block])
  have h3 := horn true true false (by simp [block])
  simp only [imageRow,row,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_append,List.map_cons,List.map_nil,
    PolarityChange.row,PolarityChange.lit,imageLit,SignedPropagationSubstitution.rename,orient_flip] at h0 h1 h2 h3
  generalize signedValue (signedValue false (sourceMap (Barrier.pad cap g) (x+(cap+3))).2)
    (mask (sourceMap (Barrier.pad cap g) (x+(cap+3))).1) = bx at h0 h1 h2 h3
  generalize signedValue (signedValue false (sourceMap (Barrier.pad cap g) (y+(cap+3))).2)
    (mask (sourceMap (Barrier.pad cap g) (y+(cap+3))).1) = by' at h0 h1 h2 h3
  generalize signedValue (signedValue false (sourceMap (Barrier.pad cap g) (z+(cap+3))).2)
    (mask (sourceMap (Barrier.pad cap g) (z+(cap+3))).1) = bz at h0 h1 h2 h3
  cases bx <;> cases by' <;> cases bz <;> simp_all [Clause.IsHorn]

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards
