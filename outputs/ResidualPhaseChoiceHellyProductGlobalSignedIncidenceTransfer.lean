import ResidualPhaseChoiceHellyProductGlobalSignedRoundtripScope
import AutarkyWidth

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Barrier.DistinctEntry (reduceDistinct)
open Barrier.Entry (key key_injective)
open IncidenceAutarky (erase kept selected touch zone_covers)

set_option maxHeartbeats 650000
set_option maxRecDepth 10000

attribute [local irreducible] signed input decode restore residual

theorem raw_literal_class {f : CNF Nat} {r : Clause Nat} {l : Lit}
    (hr : r ∈ signed (reduceDistinct f)) (hl : l ∈ r) :
    ∃ k ∈ classes f, key k = l.1 := by
  rw [signed] at hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,eq,_⟩ := mem_clause.mp hl
  exact ⟨k,hk,eq⟩

theorem decode_name_congr {f : CNF Nat} {r t : Clause Nat} {l m : Lit}
    (hr : r ∈ signed (reduceDistinct f)) (ht : t ∈ signed (reduceDistinct f))
    (hl : l ∈ r) (hm : m ∈ t) :
    (decode f l).1 = (decode f m).1 ↔ l.1 = m.1 := by
  obtain ⟨k,hk,kl⟩ := raw_literal_class hr hl
  obtain ⟨j,hj,jm⟩ := raw_literal_class ht hm
  have lk : (key k,l.2) = l := Prod.ext kl rfl
  have mj : (key j,m.2) = m := Prod.ext jm rfl
  rw [← lk,← mj,decode_key hk,decode_key hj]
  change (origin f k l.2).2.1 = (origin f j m.2).2.1 ↔ key k = key j
  exact (origin_name_iff hk hj l.2 m.2).trans key_injective.eq_iff.symm

theorem decode_name_at {f : CNF Nat} {r : Clause Nat} {l : Lit}
    (hr : r ∈ signed (reduceDistinct f)) (hl : l ∈ r) :
    (decode f (l.1,false)).1 = (decode f l).1 := by
  obtain ⟨k,hk,eq⟩ := raw_literal_class hr hl
  have lk : (key k,l.2) = l := Prod.ext eq rfl
  rw [← lk,decode_key hk,decode_key hk]
  exact (origin_name_iff hk hk false l.2).mpr rfl

theorem decode_hit {f : CNF Nat} {r : Clause Nat}
    (hr : r ∈ signed (reduceDistinct f)) (u : Nat → Bool) {l : Lit}
    (hl : l ∈ r) (hit : u l.1 = l.2) :
    restore f u (decode f l).1 = (decode f l).2 := by
  obtain ⟨k,hk,eq⟩ := raw_literal_class hr hl
  have lk : (key k,l.2) = l := Prod.ext eq rfl
  rw [← lk,decode_key hk,restore_key hk,eq,hit]

private theorem selected_covers {f : CNF Nat} {ns : List Nat} (used : ns ∈ selected f) :
    IncidenceAutarky.Covers f ns := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp used).1)
  exact zone_covers f v

theorem row_name {r : Clause Nat} {v : Nat} (seen : IncidenceAutarky.hasName r v = true) :
    ∃ l ∈ r, l.1 = v := by
  obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp seen
  exact ⟨l,hl,beq_iff_eq.mp eq⟩

def shift (l : Lit) : Lit := (l.1+4,l.2)

private theorem repr_for_old {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    {r : Clause Nat} (hr : r ∈ f) :
    ∃ q ∈ signed (reduceDistinct f), (q.map (decode f)).toFinset = (r.map shift).toFinset := by
  exact (exact_three_roundtrip wf _).mpr
    ⟨r.map shift,List.mem_append_right _ (List.mem_map_of_mem (f := Clause.relabel (·+4)) hr),rfl⟩

private theorem shift_corresponds {f : CNF Nat} {q r : Clause Nat}
    (repr : (q.map (decode f)).toFinset = (r.map shift).toFinset) (l : Lit) :
    (∃ m ∈ q, decode f m = shift l) ↔ l ∈ r := by
  constructor
  · rintro ⟨m,hm,eq⟩
    have used : shift l ∈ (q.map (decode f)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,eq⟩)
    rw [repr] at used
    obtain ⟨a,ha,agree⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
    have names : a.1+4 = l.1+4 := congrArg Prod.fst agree
    change (a.1+4,a.2) = (l.1+4,l.2) at agree
    have signs := congrArg (fun p : Lit => p.2) agree
    change a.2 = l.2 at signs
    exact (Prod.ext (Nat.add_right_cancel names) signs) ▸ ha
  · intro hl
    have used : shift l ∈ (r.map shift).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    rw [← repr] at used
    exact List.mem_map.mp (List.mem_toFinset.mp used)

private theorem original_of_lit {f : CNF Nat} {q r : Clause Nat}
    (repr : (q.map (decode f)).toFinset = (r.map shift).toFinset) {m : Lit} (hm : m ∈ q) :
    ∃ l ∈ r, decode f m = shift l := by
  have used : decode f m ∈ (q.map (decode f)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hm)
  rw [repr] at used
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
  exact ⟨l,hl,eq.symm⟩

/-- If an incidence group would erase an encoded source row, it pulls back
to an autarky supported by the names in that one original row. -/
theorem selected_pulls_autarky {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    {r q : Clause Nat} (hr : r ∈ f) (hq : q ∈ signed (reduceDistinct f))
    (repr : (q.map (decode f)).toFinset = (r.map shift).toFinset)
    {ns : List Nat} (used : ns ∈ selected (signed (reduceDistinct f))) (touched : touch ns q = true) :
    ∃ s : Finset Nat, s.Nonempty ∧ s ⊆ (r.map Prod.fst).toFinset ∧
      s.card ≤ 3 ∧ ∃ a, AutarkyWidth.Autarky f s a := by
  let s := ns.toFinset.image (oldName f)
  obtain ⟨u,safe⟩ := IncidenceAutarky.selected_witness used
  have atQ {n : Nat} (hn : n ∈ ns) : ∃ m ∈ q, m.1 = n :=
    row_name (selected_covers used q hq touched n hn)
  have named {n : Nat} (hn : n ∈ ns) : ∃ l ∈ r, (decode f (n,false)).1 = l.1+4 := by
    obtain ⟨m,hm,rfl⟩ := atQ hn
    obtain ⟨l,hl,eq⟩ := original_of_lit repr hm
    exact ⟨l,hl,(decode_name_at hq hm).trans (congrArg Prod.fst eq)⟩
  have rebase {n : Nat} (hn : n ∈ ns) : (decode f (n,false)).1 = oldName f n + 4 := by
    obtain ⟨l,_,eq⟩ := named hn
    unfold oldName
    rw [show (origin f (keyClass f n) false).2.1 = (decode f (n,false)).1 from by rw [decode]]
    rw [eq,Nat.add_sub_cancel]
  have included : s ⊆ (r.map Prod.fst).toFinset := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨l,hl,eq⟩ := named (List.mem_toFinset.mp hn)
    have same : oldName f n = l.1 :=
      Nat.add_right_cancel ((rebase (List.mem_toFinset.mp hn)).symm.trans eq)
    rw [same]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hl)
  have nonempty : s.Nonempty := by
    obtain ⟨m,_,hm⟩ := List.any_eq_true.mp touched
    exact ⟨oldName f m.1,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.contains_iff_mem.mp hm))⟩
  have size : s.card ≤ 3 := by
    have b := (Finset.card_le_card included).trans (List.toFinset_card_le (r.map Prod.fst))
    rwa [List.length_map,(wf r hr).1] at b
  refine ⟨s,nonempty,included,size,fun v => restore f u (v+4),?_⟩
  intro t ht reaches
  obtain ⟨l,hl,ls⟩ := reaches
  obtain ⟨n,hn,oldEq⟩ := Finset.mem_image.mp ls
  have nsLive := List.mem_toFinset.mp hn
  obtain ⟨w,hw,wName⟩ := atQ nsLive
  obtain ⟨z,hz,zOld⟩ := repr_for_old wf ht
  obtain ⟨x,hx,xOld⟩ := (shift_corresponds zOld l).mpr hl
  have names : (decode f w).1 = (decode f x).1 := by
    rw [← decode_name_at hq hw,wName,rebase nsLive,oldEq,xOld]
    rfl
  have xName := (decode_name_congr hq hz hw hx).mp names
  have zHit : touch ns z = true := List.any_eq_true.mpr
    ⟨x,hx,List.contains_iff_mem.mpr (xName ▸ (wName.symm ▸ nsLive))⟩
  obtain ⟨m,hm,on⟩ := (Clause.eval_eq_true_iff ..).mp (safe z hz zHit)
  have mf : m ∈ z ∧ ns.contains m.1 = true := List.mem_filter.mp hm
  have mn := List.contains_iff_mem.mp mf.2
  obtain ⟨a,ha,aOld⟩ := original_of_lit zOld mf.1
  have aName : oldName f m.1 = a.1 := Nat.add_right_cancel
    ((rebase mn).symm.trans ((decode_name_at hz mf.1).trans (congrArg Prod.fst aOld)))
  have aUsed := Finset.mem_image_of_mem (oldName f) (List.mem_toFinset.mpr mn)
  have good := decode_hit hz u mf.1 on
  rw [aOld] at good
  exact ⟨a,ha,aName ▸ aUsed,good⟩

theorem original_row_survives {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) {r q : Clause Nat} (hr : r ∈ f)
    (hq : q ∈ signed (reduceDistinct f))
    (repr : (q.map (decode f)).toFinset = (r.map shift).toFinset) :
    q ∈ residual f := by
  rw [residual,erase]
  refine List.mem_filter.mpr ⟨hq,?_⟩
  cases yes : (selected (signed (reduceDistinct f))).any (fun ns => touch ns q)
  · simp [kept,yes]
  · obtain ⟨ns,used,touched⟩ := List.any_eq_true.mp yes
    obtain ⟨s,nonempty,included,small,a,safe⟩ := selected_pulls_autarky wf hr hq repr used touched
    have inside : s ⊆ f.vars.toFinset := by
      intro v hv
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (included hv))
      have lEq : l = (v,l.2) := Prod.ext eq rfl
      exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,lEq ▸ hl⟩)
    exact (Nat.not_lt_of_ge small (large s a inside nonempty safe)).elim

theorem incidence_keeps_source {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) {r : Clause Nat} (hr : r ∈ f) :
    ∃ q ∈ residual f, (q.map (decode f)).toFinset = (r.map shift).toFinset := by
  obtain ⟨q,hq,eq⟩ := repr_for_old wf hr
  exact ⟨q,original_row_survives wf large hr hq eq,eq⟩

private theorem both_signs_of_no_small {f : CNF Nat} (large : AutarkyWidth.NoSmallAutarky f 3)
    (v : Nat) (live : v ∈ f.vars) (b : Bool) : ∃ r ∈ f, (v,b) ∈ r := by
  by_contra none
  have supported : ({v} : Finset Nat) ⊆ f.vars.toFinset := by
    intro n hn
    rw [Finset.mem_singleton.mp hn]
    exact List.mem_toFinset.mpr live
  have safe : AutarkyWidth.Autarky f {v} (fun _ => !b) := by
    intro r hr seen
    obtain ⟨⟨w,c⟩,hl,marked⟩ := seen
    have eq : w = v := Finset.mem_singleton.mp marked
    subst w
    refine ⟨(v,c),hl,by simp,?_⟩
    have diff : c ≠ b := by
      intro eq
      exact none ⟨r,hr,eq ▸ hl⟩
    change (!b) = c
    cases b <;> cases c <;> simp_all
  simpa using large {v} (fun _ => !b) supported (Finset.singleton_nonempty v) safe

private theorem source_not_taut {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) {r q : Clause Nat} (hr : r ∈ f)
    (hq : q ∈ signed (reduceDistinct f))
    (repr : (q.map (decode f)).toFinset = (r.map shift).toFinset) :
    SignedPropagationSubstitution.tautology q = false := by
  apply Bool.eq_false_iff.mpr
  intro taut
  obtain ⟨⟨n,b⟩,hl,other⟩ := List.any_eq_true.mp taut
  have hm : (n,!b) ∈ q := List.contains_iff_mem.mp other
  obtain ⟨l,lr,left⟩ := original_of_lit repr hl
  obtain ⟨m,mr,right⟩ := original_of_lit repr hm
  have both : (decode f (n,b)).1 = (decode f (n,!b)).1 :=
    (decode_name_congr hq hq hl hm).mpr rfl
  rw [left,right] at both
  have same : l.1 = m.1 := Nat.add_right_cancel (show l.1+4 = m.1+4 from both)
  have noDup := (wf r hr).2
  have sameLit := (List.nodup_map_iff_inj_on (noDup.of_map Prod.fst)).mp noDup l lr m mr same
  rw [← sameLit] at right
  have const : ∀ c : Bool, decode f (n,c) = shift l := by
    intro c
    cases b <;> cases c <;> first | exact left | exact right
  have live : l.1 ∈ f.vars := by
    rcases l with ⟨v,c⟩
    exact CNF.mem_vars.mpr ⟨r,hr,c,lr⟩
  obtain ⟨s,hs,opp⟩ := both_signs_of_no_small large l.1 live (!l.2)
  obtain ⟨p,hp,pDec⟩ := repr_for_old wf hs
  obtain ⟨x,hx,xDec⟩ := (shift_corresponds pDec (l.1,!l.2)).mpr opp
  have sameName : (decode f x).1 = (decode f (n,b)).1 := by
    rw [xDec,left]
    rfl
  have xn : x.1 = n := (decode_name_congr hp hq hx hl).mp sameName
  have sameVar : x = (n,x.2) := Prod.ext xn rfl
  have xExact : decode f (n,x.2) = shift (l.1,!l.2) := sameVar ▸ xDec
  have wrong := congrArg Prod.snd (xExact.symm.trans (const x.2))
  change (!l.2) = l.2 at wrong
  cases eq : l.2 <;> simp [eq] at wrong

private theorem decoded_dedup {f : CNF Nat} (q : Clause Nat) :
    (q.dedup.map (decode f)).toFinset = (q.map (decode f)).toFinset := by
  ext l
  simp only [List.mem_toFinset,List.mem_map,List.mem_dedup]

theorem normalized_keeps_source {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) {r : Clause Nat} (hr : r ∈ f) :
    ∃ q ∈ normalized f, (q.map (decode f)).toFinset = (r.map shift).toFinset := by
  obtain ⟨q,hq,repr⟩ := repr_for_old wf hr
  have survives := original_row_survives wf large hr hq repr
  have plain := source_not_taut wf large hr hq repr
  refine ⟨q.dedup,?_,(decoded_dedup q).trans repr⟩
  rw [normalized,clean]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨survives,by rw [plain]; rfl⟩)

private theorem padding_contains_low {r : Clause Nat} (hr : r ∈ Barrier.padding) :
    ∃ l ∈ r, l.1 < 4 := by
  simp only [Barrier.padding,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_,List.mem_cons_self,by decide⟩

theorem normalized_only_source {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    {q : Clause Nat} (hq : q ∈ normalized f) :
    ∃ r ∈ f, (q.map (decode f)).toFinset = (r.map shift).toFinset := by
  have fromClean := hq
  rw [normalized,clean] at fromClean
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp fromClean
  have retained : t ∈ residual f := (List.mem_filter.mp ht).1
  rw [residual] at retained
  have raw : t ∈ signed (reduceDistinct f) := (IncidenceAutarky.erase_sublist _).subset retained
  obtain ⟨r,hr,roundtrip⟩ := (exact_three_roundtrip wf _).mp ⟨t,raw,rfl⟩
  rcases List.mem_append.mp hr with pad | original
  · obtain ⟨l,hl,small⟩ := padding_contains_low pad
    have listed : l ∈ (t.map (decode f)).toFinset := by
      rw [← roundtrip]
      exact List.mem_toFinset.mpr hl
    obtain ⟨m,hm,decoded⟩ := List.mem_map.mp (List.mem_toFinset.mp listed)
    have live : m.1 ∈ (normalized f).vars := by
      rcases m with ⟨v,b⟩
      exact CNF.mem_vars.mpr ⟨t.dedup,hq,b,List.mem_dedup.mpr hm⟩
    obtain ⟨k,hk,kn⟩ := raw_literal_class raw hm
    have lower := surviving_not_padding hk (kn.symm ▸ live)
    have lEq : (key k,m.2) = m := Prod.ext kn rfl
    rw [← lEq,decode_key hk] at decoded
    have same := ((origin_name_iff hk hk false m.2).mpr rfl).trans (congrArg Prod.fst decoded)
    omega
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp original
    exact ⟨s,hs,(decoded_dedup t).trans roundtrip.symm⟩

/-- Exact clause sets, up to decoding, row order, and duplicates. -/
theorem normalized_clause_sets {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) (c : Finset Lit) :
    (∃ q ∈ normalized f, (q.map (decode f)).toFinset = c) ↔
      ∃ r ∈ f, (r.map shift).toFinset = c := by
  constructor
  · rintro ⟨q,hq,eq⟩
    obtain ⟨r,hr,repr⟩ := normalized_only_source wf hq
    exact ⟨r,hr,repr.symm.trans eq⟩
  · rintro ⟨r,hr,eq⟩
    obtain ⟨q,hq,repr⟩ := normalized_keeps_source wf large hr
    exact ⟨q,hq,repr.trans eq⟩

theorem normalized_reaches_every_source_name {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) {v : Nat} (used : v ∈ f.vars) :
    ∃ n ∈ (normalized f).vars, oldName f n = v := by
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp used
  obtain ⟨q,hq,repr⟩ := normalized_keeps_source wf large hr
  obtain ⟨m,hm,decoded⟩ := (shift_corresponds repr (v,b)).mpr literal
  have live : m.1 ∈ (normalized f).vars := by
    rcases m with ⟨n,c⟩
    exact CNF.mem_vars.mpr ⟨q,hq,c,hm⟩
  obtain ⟨k,hk,nameEq,_⟩ := surviving_key live
  have mEq : (key k,m.2) = m := Prod.ext nameEq rfl
  rw [← mEq,decode_key hk] at decoded
  have shifted : (origin f k false).2.1 = v+4 :=
    ((origin_name_iff hk hk false m.2).mpr rfl).trans (congrArg Prod.fst decoded)
  refine ⟨m.1,live,?_⟩
  rw [← nameEq,oldName,key_class_exact hk,shifted,Nat.add_sub_cancel]

theorem normalized_variable_count_eq {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    (large : AutarkyWidth.NoSmallAutarky f 3) :
    (normalized f).distinctVars.length = f.distinctVars.length := by
  have included : f.distinctVars ⊆ (normalized f).distinctVars.map (oldName f) := by
    intro v hv
    obtain ⟨n,hn,eq⟩ := normalized_reaches_every_source_name wf large (CNF.mem_distinctVars.mp hv)
    exact List.mem_map.mpr ⟨n,CNF.mem_distinctVars.mpr hn,eq⟩
  have lower := (CNF.nodup_distinctVars f).length_le_of_subset included
  rw [List.length_map] at lower
  exact Nat.le_antisymm (normalized_variable_bound wf) lower

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
