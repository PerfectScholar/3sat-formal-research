import ResidualColourPaletteBoundaryGateWitnessPureWidePadding

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPureWide

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Scope)
open WitnessSplit (Covered)
open WitnessDefault (ChoiceRow thin)
open WitnessPath (Edges)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

def neg (p : Literal Nat) : Literal Nat := (p.1,!p.2)
def signedScope (f : CNF Nat) : Scope :=
  let ls := WitnessBinary.alphabet f
  (GuardImplicationTable.recordRows ls fun p => ls.filter fun q => p != neg q,f)

private theorem neg_neg (p : Literal Nat) : neg (neg p) = p := by
  obtain ⟨v,b⟩ := p
  cases b <;> rfl

private theorem neg_ne (p : Literal Nat) : neg p ≠ p := by
  obtain ⟨v,b⟩ := p
  cases b <;> simp [neg]

private theorem symmetric {p q : Literal Nat} (h : p ≠ neg q) : q ≠ neg p := by
  intro eq
  exact h ((congrArg neg eq).trans (neg_neg p)).symm

theorem signed_pair {f : CNF Nat} {p q : Literal Nat} :
    Support.allowedPair (signedScope f).1 p q = true ↔
      p ∈ f.flatten ∧ q ∈ f.flatten ∧ p ≠ neg q := by
  change (GuardImplicationTable.read (GuardImplicationTable.recordRows (WitnessBinary.alphabet f)
    fun p => (WitnessBinary.alphabet f).filter fun q => p != neg q) p).contains q = true ↔ _
  rw [GuardImplicationTable.read_records]
  by_cases hp : p ∈ WitnessBinary.alphabet f
  · simp [WitnessBinary.alphabet_mem.mp hp,WitnessBinary.alphabet_mem]
  · have absent : p ∉ f.flatten := fun x => hp (WitnessBinary.alphabet_mem.mpr x)
    simp [hp,absent]

theorem cover_iff_sat (f : CNF Nat) : Covered (signedScope f).1 f ↔ f.Satisfiable := by
  constructor
  · rintro ⟨ps,_,pairs,covers⟩
    let a (v : Nat) := ps.contains (v,true)
    have truth (p : Literal Nat) (hp : p ∈ ps) : a p.1 = p.2 := by
      obtain ⟨v,b⟩ := p
      cases b
      · apply Bool.eq_false_iff.mpr
        intro yes
        have on : (v,true) ∈ ps := List.contains_iff_mem.mp yes
        have bad := (signed_pair.mp ((Witness.clique_exact _).mp pairs (v,false) hp (v,true) on)).2.2
        exact bad rfl
      · exact List.contains_iff_mem.mpr hp
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => by
      obtain ⟨p,hp,used⟩ := covers r hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨p,hp,truth p used⟩⟩
  · rintro ⟨a,model⟩
    let ps := (WitnessBinary.alphabet f).filter fun p => a p.1 == p.2
    have use {p : Literal Nat} : p ∈ ps ↔ p ∈ f.flatten ∧ a p.1 = p.2 := by
      simp only [ps,List.mem_filter,WitnessBinary.alphabet_mem,beq_iff_eq]
    refine ⟨ps,fun _ hp => (use.mp hp).1,(Witness.clique_exact _).mpr ?_,?_⟩
    · intro p hp q hq
      have facts := use.mp hp
      have more := use.mp hq
      refine signed_pair.mpr ⟨facts.1,more.1,?_⟩
      intro same
      subst p
      have both : q.2 = !q.2 := more.2.symm.trans facts.2
      cases q.2 <;> simp at both
    · intro r hr
      obtain ⟨p,hp,valid⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
      exact ⟨p,hp,use.mpr ⟨List.mem_flatten.mpr ⟨r,hr,hp⟩,valid⟩⟩

private theorem row_shape {r : ChoiceRow} (h : r.IsExactThreeDistinct) :
    ∃ a b c : Literal Nat,r = [a,b,c] ∧ a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  obtain ⟨len,names⟩ := h
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · omega
  · omega
  · omega
  · have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst rest
    exact ⟨a,b,c,rfl,by simpa [and_assoc] using names⟩

private theorem row_nodup {r : ChoiceRow} (h : r.IsExactThreeDistinct) : r.Nodup := by
  obtain ⟨a,b,c,rfl,ab,ac,bc⟩ := row_shape h
  have different {p q : Literal Nat} (h : p.1 ≠ q.1) : p ≠ q := fun eq => h (congrArg Prod.fst eq)
  simp [different ab,different ac,different bc]

private theorem separate_names {p q : Literal Nat} (h : p.1 ≠ q.1) : p ≠ neg q := by
  intro eq
  have same : p.1 = (neg q).1 := congrArg (fun r : Literal Nat => r.1) eq
  exact h same

theorem initial_pair {f : CNF Nat} {p q : Literal Nat} :
    (p,q) ∈ WitnessPath.initial (signedScope f) ↔
      p ∈ f.flatten ∧ q ∈ f.flatten ∧ p ≠ neg q := by
  rw [WitnessPath.initial,WitnessPairLearning.edges_exact]
  rw [WitnessBinary.alphabet_mem,WitnessBinary.alphabet_mem]
  constructor
  · rintro ⟨_,_,_,_,yes,_⟩
    exact signed_pair.mp yes
  · rintro ⟨hp,hq,safe⟩
    exact ⟨hp,hq,signed_pair.mpr ⟨hp,hp,(neg_ne p).symm⟩,signed_pair.mpr ⟨hq,hq,(neg_ne q).symm⟩,
      signed_pair.mpr ⟨hp,hq,safe⟩,signed_pair.mpr ⟨hq,hp,symmetric safe⟩⟩

private theorem spare_name {r : ChoiceRow} (h : r.IsExactThreeDistinct) (p q : Literal Nat) :
    ∃ l ∈ r,l.1 ≠ p.1 ∧ l.1 ≠ q.1 := by
  obtain ⟨a,b,c,rfl,ab,ac,bc⟩ := row_shape h
  by_contra no
  have hit (l : Literal Nat) (hl : l ∈ [a,b,c]) : l.1 = p.1 ∨ l.1 = q.1 := by
    by_contra both
    push Not at both
    exact no ⟨l,hl,both⟩
  rcases hit a (by simp) with hA | hA <;> rcases hit b (by simp) with hB | hB <;>
    rcases hit c (by simp) with hC | hC <;> omega

theorem pair_support_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    WitnessPath.step f (WitnessPath.initial (signedScope f)) = WitnessPath.initial (signedScope f) := by
  apply (WitnessPath.step_fixed_iff ..).mpr
  rintro ⟨p,q⟩ he r hr
  obtain ⟨hp,hq,_⟩ := initial_pair.mp he
  obtain ⟨l,hl,pl,ql⟩ := spare_name (shape r hr) p q
  have inFlat := List.mem_flatten.mpr ⟨r,hr,hl⟩
  exact ⟨l,hl,initial_pair.mpr ⟨hp,inFlat,separate_names pl.symm⟩,
    initial_pair.mpr ⟨hq,inFlat,separate_names ql.symm⟩⟩

theorem cascade_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    WitnessCascade.tick (some (signedScope f)) = some (signedScope f) := by
  apply (WitnessCascade.fixed_scope_iff _).mpr
  constructor
  · have same (r : ChoiceRow) (hr : r ∈ f) :
        WitnessCascade.compactRow ((signedScope f).1,r) = r := by
      have all : (r.filter fun p => Support.allowedPair (signedScope f).1 p p) = r := by
        apply List.filter_eq_self.mpr
        intro p hp
        have inFlat := List.mem_flatten.mpr ⟨r,hr,hp⟩
        exact signed_pair.mpr ⟨inFlat,inFlat,(neg_ne p).symm⟩
      unfold WitnessCascade.compactRow
      rw [all,List.dedup_eq_self.mpr (row_nodup (shape r hr))]
    change ((signedScope f).1,f.map (fun r => WitnessCascade.compactRow ((signedScope f).1,r))) =
      ((signedScope f).1,f)
    rw [List.map_congr_left (g := id) (fun r hr => same r hr),List.map_id]
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have fit := WitnessDefault.thin_mem.mp hr
    have len := (shape _ fit.1).1
    omega

private theorem three_avoid {f : CNF Nat} {p : Literal Nat} (h : ThreeHosts f p) (r s : ChoiceRow) :
    ∃ u ∈ f,p ∈ u ∧ u ≠ r ∧ u ≠ s := by
  obtain ⟨a,ha,b,hb,c,hc,pa,pb,pc,ab,ac,bc⟩ := h
  by_contra fail
  have hit (u : ChoiceRow) (hu : u ∈ f) (hp : p ∈ u) : u = r ∨ u = s := by
    by_contra none
    push Not at none
    exact fail ⟨u,hu,hp,none⟩
  rcases hit a ha pa with hA | hA <;> rcases hit b hb pb with hB | hB <;>
    rcases hit c hc pc with hC | hC <;> grind

private theorem live_rows {f : CNF Nat} {r : ChoiceRow} :
    r ∈ (WitnessSparse.graph (signedScope f,WitnessPath.initial (signedScope f))).1 ↔ r ∈ f := by
  have same {u : ChoiceRow} (hu : u ∈ f) : WitnessSparse.liveRow (WitnessPath.initial (signedScope f),u) = u := by
    apply List.filter_eq_self.mpr
    intro p hp
    have inFlat := List.mem_flatten.mpr ⟨u,hu,hp⟩
    exact List.contains_iff_mem.mpr (initial_pair.mpr ⟨inFlat,inFlat,(neg_ne p).symm⟩)
  simp only [WitnessSparse.graph,WitnessSparse.liveRows,List.mem_dedup,List.mem_map]
  exact ⟨fun ⟨u,hu,eq⟩ => ((same hu).symm.trans eq) ▸ hu,fun hr => ⟨r,hr,same hr⟩⟩

private theorem opposite_neighbor {f : CNF Nat} {r u : ChoiceRow} {p : Literal Nat}
    (shape : f.IsExactThreeDistinct) (hr : r ∈ f) (hu : u ∈ f) (pR : p ∈ r) (offU : neg p ∈ u) :
    u ∈ WitnessSparse.neighbors (WitnessSparse.graph (signedScope f,WitnessPath.initial (signedScope f)),r) := by
  have apart : u ≠ r := by
    intro same
    subst u
    obtain ⟨a,b,c,rfl,ab,ac,bc⟩ := row_shape (shape r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pR offU
    have self := neg_ne p
    rcases pR with rfl | rfl | rfl <;> rcases offU with h | h | h <;>
      have eq := congrArg (fun l : Literal Nat => l.1) h <;> grind [neg]
  have bad : Support.allowedPair (signedScope f).1 p (neg p) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (signed_pair.mp yes).2.2 (neg_neg p).symm
  have clash : WitnessSparse.conflict ((signedScope f).1,(r,u)) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro good
    have all : (r.all fun l => u.all fun o => WitnessSeparator.compatibleWith (((signedScope f).1,l),o)) = true := by
      simpa only [WitnessSparse.conflict,Bool.not_eq_false'] using good
    have allowed := List.all_eq_true.mp (List.all_eq_true.mp all p pR) (neg p) offU
    exact Bool.noConfusion (bad.symm.trans (Bool.and_eq_true_iff.mp allowed).1)
  apply List.mem_filter.mpr
  refine ⟨live_rows.mpr hu,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr apart,?_⟩⟩
  exact WitnessSparse.adjacent_exact.mpr (Or.inl (List.mem_filter.mpr
    ⟨WitnessSparse.links_exact.mpr ⟨live_rows.mpr hr,live_rows.mpr hu,apart⟩,clash⟩))

private theorem enough_neighbors {ns : CNF Nat} {a b c : ChoiceRow}
    (ha : a ∈ ns) (hb : b ∈ ns) (hc : c ∈ ns) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬ ns.length ≤ 2 := by
  let rs : CNF Nat := [a,b,c]
  have nodup : rs.Nodup := by simp [rs,ab,ac,bc]
  have sub : rs.toFinset ⊆ ns.toFinset := by
    intro r hr
    exact List.mem_toFinset.mpr (by simpa [rs] using
      (show ∀ t ∈ [a,b,c],t ∈ ns from by simp [ha,hb,hc]) r (List.mem_toFinset.mp hr))
  have count := (Finset.card_le_card sub).trans (List.toFinset_card_le ns)
  rw [List.toFinset_card_of_nodup nodup] at count
  change 3 ≤ ns.length at count
  omega

theorem no_triangle_pivot {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (hosts : ∀ p ∈ f.flatten,ThreeHosts f (neg p)) :
    WitnessTriple.pick (WitnessPath.initial (signedScope f),
      WitnessSparse.graph (signedScope f,WitnessPath.initial (signedScope f))) = none := by
  let es := WitnessPath.initial (signedScope f)
  let graph := WitnessSparse.graph (signedScope f,es)
  apply List.find?_eq_none.mpr
  intro r listed
  have hr := live_rows.mp listed
  have shapeR := shape r hr
  obtain ⟨a,b,c,rfl,ab,ac,bc⟩ := row_shape shapeR
  have flat (p : Literal Nat) (hp : p ∈ [a,b,c]) : p ∈ f.flatten :=
    List.mem_flatten.mpr ⟨_,hr,hp⟩
  obtain ⟨u,hu,au,_,_⟩ := three_avoid (hosts a (flat a (by simp))) [] []
  obtain ⟨v,hv,bv,vu,_⟩ := three_avoid (hosts b (flat b (by simp))) u []
  obtain ⟨w,hw,cw,wu,wv⟩ := three_avoid (hosts c (flat c (by simp))) u v
  let ns := WitnessSparse.neighbors (graph,[a,b,c])
  have nu : u ∈ ns := opposite_neighbor shape hr hu (by simp) au
  have nv : v ∈ ns := opposite_neighbor shape hr hv (by simp) bv
  have nw : w ∈ ns := opposite_neighbor shape hr hw (by simp) cw
  have pA : neg a ∈ f.flatten := List.mem_flatten.mpr ⟨u,hu,au⟩
  have pB : neg b ∈ f.flatten := List.mem_flatten.mpr ⟨v,hv,bv⟩
  have pC : neg c ∈ f.flatten := List.mem_flatten.mpr ⟨w,hw,cw⟩
  have edge {p q : Literal Nat} (hp : p ∈ f.flatten) (hq : q ∈ f.flatten) (d : p.1 ≠ q.1) :
      es.contains (p,q) = true := List.contains_iff_mem.mpr (initial_pair.mpr ⟨hp,hq,separate_names d⟩)
  have off (p : Literal Nat) : es.contains (neg p,p) = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact (initial_pair.mp (List.contains_iff_mem.mp on)).2.2 rfl
  have tagA : WitnessTriple.mask (es,WitnessTriple.slots [a,b,c]) (neg a) = WitnessTriple.missingA :=
    Prod.ext (off a) (Prod.ext (edge pA (flat b (by simp)) ab) (edge pA (flat c (by simp)) ac))
  have tagB : WitnessTriple.mask (es,WitnessTriple.slots [a,b,c]) (neg b) = WitnessTriple.missingB :=
    Prod.ext (edge pB (flat a (by simp)) ab.symm) (Prod.ext (off b) (edge pB (flat c (by simp)) bc))
  have tagC : WitnessTriple.mask (es,WitnessTriple.slots [a,b,c]) (neg c) = WitnessTriple.missingC :=
    Prod.ext (edge pC (flat a (by simp)) ac.symm) (Prod.ext (edge pC (flat b (by simp)) bc.symm) (off c))
  have found : WitnessTriple.Triangle (es,WitnessTriple.slots [a,b,c],ns) :=
    ⟨u,nu,v,nv,w,nw,vu.symm,wu.symm,wv.symm,neg a,au,neg b,bv,neg c,cw,tagA,tagB,tagC,
      List.contains_iff_mem.mp (edge pA pB ab),List.contains_iff_mem.mp (edge pA pC ac),
      List.contains_iff_mem.mp (edge pB pC bc)⟩
  have hit := (WitnessTriple.obstruction_exact _).mpr found
  have high := enough_neighbors nu nv nw vu.symm wu.symm wv.symm
  apply Bool.eq_false_iff.mp
  change (if ns.length ≤ 2 then true else if ([a,b,c] : ChoiceRow).length ≤ 3 then
    !WitnessTriple.obstruction (es,WitnessTriple.slots [a,b,c],ns) else false) = false
  rw [ite_eq_right high,ite_eq_left (show ([a,b,c] : ChoiceRow).length ≤ 3 from le_rfl),hit]
  rfl

theorem triple_entry_open {f : CNF Nat} (shape : f.IsExactThreeDistinct) (filled : f ≠ [])
    (hosts : ∀ p ∈ f.flatten,ThreeHosts f (neg p)) : WitnessTriple.solve (signedScope f) = none := by
  let es := WitnessPath.initial (signedScope f)
  let graph := WitnessSparse.graph (signedScope f,es)
  have stable : WitnessPath.close (f,es) = es := Function.iterate_fixed (pair_support_fixed shape) _
  have survives : WitnessPath.killed (f,es) = false := by
    apply Bool.eq_false_iff.mpr
    intro dead
    obtain ⟨r,hr,notFound⟩ := List.any_eq_true.mp dead
    obtain ⟨a,b,c,rfl,_⟩ := row_shape (shape r hr)
    have inFlat : a ∈ f.flatten := List.mem_flatten.mpr ⟨_,hr,List.mem_cons_self⟩
    have found : ([a,b,c] : ChoiceRow).any (fun p => es.contains (p,p)) = true :=
      List.any_eq_true.mpr ⟨a,List.mem_cons_self,List.contains_iff_mem.mpr
      (initial_pair.mpr ⟨inFlat,inFlat,(neg_ne a).symm⟩)⟩
    rw [found] at notFound
    cases notFound
  have noStep : WitnessTriple.advance ((es,WitnessSparse.links graph.1),graph) = graph := by
    simp only [WitnessTriple.advance,no_triangle_pivot shape hosts,Option.elim_none,graph,es]
  have noSweep : WitnessTriple.sweep (es,graph) = graph := Function.iterate_fixed noStep _
  have nonempty : ¬ graph.1.isEmpty = true := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f filled
    exact fun zero => List.not_mem_nil ((List.isEmpty_iff.mp zero) ▸ live_rows.mpr hr)
  change WitnessTriple.finish (signedScope f,WitnessPath.close (f,es)) = none
  rw [stable]
  change (if WitnessPath.killed (f,es) then some false
    else if (WitnessTriple.sweep (es,graph)).1.isEmpty then some true else none) = none
  rw [ite_eq_right (Bool.eq_false_iff.mp survives),noSweep,ite_eq_right nonempty]

theorem padded_stalls {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    WitnessCascade.tick (some (signedScope (padded f))) = some (signedScope (padded f)) ∧
    WitnessPath.step (padded f) (WitnessPath.initial (signedScope (padded f))) =
      WitnessPath.initial (signedScope (padded f)) ∧
    WitnessTriple.solve (signedScope (padded f)) = none := by
  have widened := padded_shape shape
  exact ⟨cascade_fixed widened,pair_support_fixed widened,
    triple_entry_open widened (padded_nonempty f) (fun _ used => hosts_of_padded used)⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPureWide
