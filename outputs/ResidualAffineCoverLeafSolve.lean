import ResidualAffineCoverLeaf

namespace CanonicalResidual.PhaseJoin.AffineCoverLeaf

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered worlds extend mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage (mass mass_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (covered_append read_world)

set_option maxRecDepth 14000
set_option maxHeartbeats 7200000

def budget (q : Query) : Nat := 2 * q.2.flatten.length + 2

def delta (k : Nat) (f : Equations) (t : Transfer) : Nat :=
  mass k (f,t.1) - mass k (f,t.1 ++ t.2)

def total (k : Nat) (f : Equations) (trail : Trace) : Nat := (trail.map (delta k f)).sum

def SAT (q : Query) : Prop :=
  ∃ a : Assignment,q.1.Holds a ∧ ∀ d ∈ q.2,¬ d.Holds a

noncomputable def blocked (s : Finset Nat) (f : Equations) (ds : Denials) : Finset (Bits s) := by
  classical
  exact (worlds s f).filter fun a => ∃ d ∈ ds,d.Holds (extend s a)

noncomputable def portion (s : Finset Nat) (f : Equations) (t : Transfer) : Finset (Bits s) := by
  classical
  exact worlds s (t.1 ++ f) \ worlds s ((t.1 ++ t.2) ++ f)

theorem mem_blocked {s : Finset Nat} {f : Equations} {ds : Denials} {a : Bits s} :
    a ∈ blocked s f ds ↔ f.Holds (extend s a) ∧ ∃ d ∈ ds,d.Holds (extend s a) := by
  classical
  simp [blocked,mem_worlds]

private theorem mem_portion {s : Finset Nat} {f : Equations} {t : Transfer} {a : Bits s} :
    a ∈ portion s f t ↔ (f.Holds (extend s a) ∧ t.1.Holds (extend s a)) ∧ ¬ t.2.Holds (extend s a) := by
  classical
  simp only [portion,Finset.mem_sdiff,mem_worlds,holds_append]
  tauto

private theorem bottom_impossible (a : Assignment) : ¬ bottom.Holds a := by
  simp [bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

private theorem among_strip {ds : Denials} {e : Equations} (used : e ∈ ds) (a : Assignment) :
    (∃ d ∈ ds,d.Holds a) ↔ e.Holds a ∨ ∃ d ∈ strip ds e,d.Holds a := by
  constructor
  · rintro ⟨d,hd,model⟩
    by_cases h : d = e
    · exact Or.inl (h ▸ model)
    · exact Or.inr ⟨d,List.mem_filter.mpr ⟨hd,by simp [h]⟩,model⟩
  · rintro (model | ⟨d,hd,model⟩)
    · exact ⟨e,used,model⟩
    · exact ⟨d,(List.mem_filter.mp hd).1,model⟩

theorem remove_exact (s : Finset Nat) {q : Query} {t : Transfer} (hit : leaf q = some t) :
    (blocked s q.1 q.2 = portion s q.1 t ∪ blocked s q.1 (strip q.2 t.1)) ∧
      Disjoint (portion s q.1 t) (blocked s q.1 (strip q.2 t.1)) := by
  classical
  obtain ⟨used,parent,cover⟩ := leaf_spec hit
  refine ⟨?_,Finset.disjoint_left.mpr ?_⟩
  · ext a
    simp only [Finset.mem_union,mem_blocked,mem_portion,among_strip used]
    constructor
    · rintro ⟨base,child | rest⟩
      · by_cases kept : t.2.Holds (extend s a)
        · rcases parent with none | later
          · exact (bottom_impossible _ (none ▸ kept)).elim
          · exact Or.inr ⟨base,t.2,later,kept⟩
        · exact Or.inl ⟨⟨base,child⟩,kept⟩
      · exact Or.inr ⟨base,rest⟩
    · rintro (⟨⟨base,child⟩,_⟩ | ⟨base,rest⟩)
      · exact ⟨base,Or.inl child⟩
      · exact ⟨base,Or.inr rest⟩
  · intro a first rest
    obtain ⟨⟨base,child⟩,outside⟩ := mem_portion.mp first
    obtain ⟨_,d,used,also⟩ := mem_blocked.mp rest
    exact outside (cover d used (extend s a) base child also)

private theorem delta_exact {s : Finset Nat} {f : Equations} {k : Nat}
    {t : Transfer} (base : Covered s f) (child : Covered s t.1) (p : Covered s t.2)
    (fits : (t.1 ++ t.2).length ≤ k) :
    delta k f t * (worlds s f).card = 2^k * (portion s f t).card := by
  classical
  have first : t.1.length ≤ k := by simp only [List.length_append] at fits; omega
  have m₁ := mass_exact base child first
  have m₂ := mass_exact base (covered_append child p) fits
  have sub : worlds s ((t.1 ++ t.2) ++ f) ⊆ worlds s (t.1 ++ f) := by
    intro a h
    simp only [mem_worlds,holds_append] at h ⊢
    exact ⟨h.1.1,h.2⟩
  rw [delta,Nat.sub_mul,m₁,m₂,portion,Finset.card_sdiff_of_subset sub,Nat.mul_sub]

private theorem scopeCovers {q : Query} (s : Finset Nat)
    (all : Covered s q.1 ∧ ∀ d ∈ q.2,Covered s d) {t : Transfer}
    (ht : Supported q.2 t) : Covered s t.1 ∧ Covered s t.2 := by
  refine ⟨all.2 t.1 ht.1,?_⟩
  rcases ht.2 with h | inList
  · simp [h,bottom,Covered]
  · exact all.2 _ inList

private theorem length_le_flatten {ds : Denials} {d : Equations} (h : d ∈ ds) :
    d.length ≤ ds.flatten.length := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem h
  simp only [List.flatten_append,List.flatten_cons,List.length_append]
  omega

private theorem fits_budget {q : Query} {t : Transfer} (ht : Supported q.2 t) :
    (t.1 ++ t.2).length ≤ budget q := by
  have child := length_le_flatten ht.1
  have parent : t.2.length ≤ q.2.flatten.length + 1 := by
    rcases ht.2 with h | inList
    · simp [h,bottom]
    · exact (length_le_flatten inList).trans (Nat.le_succ _)
  simp only [budget,List.length_append]
  omega

theorem rounds_mass {q : Query} {s : Finset Nat}
    (scope : Covered s q.1 ∧ ∀ d ∈ q.2,Covered s d) (n : Nat) :
    let st := (advance^[n]) (initial q)
    total (budget q) q.1 st.2 * (worlds s q.1).card +
        2^(budget q) * (blocked s q.1 st.1.2).card =
      2^(budget q) * (blocked s q.1 q.2).card := by
  classical
  induction n with
  | zero => simp [total,initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let st := (advance^[n]) (initial q)
    have before := rounds_invariants q n
    have oldBase : st.1.1 = q.1 := before.1
    have inside : st.1.2 ⊆ q.2 := before.2.1.subset
    cases hit : leaf st.1 with
    | none =>
      have unchanged : advance st = st := by simp [advance,hit]
      change total (budget q) q.1 (advance st).2 * _ + _ * (blocked s q.1 (advance st).1.2).card = _
      rwa [unchanged]
    | some t =>
      have h := leaf_spec hit
      have legal : Supported q.2 t :=
        ⟨inside h.1,h.2.1.imp id (fun hp => inside ((strip_sublist _ _).subset hp))⟩
      have all := scopeCovers s scope legal
      have contrib := delta_exact scope.1 all.1 all.2 (fits_budget legal)
      have parts := remove_exact s hit
      have cards : (blocked s q.1 st.1.2).card =
          (portion s q.1 t).card + (blocked s q.1 (strip st.1.2 t.1)).card := by
        rw [oldBase] at parts
        rw [parts.1,Finset.card_union_of_disjoint parts.2]
      have reduced : advance st = ((st.1.1,strip st.1.2 t.1),t::st.2) := by simp [advance,hit]
      change total (budget q) q.1 (advance st).2 * _ + _ * (blocked s q.1 (advance st).1.2).card = _
      change total (budget q) q.1 st.2 * _ + _ * (blocked s q.1 st.1.2).card = _ at ih
      rw [reduced]
      simp only [total,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      rw [cards,Nat.mul_add] at ih
      rw [contrib]
      omega

def support (q : Query) : Finset Nat := (XORSAT.labels (q.2.flatten ++ q.1)).toFinset

private theorem supported_scope (q : Query) :
    Covered (support q) q.1 ∧ ∀ d ∈ q.2,Covered (support q) d := by
  constructor
  · intro e he v hv
    simpa [support] using (XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ he,hv⟩ :
      v ∈ XORSAT.labels (q.2.flatten ++ q.1))
  · intro d hd e he v hv
    have joint := List.mem_append_left q.1 (List.mem_flatten.mpr ⟨d,hd,he⟩)
    simpa [support] using (XORSAT.mem_labels.mpr ⟨e,joint,hv⟩ :
      v ∈ XORSAT.labels (q.2.flatten ++ q.1))

theorem strict_partial_cover (q : Query) :
    (blocked (support q) q.1 q.2).card < (worlds (support q) q.1).card ↔ SAT q := by
  classical
  let s := support q
  have scope := supported_scope q
  have part : blocked s q.1 q.2 ⊆ worlds s q.1 := fun _ h => mem_worlds.mpr (mem_blocked.mp h).1
  change (blocked s q.1 q.2).card < (worlds s q.1).card ↔ SAT q
  constructor
  · intro h
    obtain ⟨a,model,missing⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨part,fun eq => (Nat.ne_of_lt h) (congrArg Finset.card eq)⟩)
    exact ⟨_,mem_worlds.mp model,fun d hd covers => missing (mem_blocked.mpr ⟨mem_worlds.mp model,d,hd,covers⟩)⟩
  · rintro ⟨a,base,avoid⟩
    have seen : (fun v : ↥s => a v) ∈ worlds s q.1 := (read_world scope.1 a).mpr base
    have outside : (fun v : ↥s => a v) ∉ blocked s q.1 q.2 := by
      intro h
      obtain ⟨_,d,hd,bad⟩ := mem_blocked.mp h
      exact avoid d hd ((read_world (scope.2 d hd) a).mp (mem_worlds.mpr bad))
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨part,fun eq => outside (eq.symm ▸ seen)⟩)

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    let st := sweep q
    if st.1.2.isEmpty then some (decide (total (budget q) q.1 st.2 < 2^(budget q))) else none
  else some false

theorem run_exact {q : Query} {out : Bool} (hit : run q = some out) :
    out = true ↔ SAT q := by
  by_cases live : XORSAT.solve q.1 = true
  · have nonempty := (nonempty_worlds (supported_scope q).1).mpr ((XORSAT.solve_eq_true_iff _).mp live)
    have zero : 0 < (worlds (support q) q.1).card := Finset.card_pos.mpr nonempty
    unfold run at hit
    simp only [live,ite_true] at hit
    split at hit
    · rename_i done
      have empty : (sweep q).1.2 = [] := List.isEmpty_iff.mp done
      have measured := rounds_mass (supported_scope q) q.2.length
      change total (budget q) q.1 (sweep q).2 * _ + _ *
          (blocked (support q) q.1 (sweep q).1.2).card = _ at measured
      have none : blocked (support q) q.1 [] = ∅ := by classical simp [blocked]
      simp only [empty,none,Finset.card_empty,Nat.mul_zero,add_zero] at measured
      rw [← Option.some.inj hit,decide_eq_true_eq,← strict_partial_cover]
      constructor
      · intro lt
        have contra := Nat.mul_lt_mul_of_pos_right lt zero
        rw [measured] at contra
        exact Nat.lt_of_mul_lt_mul_left contra
      · intro lt
        have contra := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2^(budget q) by positivity)
        rw [← measured] at contra
        exact Nat.lt_of_mul_lt_mul_right contra
    · contradiction
  · have eq : some false = some out := by simpa [run,live] using hit
    rw [← Option.some.inj eq]
    exact iff_of_false Bool.false_ne_true (fun ⟨a,base,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩))

private abbrev familyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

def runCNF (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then run ([],familyEncode f) else none

theorem runCNF_exact {f : CNF Nat} {out : Bool} (hit : runCNF f = some out) :
    out = true ↔ f ∈ EUThreeSAT := by
  unfold runCNF at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp well
    have plain : SAT ([],familyEncode f) ↔ CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat (familyEncode f) := by
      simp [SAT,CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,AffineSystem.Holds]
    exact (run_exact hit).trans (plain.trans ((CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_sat shape).trans (and_iff_right shape).symm))
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverLeaf

