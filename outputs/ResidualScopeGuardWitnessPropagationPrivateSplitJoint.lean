import ResidualScopeGuardWitnessPropagationPrivateSplitNative
import ResidualNAEWireGadget

/-! Exact joint projections for bounded selections of ternary supports. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint

open Cslib.Logic.PL
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Mixed Coloring Agrees extend_coloring)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 950000

def patch (g : CNF Nat) : Hypergraph := (g.map support).toFinset

theorem mem_patch {g : CNF Nat} {e : Finset Nat} : e ∈ patch g ↔ ∃ r ∈ g, support r = e := by
  simp [patch]

theorem patch_mono {g h : CNF Nat} (sub : g ⊆ h) : patch g ⊆ patch h := by
  intro e he
  obtain ⟨r,used,rfl⟩ := mem_patch.mp he
  exact mem_patch.mpr ⟨r,sub used,rfl⟩

theorem patch_count (g : CNF Nat) : (patch g).card ≤ g.length := by
  simpa only [patch,List.length_map] using List.toFinset_card_le (g.map support)

def rowsOn (f : CNF Nat) (es : Hypergraph) : CNF Nat := f.filter fun r => decide (support r ∈ es)

theorem rowsOn_mem {f : CNF Nat} {es : Hypergraph} {r : Clause Nat} :
    r ∈ rowsOn f es ↔ r ∈ f ∧ support r ∈ es := by
  simp [rowsOn]

theorem patch_complete {f g : CNF Nat} (sub : g ⊆ f) : patch (rowsOn f (patch g)) = patch g := by
  ext e
  simp only [mem_patch,rowsOn_mem]
  constructor
  · rintro ⟨r,⟨_,h⟩,rfl⟩
    exact h
  · rintro ⟨r,used,rfl⟩
    exact ⟨r,⟨sub used,⟨r,used,rfl⟩⟩,rfl⟩

def Covers (f : CNF Nat) (es : Hypergraph) : Prop := ∀ r ∈ f,
  support r ∈ es ∧ ∃ s : Bool, ∀ l ∈ r, l.2 = s

def inside (g : CNF Nat) (s : Finset Nat) : CNF Nat := g.filter fun r => decide (support r ⊆ s)

private theorem inside_mem {g : CNF Nat} {s : Finset Nat} {r : Clause Nat} :
    r ∈ inside g s ↔ r ∈ g ∧ support r ⊆ s := by
  simp [inside]

private theorem eval_agrees {r : Clause Nat} {s : Finset Nat} {a b : Nat → Bool}
    (same : Agrees s a b) (supported : support r ⊆ s) : r.eval b = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  have agree {l : Literal Nat} (used : l ∈ r) : b l.1 = a l.1 :=
    same l.1 (supported (support_mem.mpr ⟨l,used,rfl⟩))
  exact ⟨fun ⟨l,used,bit⟩ => ⟨l,used,(agree used).symm.trans bit⟩,
    fun ⟨l,used,bit⟩ => ⟨l,used,(agree used).trans bit⟩⟩

theorem mixed_model {r : Clause Nat} {b : Nat → Bool} (mixed : Mixed (support r) b)
    (uniform : ∃ s : Bool, ∀ l ∈ r, l.2 = s) : r.eval b = true := by
  obtain ⟨s,all⟩ := uniform
  obtain ⟨u,hu,v,hv,yes,no⟩ := mixed
  have witness : ∃ w ∈ support r, b w = s := by
    cases s
    · exact ⟨v,hv,no⟩
    · exact ⟨u,hu,yes⟩
  obtain ⟨w,hw,bit⟩ := witness
  obtain ⟨l,used,atName⟩ := support_mem.mp hw
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by rw [atName,all l used]; exact bit⟩

theorem projection_exact {g : CNF Nat} {es : Hypergraph} {cap : Nat} (covers : Covers g es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (small : (patch g).card ≤ cap)
    (s : Finset Nat) (a : Nat → Bool)
    (sparse : s.card ≤ 3 ∨ ∀ e ∈ patch g, e ⊆ s ∨ (e ∩ s).card ≤ 1) :
    (∃ b, Agrees s a b ∧ g.eval b = true) ↔ (inside g s).eval a = true := by
  constructor
  · rintro ⟨b,agree,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨source,known⟩ := inside_mem.mp used
    exact (eval_agrees agree known).symm.trans ((CNF.eval_eq_true_iff ..).mp model r source)
  · intro valid
    let out := (patch g).filter fun e => ¬ e ⊆ s
    have into : out ⊆ es := by
      intro e used
      obtain ⟨r,hr,rfl⟩ := mem_patch.mp (Finset.mem_filter.mp used).1
      exact (covers r hr).1
    have outSmall : out.card ≤ cap := (Finset.card_le_card (Finset.filter_subset ..)).trans small
    obtain ⟨b,agree,model⟩ := extend_coloring out s a (fun e here => uniform e (into here))
      (fun t sub live count => expands t (sub.trans into) live (count.trans outSmall))
      (fun e here known => ((Finset.mem_filter.mp here).2 known).elim)
      (sparse.imp_right fun hs e here => hs e (Finset.mem_filter.mp here).1)
    refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases hs : support r ⊆ s
    · exact (eval_agrees agree hs).trans ((CNF.eval_eq_true_iff ..).mp valid r (inside_mem.mpr ⟨hr,hs⟩))
    · have entry : support r ∈ out := Finset.mem_filter.mpr ⟨mem_patch.mpr ⟨r,hr,rfl⟩,hs⟩
      exact mixed_model (model _ entry) (covers r hr).2

theorem two_pins_extend {g : CNF Nat} {es : Hypergraph} {cap : Nat} (covers : Covers g es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (small : (patch g).card ≤ cap)
    {s : Finset Nat} (two : s.card ≤ 2) (a : Nat → Bool) : ∃ b, Agrees s a b ∧ g.eval b = true := by
  apply (projection_exact covers uniform expands small s a (.inl (two.trans (by decide)))).mpr
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨source,all⟩ := inside_mem.mp used
  have three := uniform _ (covers r source).1
  have few := Finset.card_le_card all
  omega

def Taut (r : Clause Nat) : Prop := ∀ a : Nat → Bool, r.eval a = true

def Justified (cap : Nat) (f frame : CNF Nat) (r : Clause Nat) : Prop := r.length ≤ 2 ∧
  ∃ g : CNF Nat, g ⊆ f ∧ (patch g).card ≤ cap ∧
    ∀ a : Nat → Bool, frame.eval a = true → g.eval a = true → r.eval a = true

theorem justified_complete_patch {cap : Nat} {f frame : CNF Nat} {r : Clause Nat} :
    Justified cap f frame r ↔ r.length ≤ 2 ∧
      ∃ es : Hypergraph, es.card ≤ cap ∧
        ∀ a : Nat → Bool, frame.eval a = true → (rowsOn f es).eval a = true → r.eval a = true := by
  constructor
  · rintro ⟨width,g,sub,capBound,proof⟩
    refine ⟨width,patch g,capBound,fun a fixed model => proof a fixed ((CNF.eval_eq_true_iff ..).mpr ?_)⟩
    intro c hc
    exact (CNF.eval_eq_true_iff ..).mp model c (rowsOn_mem.mpr ⟨sub hc,mem_patch.mpr ⟨c,hc,rfl⟩⟩)
  · rintro ⟨width,es,capBound,proof⟩
    refine ⟨width,rowsOn f es,fun _ used => (rowsOn_mem.mp used).1,?_,proof⟩
    apply (Finset.card_le_card ?_).trans capBound
    intro e used
    obtain ⟨c,hc,rfl⟩ := mem_patch.mp used
    exact (rowsOn_mem.mp hc).2

inductive Learns (cap : Nat) (f : CNF Nat) : CNF Nat → Prop where
  | init : Learns cap f []
  | add {frame : CNF Nat} {r : Clause Nat} :
      Learns cap f frame → Justified cap f frame r → Learns cap f (r :: frame)

theorem learns_sound {cap : Nat} {f frame : CNF Nat} (trace : Learns cap f frame)
    {a : Nat → Bool} (model : f.eval a = true) : frame.eval a = true := by
  induction trace with
  | init => rfl
  | add prior step ih =>
    obtain ⟨_,g,sub,_,proof⟩ := step
    have localModel : g.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (sub hr)
    simp [CNF.eval_cons,ih,proof a ih localModel]

theorem justified_taut {cap : Nat} {f frame : CNF Nat} {es : Hypergraph} {r : Clause Nat}
    (covers : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (ready : ∀ c ∈ frame, Taut c) (step : Justified cap f frame r) : Taut r := by
  intro a
  obtain ⟨width,g,sub,small,proof⟩ := step
  have two : (support r).card ≤ 2 := by
    have le := List.toFinset_card_le (r.map Prod.fst)
    change (support r).card ≤ (r.map Prod.fst).length at le
    simpa only [List.length_map] using le.trans (by simpa using width : (r.map Prod.fst).length ≤ 2)
  obtain ⟨b,same,model⟩ := two_pins_extend (fun c used => covers c (sub used)) uniform expands small two a
  have holds := proof b ((CNF.eval_eq_true_iff ..).mpr fun c hc => ready c hc b) model
  exact (eval_agrees same (Finset.Subset.refl _)).symm.trans holds

theorem all_learned_taut {cap : Nat} {f frame : CNF Nat} {es : Hypergraph}
    (covers : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (trace : Learns cap f frame) : ∀ c ∈ frame, Taut c := by
  induction trace with
  | init => simp
  | add prior step ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | old
    · exact justified_taut covers uniform expands ih step
    · exact ih c old

theorem no_learned_refutation {cap : Nat} {f frame : CNF Nat} {es : Hypergraph}
    (covers : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (trace : Learns cap f frame) (a : Nat → Bool) : frame.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun c used => all_learned_taut covers uniform expands trace c used a

theorem selected_denials_exact {f : CNF Nat} (hits : List (Clause Nat × Nat)) (seen : hits ⊆ f.zipIdx)
    (a : Nat → Bool) : (CNF.relabel visible (hits.map Prod.fst)).eval a = true ↔
      ∀ p ∈ hits, PairDenials.status (board f) a (denial p.1 p.2) = true := by
  rw [CNF.relabel,CNF.eval_map_eq_true_iff,List.forall_mem_map]
  exact ⟨fun h p hp => (status_exact (seen hp) a).trans (h p hp),
    fun h p hp => (status_exact (seen hp) a).symm.trans (h p hp)⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint
