import ResidualNAEWireFixed
import ResidualNAEWireNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.NAE

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem positive_coloring (f : CNF Nat) (positive : OneSAT.positiveCheck f = true)
    (a : Nat → Bool) :
    f.evalNAE a = true ↔ Coloring (edgesOf (f.map (List.map Prod.fst))) a := by
  have pos := (OneSAT.positiveCheck_iff f).mp positive
  rw [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨left,right⟩ e he
    obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp he
    obtain ⟨line,inside,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,hu,yes⟩ := (Clause.eval_eq_true_iff ..).mp (left line inside)
    obtain ⟨v,hv,no⟩ := (Clause.eval_eq_true_iff ..).mp (right line inside)
    rw [pos line inside u hu] at yes
    rw [pos line inside v hv] at no
    exact ⟨u.1,List.mem_toFinset.mpr (List.mem_map_of_mem hu),
      v.1,List.mem_toFinset.mpr (List.mem_map_of_mem hv),yes,by cases bit : a v.1 <;> simp_all⟩
  · intro model
    have each (r : Clause Nat) (hr : r ∈ f) : Mixed (r.map Prod.fst).toFinset a :=
      model _ (mem_edgesOf.mpr ⟨_,List.mem_map_of_mem hr,rfl⟩)
    constructor
    · intro r hr
      obtain ⟨u,hu,_,_,yes,_⟩ := each r hr
      obtain ⟨l,hl,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by rw [pos r hr l hl,e]; exact yes⟩
    · intro r hr
      obtain ⟨_,_,v,hv,_,no⟩ := each r hr
      obtain ⟨l,hl,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by
        rw [pos r hr l hl,e,no]
        rfl⟩

theorem positive_nae_image (f : CNF Nat) (pass : PositiveOneInExactThreeSAT.syntaxCheck f = true) :
    OneSAT.positiveCheck (f.flatMap NAEEUThreeSAT.clause) = true := by
  obtain ⟨width,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff f).mp pass
  have pos := (OneSAT.positiveCheck_iff f).mp positive
  apply (OneSAT.positiveCheck_iff _).mpr
  intro r hr l hl
  obtain ⟨c,hc,produced⟩ := List.mem_flatMap.mp hr
  obtain ⟨x,y,z,shape⟩ := List.length_eq_three.mp (width c hc).1
  subst c
  have xPos := pos _ hc x (by simp)
  have yPos := pos _ hc y (by simp)
  have zPos := pos _ hc z (by simp)
  simp only [NAEEUThreeSAT.clause,Clause.oneNAEEncoding,List.getD,List.mem_cons,List.not_mem_nil,
    or_false] at produced
  rcases produced with rfl | rfl | rfl | rfl <;>
    rcases List.mem_cons.mp hl with rfl | tail <;>
    try (rcases List.mem_cons.mp tail with rfl | tail <;>
      try obtain rfl := List.mem_singleton.mp tail)
  all_goals simp [NAEEUThreeSAT.liftLiteral,xPos,yPos,zPos]

private theorem source_width (f : CNF Nat) (pass : PositiveOneInExactThreeSAT.syntaxCheck f = true) :
    ∀ r ∈ (f.flatMap NAEEUThreeSAT.clause), r.length = 3 := by
  have src : f.IsExactThreeDistinct := (PositiveOneInExactThreeSAT.syntaxCheck_iff f).mp pass |>.1
  intro r hr
  obtain ⟨c,hc,made⟩ := List.mem_flatMap.mp hr
  exact (NAEEUThreeSAT.exact_clause c (src c hc) r made).1

noncomputable def compileFixed {cap : Nat} (g : EqualityGadget (cap+2)) (f : CNF Nat) : CNF Nat :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then
    encodeRows (wiredRows g (f.flatMap NAEEUThreeSAT.clause))
  else encode g.core

theorem compileFixed_correct {cap : Nat} (g : EqualityGadget (cap+2)) (f : CNF Nat) :
    (compileFixed g f).Satisfiable ↔ f ∈ PositiveOneInExactThreeSAT := by
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
  by_cases pass : PositiveOneInExactThreeSAT.syntaxCheck f = true
  · have src : f.IsExactThreeDistinct :=
      (PositiveOneInExactThreeSAT.syntaxCheck_iff f).mp pass |>.1
    have transfer :
        (∃ a, Coloring (edgesOf ((f.flatMap NAEEUThreeSAT.clause).map (List.map Prod.fst))) a) ↔
        CNF.NAESatisfiable (f.flatMap NAEEUThreeSAT.clause) :=
      exists_congr fun a => (positive_coloring _ (positive_nae_image f pass) a).symm
    have exactOne := (wired_colorable g _ (source_width f pass)).trans
      (transfer.trans (NAEEUThreeSAT.naeSatisfiable_formula f src))
    simpa [compileFixed,pass,OneSAT] using exactOne
  · have no : ¬ (encode g.core).Satisfiable := fun ⟨a,model⟩ =>
      g.uncolorable ⟨a,eval_encode.mp model⟩
    simp [compileFixed,pass,no]

theorem compileFixed_poly {cap : Nat} (g : EqualityGadget (cap+2)) :
    ComputableInPolyTime (compileFixed g) encCNF encCNF :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    ((encoded_wired_poly g).comp (listFlatMap_poly NAEEUThreeSAT.computableInPolyTime_clause))
    (const (encode g.core))

private theorem flatMap_length_fixed {A B : Type} (xs : List A) (emit : A → List B)
    (count : Nat) (same : ∀ x ∈ xs, (emit x).length = count) :
    (xs.flatMap emit).length = count*xs.length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [same x (by simp),ih (fun y hy => same y (List.mem_cons_of_mem _ hy))]
    exact Nat.add_comm _ _

theorem compileFixed_clause_count {cap : Nat} (g : EqualityGadget (cap+2)) (f : CNF Nat)
    (pass : PositiveOneInExactThreeSAT.syntaxCheck f = true) :
    (compileFixed g f).length = 8 * (1+3*g.rows.length) * f.length := by
  have count (h : CNF Nat) : (wiredRows g h).length = h.length + g.rows.length*(3*h.length) := by
    have emitted := flatMap_length_fixed (wires h) (wireRows g) g.rows.length
      (fun w _ => by simp [wireRows])
    have links : (wires h).length = 3*h.length := by
      unfold wires
      rw [flatMap_length_fixed _ _ 3 (fun _ _ => rfl),List.length_zipIdx]
    simp [wiredRows,baseRows,emitted,links]
  rw [compileFixed,ite_eq_left pass,encodeRows,flatMap_length_fixed _ _ 2 (fun _ _ => rfl)]
  rw [count,flatMap_length_fixed _ _ 4 (fun _ _ => rfl)]
  ring

abbrev CapFixedInput (cap : Nat) :=
  {f : CNF Nat // (∀ r ∈ f, r.length = 3) ∧
    ∀ d ≤ cap, Probe.scan d f = false ∧ HornPair.runWith (HornPair.evidenceAt d) f = f}

def encCapFixed (cap : Nat) : CapFixedInput cap ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

private theorem encoded_width {rs : Rows} (h : ∀ r ∈ rs, r.length = 3) :
    ∀ c ∈ encodeRows rs, c.length = 3 := by
  intro c hc
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hc
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simpa using h r hr

theorem compileFixed_shape {cap : Nat} (g : EqualityGadget (cap+2)) (f : CNF Nat) :
    (∀ r ∈ compileFixed g f, r.length = 3) ∧
      ∀ d ≤ cap, Probe.scan d (compileFixed g f) = false ∧
        HornPair.runWith (HornPair.evidenceAt d) (compileFixed g f) = compileFixed g f := by
  unfold compileFixed
  split
  · exact ⟨encoded_width (fun r hr => (wiredRows_shape g _ hr).1),
      fun d hd => ⟨wired_probe_declines g _ d hd,wired_fixed g _ d hd⟩⟩
  · exact ⟨fun r hr => (uniform_encode g.core g.uniform r hr).1,
      fun d hd =>
        let bound := wider_cap_declines cap g.uniform g.expands d hd
        ⟨bound.1,bound.2.2⟩⟩

def CapFixedSAT (cap : Nat) : Set (CapFixedInput cap) := {f | f.1.Satisfiable}

theorem capFixed_npComplete {cap : Nat} (g : EqualityGadget (cap+2)) :
    NPComplete (encCapFixed cap) (CapFixedSAT cap) := by
  let target (f : CNF Nat) : CapFixedInput cap := ⟨compileFixed g f,compileFixed_shape g f⟩
  have native : ComputableInPolyTime target encCNF (encCapFixed cap) :=
    (compileFixed_poly g).of_enc_eq (fun _ => rfl)
  have front : PolyTimeReducible encCNF (encCapFixed cap) PositiveOneInExactThreeSAT (CapFixedSAT cap) :=
    ⟨target,native,fun f => (compileFixed_correct g f).symm⟩
  have project : ComputableInPolyTime (fun f : CapFixedInput cap => f.1) (encCapFixed cap) encCNF := by
    obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible (encCapFixed cap) encCNF (CapFixedSAT cap) ThreeSAT :=
    ⟨Subtype.val,project,fun f => ⟨fun h => ⟨fun r hr => (f.2.1 r hr).le,h⟩,And.right⟩⟩
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,
    PositiveOneInExactThreeSAT_npComplete.2.trans front⟩

theorem capFixed_npComplete_of_expansion {cap : Nat} {edges : Hypergraph}
    (size : ThreeUniform edges) (expand : LargeUnions edges (cap+2))
    (no : ¬ ∃ a, Coloring edges a) : NPComplete (encCapFixed cap) (CapFixedSAT cap) := by
  obtain ⟨g⟩ := exists_equalityGadget size expand no
  exact capFixed_npComplete g

theorem P_eq_NP_of_capFixed_solver {cap : Nat} (g : EqualityGadget (cap+2))
    (ask : CapFixedInput cap → Bool) (native : ComputableInPolyTime ask (encCapFixed cap) encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  (capFixed_npComplete g).P_eq_NP_of_mem_P
    (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) enc

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.compileFixed_correct
#print axioms CanonicalResidual.NAE.compileFixed_poly
#print axioms CanonicalResidual.NAE.compileFixed_clause_count
#print axioms CanonicalResidual.NAE.capFixed_npComplete
#print axioms CanonicalResidual.NAE.P_eq_NP_of_capFixed_solver
