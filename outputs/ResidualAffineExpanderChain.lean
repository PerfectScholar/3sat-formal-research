import ResidualAffineCertificateNative
import ResidualSemanticSupportExpander

/-! Ternary encodings of local parities with a bounded-scope read back to edge variables. -/
namespace CanonicalResidual.AffineExpanderChain

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM Finset BitString SemanticSupport
open AffineCertificate (Gate rows equation)

noncomputable section

variable {V E : Type*} [DecidableEq E]

abbrev Name (V E : Type*) := E ⊕ ((V × Nat) ⊕ Unit)

private def edge (enc : Name V E ↪ Nat) (x : E) : Nat := enc (.inl x)

private def partialName (enc : Name V E ↪ Nat) (v : V) (i : Nat) : Nat := enc (.inr (.inl (v,i)))

private def dummy (enc : Name V E ↪ Nat) : Nat := enc (.inr (.inr ()))

private def prefixSum (a : E → Bool) (xs : List E) (i : Nat) : Bool := ((xs.take i).map a).sum

omit [DecidableEq E] in
private theorem prefixSum_succ (a : E → Bool) (xs : List E) (i : Nat) (hi : i < xs.length) :
    prefixSum a xs (i+1) = prefixSum a xs i + a xs[i] := by
  simp only [prefixSum,List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton]

private theorem prefixSum_eq {a b : E → Bool} {xs : List E} {i : Nat}
    (same : ∀ x ∈ (xs.take i).toFinset, a x = b x) : prefixSum a xs i = prefixSum b xs i := by
  unfold prefixSum
  rw [List.map_congr_left (fun x hx => same x (List.mem_toFinset.mpr hx))]

private def localRead (xs : V → List E) : Name V E → Read E
  | .inl x => ⟨{x},fun a => a x,fun eq => eq x (mem_singleton_self x)⟩
  | .inr (.inl (v,i)) => ⟨((xs v).take i).toFinset,fun a => prefixSum a (xs v) i,prefixSum_eq⟩
  | .inr (.inr _) => ⟨∅,fun _ => false,fun _ => rfl⟩

private def readback (enc : Name V E ↪ Nat) (xs : V → List E) (x : Nat) : Read E :=
  localRead xs (Function.invFun enc x)

private theorem reads_edge (enc : Name V E ↪ Nat) (xs : V → List E) (a : E → Bool) (x : E) :
    readAssignment (readback enc xs) a (edge enc x) = a x := by
  unfold readAssignment readback edge
  rw [Function.leftInverse_invFun enc.injective (Sum.inl x)]
  rfl

private theorem reads_prefix (enc : Name V E ↪ Nat) (xs : V → List E) (a : E → Bool) (v : V) (i : Nat) :
    readAssignment (readback enc xs) a (partialName enc v i) = prefixSum a (xs v) i := by
  unfold readAssignment readback partialName
  rw [Function.leftInverse_invFun enc.injective (Sum.inr (Sum.inl (v,i)))]
  rfl

private theorem readback_width (enc : Name V E ↪ Nat) (xs : V → List E) {degree : Nat}
    (positive : 1 ≤ degree) (degrees : ∀ v, (xs v).length ≤ degree) (x : Nat) :
    (readback enc xs x).scope.card ≤ degree := by
  unfold readback
  rcases Function.invFun enc x with e | ⟨v,i⟩ | u
  · simpa [localRead] using positive
  · apply (List.toFinset_card_le _).trans
    rw [List.length_take]
    exact (Nat.min_le_right _ _).trans (degrees v)
  · simp [localRead]

private def pin (enc : Name V E ↪ Nat) (v : V) (i : Nat) (b : Bool) : Gate :=
  (dummy enc,dummy enc,partialName enc v i,b)

private def step (enc : Name V E ↪ Nat) (v : V) (x : E) (i : Nat) : Gate :=
  (partialName enc v i,edge enc x,partialName enc v (i+1),false)

private def block (enc : Name V E ↪ Nat) (v : V) (xs : List E) (b : Bool) : List Gate :=
  pin enc v 0 false :: pin enc v xs.length b :: xs.zipIdx.map (fun (x,i) => step enc v x i)

omit [DecidableEq E] in
private theorem pin_exact (enc : Name V E ↪ Nat) (v : V) (i : Nat) (b : Bool) (a : Nat → Bool) :
    (equation (pin enc v i b)).Holds a ↔ a (partialName enc v i) = b := by
  cases h : a (dummy enc) <;> cases k : a (partialName enc v i) <;>
    cases b <;> simp [equation,pin,AffineEquation.Holds,h,k,Bool.add_eq_xor]

omit [DecidableEq E] in
private theorem step_exact (enc : Name V E ↪ Nat) (v : V) (x : E) (i : Nat) (a : Nat → Bool) :
    (equation (step enc v x i)).Holds a ↔ a (partialName enc v (i+1)) = a (partialName enc v i) + a (edge enc x) := by
  simp only [equation,step,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  cases a (partialName enc v i) <;> cases a (edge enc x) <;> cases a (partialName enc v (i+1)) <;> decide

private theorem block_readback (enc : Name V E ↪ Nat) (xs : V → List E) (v : V) (b : Bool) (a : E → Bool)
    (parity : prefixSum a (xs v) (xs v).length = b) :
    ∀ q ∈ (block enc v (xs v) b).map equation, q.Holds (readAssignment (readback enc xs) a) := by
  intro q hq
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
  simp only [block,List.mem_cons] at hg
  rcases hg with rfl | rfl | rest
  · rw [pin_exact,reads_prefix]
    rfl
  · rw [pin_exact,reads_prefix]
    exact parity
  · obtain ⟨⟨x,i⟩,hi,rfl⟩ := List.mem_map.mp rest
    obtain ⟨valid,equal⟩ : ∃ h : i < (xs v).length, x = (xs v)[i] := by
      have listed := List.mem_zipIdx hi
      exact ⟨by simpa using listed.2.1,by simpa using listed.2.2⟩
    rw [step_exact,reads_prefix,reads_prefix,reads_edge,prefixSum_succ a (xs v) i valid,equal]

omit [DecidableEq E] in
private theorem block_projects (enc : Name V E ↪ Nat) (v : V) (xs : List E) (b : Bool) (a : Nat → Bool)
    (model : ∀ q ∈ (block enc v xs b).map equation, q.Holds a) :
    prefixSum (a ∘ edge enc) xs xs.length = b := by
  have initial := (pin_exact enc v 0 false a).mp (model _ (List.mem_map_of_mem (by simp [block])))
  have final := (pin_exact enc v xs.length b a).mp (model _ (List.mem_map_of_mem (by simp [block])))
  have current (i : Nat) (hi : i ≤ xs.length) : a (partialName enc v i) = prefixSum (a ∘ edge enc) xs i := by
    induction i with
    | zero => exact initial
    | succ i ih =>
        have valid : i < xs.length := by omega
        have slot : (xs[i],i) ∈ xs.zipIdx := by
          have h : i < xs.zipIdx.length := by simpa using valid
          simpa only [List.getElem_zipIdx,Nat.zero_add] using List.getElem_mem h
        have hasStep : step enc v xs[i] i ∈ block enc v xs b := by
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem slot))
        rw [(step_exact enc v xs[i] i a).mp (model _ (List.mem_map_of_mem hasStep)),
          ih (by omega),prefixSum_succ _ _ _ valid,Function.comp_apply]
  exact (current xs.length le_rfl).symm.trans final

def solveRows (f : CNF Nat) : Bool := XORSAT.solve (AffineCertificate.extract f)

theorem solveRows_poly : ComputableInPolyTime solveRows encCNF encBool :=
  XORSAT.computableInPolyTime_solve.comp AffineCertificate.extract_poly

theorem solveRows_exact (gs : List Gate) :
    solveRows (gs.flatMap rows) = true ↔ CNF.Satisfiable (gs.flatMap rows) := by
  let f := gs.flatMap rows
  constructor
  · intro yes
    change XORSAT.solve (AffineCertificate.extract f) = true at yes
    obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
    have shown := ha _ (AffineCertificate.offered_of_rows (fun q hq => List.mem_flatMap.mpr ⟨g,hg,hq⟩))
    exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation a g).mpr shown) r used
  · rintro ⟨a,ha⟩
    change XORSAT.solve (AffineCertificate.extract f) = true
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨a,AffineCertificate.extract_holds ha⟩

section Graph

variable [Fintype V] [DecidableEq V] [Fintype E]

private def incident (ends : E → Sym2 V) (v : V) : List E := (Multigraph.incidence ends v).toList

omit [DecidableEq E] [Fintype V] in
private theorem incident_parity (ends : E → Sym2 V) (v : V) (a : E → Bool) :
    prefixSum a (incident ends v) (incident ends v).length = parityOn (Multigraph.incidence ends v) a := by
  rw [prefixSum,List.take_length,parityOn_eq_sum]
  exact sum_map_toList _ _

def gates (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) : List Gate :=
  (univ : Finset V).toList.flatMap (fun v => block enc v (incident ends v) (charge v))

def formula (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) : CNF Nat :=
  (gates enc ends charge).flatMap rows

omit [DecidableEq E] in
private theorem located {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool} {g : Gate} :
    g ∈ gates enc ends charge ↔ ∃ v, g ∈ block enc v (incident ends v) (charge v) := by
  simp [gates]

theorem formula_satisfiable (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) :
    (formula enc ends charge).Satisfiable ↔ (CNF.tseitinFormula ends charge).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨a ∘ edge enc,(CNF.eval_tseitinFormula_eq_true_iff _).mpr fun v => ?_⟩
    rw [← incident_parity]
    apply block_projects enc v _ _ a
    intro q hq
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
    apply (AffineCertificate.rows_equation a g).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r
      (List.mem_flatMap.mpr ⟨g,located.mpr ⟨v,hg⟩,hr⟩)
  · rintro ⟨a,model⟩
    refine ⟨readAssignment (readback enc (incident ends)) a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,hv⟩ := located.mp hg
    have parity := (CNF.eval_tseitinFormula_eq_true_iff _).mp model v
    have law := block_readback enc (incident ends) v (charge v) a ((incident_parity ends v a).trans parity)
    have fact := (AffineCertificate.rows_equation _ g).mpr (law _ (List.mem_map_of_mem hv))
    exact (CNF.eval_eq_true_iff ..).mp fact r used

omit [DecidableEq E] in
theorem formula_width (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) :
    ∀ r ∈ formula enc ends charge, r.length = 3 := by
  intro r hr
  obtain ⟨⟨x,y,z,b⟩,_,used⟩ := List.mem_flatMap.mp hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> rfl

omit [DecidableEq E] in
theorem formula_length (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool)
    {degree : Nat} (degrees : ∀ v, (Multigraph.incidence ends v).card ≤ degree) :
    (formula enc ends charge).length ≤ 4*(degree+2)*Fintype.card V := by
  have localSize (v : V) : (block enc v (incident ends v) (charge v)).length ≤ degree+2 := by
    have fit := degrees v
    simp only [block,List.length_cons,List.length_map,List.length_zipIdx,incident,length_toList]
    omega
  have gateCount : (gates enc ends charge).length ≤ Fintype.card V*(degree+2) := by
    rw [gates,List.length_flatMap]
    have := List.sum_le_length_nsmul
      ((univ : Finset V).toList.map (fun v => (block enc v (incident ends v) (charge v)).length))
      (degree+2) (by
        intro n hn
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hn
        exact localSize v)
    simpa only [List.length_map,length_toList,card_univ,nsmul_eq_mul,Nat.cast_id] using this
  have count (gs : List Gate) : (gs.flatMap rows).length = 4*gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        obtain ⟨x,y,z,b⟩ := g
        simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
        change 4+4*gs.length = 4*(gs.length+1)
        omega
  rw [formula,count,Nat.mul_assoc,Nat.mul_comm (degree+2)]
  exact Nat.mul_le_mul_left _ gateCount

private theorem origin {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool} {p : Fact Nat}
    (source : ClauseInputs (formula enc ends charge) p) :
    ∃ v, Implies (parityLaw ends charge) {v} (pull (readback enc (incident ends)) p) := by
  obtain ⟨r,hr,rfl⟩ := source
  obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,hv⟩ := located.mp hg
  refine ⟨v,fun a model => ?_⟩
  have parity := (incident_parity ends v a).trans (model v (mem_singleton_self v))
  have law := block_readback enc (incident ends) v (charge v) a parity
  have fact := (AffineCertificate.rows_equation _ g).mpr (law _ (List.mem_map_of_mem hv))
  exact (CNF.eval_eq_true_iff ..).mp fact r used

theorem refutation_lower {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {scale degree fanIn width : Nat} (connected : (Multigraph.toSimpleGraph ends).Connected)
    (expand : ScaledExpansion (Multigraph.edgeCut ends) scale)
    (positive : 1 ≤ degree) (degrees : ∀ v, (Multigraph.incidence ends v).card ≤ degree)
    {p : Fact Nat} (proof : Derivation (ClauseInputs (formula enc ends charge)) fanIn width p)
    (refutes : ∀ a, ¬p.holds a) : Fintype.card V ≤ (fanIn+1)*max 1 (scale*(width*degree)) := by
  exact refutation_budget (parity_repair ends charge) expand
    (readback_width enc (incident ends) positive (by simpa [incident] using degrees))
    (fun _ => origin) (fun _ hs => Tseitin.exists_forall_mem_parityOn_incidence_eq connected charge hs)
    proof refutes

end Graph

namespace SharedTerminal

variable [Fintype V] [DecidableEq V] [Fintype E]

def terminal (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (root : V) : Nat :=
  partialName enc root (incident ends root).length

omit [DecidableEq E] [Fintype V] in
theorem terminal_injective (enc : Name V E ↪ Nat) (ends : E → Sym2 V) : Function.Injective (terminal enc ends) := by
  intro v w eq
  exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (enc.injective eq)))).1

private def initial (enc : Name V E ↪ Nat) (root : V) : Nat := partialName enc root 0

private def openBlock (enc : Name V E ↪ Nat) (v : V) (xs : List E) : List Gate :=
  pin enc v 0 false :: xs.zipIdx.map (fun (x,i) => step enc v x i)

omit [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E] in
private theorem open_sublist (enc : Name V E ↪ Nat) (v : V) (xs : List E) (b : Bool) :
    (openBlock enc v xs).Sublist (block enc v xs b) :=
  List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))

private def vertex (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) (root v : V) : List Gate :=
  if v=root then openBlock enc v (incident ends v) else block enc v (incident ends v) (charge v)

omit [DecidableEq E] [Fintype V] in
private theorem vertex_sublist (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) (root v : V) :
    (vertex enc ends charge root v).Sublist (block enc v (incident ends v) (charge v)) := by
  unfold vertex
  split
  · exact open_sublist ..
  · exact List.Sublist.refl _

private def copyGate (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (root : V) (out : Nat) : Gate :=
  (initial enc root,terminal enc ends root,out,false)

def network (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool)
    (root : V) (outputs : List Nat) : List Gate :=
  (univ : Finset V).toList.flatMap (vertex enc ends charge root) ++ outputs.map (copyGate enc ends root)

def body (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) (root : V) (outputs : List Nat) : CNF Nat :=
  (network enc ends charge root outputs).flatMap rows

def Apart (enc : Name V E ↪ Nat) (outputs : List Nat) : Prop := ∀ x ∈ outputs, ∀ q, x ≠ enc q

omit [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E] in
private theorem base_gate {enc : Name V E ↪ Nat} {v : V} {xs : List E} {b : Bool} {g : Gate}
    (live : g ∈ block enc v xs b) : ∃ x y z, g.1 = enc x ∧ g.2.1 = enc y ∧ g.2.2.1 = enc z := by
  simp only [block,List.mem_cons] at live
  rcases live with rfl | rfl | rest
  · exact ⟨.inr (.inr ()),.inr (.inr ()),.inr (.inl (v,0)),rfl,rfl,rfl⟩
  · exact ⟨.inr (.inr ()),.inr (.inr ()),.inr (.inl (v,xs.length)),rfl,rfl,rfl⟩
  · obtain ⟨⟨x,i⟩,_,rfl⟩ := List.mem_map.mp rest
    exact ⟨.inr (.inl (v,i)),.inl x,.inr (.inl (v,i+1)),rfl,rfl,rfl⟩

private def localReader (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (outputs : List Nat) (bit : Bool)
    (v : Nat) : Read E := if v ∈ outputs then ⟨∅,fun _ => bit,fun _ => rfl⟩ else readback enc (incident ends) v

omit [Fintype V] in
private theorem reads_output (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (outputs : List Nat) (bit : Bool)
    (a : E → Bool) {v : Nat} (live : v ∈ outputs) :
    readAssignment (localReader enc ends outputs bit) a v = bit := by
  simp [readAssignment,localReader,live]

omit [Fintype V] in
private theorem reads_kept {enc : Name V E ↪ Nat} {outputs : List Nat} (apart : Apart enc outputs)
    (ends : E → Sym2 V) (bit : Bool) (a : E → Bool) (q : Name V E) :
    readAssignment (localReader enc ends outputs bit) a (enc q) =
      readAssignment (readback enc (incident ends)) a (enc q) := by
  have hv : enc q ∉ outputs := fun h => apart _ h q rfl
  simp [readAssignment,localReader,hv]

omit [Fintype V] in
private theorem reads_initial {enc : Name V E ↪ Nat} {outputs : List Nat} (apart : Apart enc outputs)
    (ends : E → Sym2 V) (root : V) (bit : Bool) (a : E → Bool) :
    readAssignment (localReader enc ends outputs bit) a (initial enc root) = false := by
  exact (reads_kept apart ends bit a (.inr (.inl (root,0)))).trans ((reads_prefix enc (incident ends) a root 0).trans rfl)

omit [Fintype V] in
private theorem reads_terminal {enc : Name V E ↪ Nat} {outputs : List Nat} (apart : Apart enc outputs)
    (ends : E → Sym2 V) (root : V) (bit : Bool) (a : E → Bool) :
    readAssignment (localReader enc ends outputs bit) a (terminal enc ends root) = parityOn (Multigraph.incidence ends root) a := by
  exact (reads_kept apart ends bit a (.inr (.inl (root,(incident ends root).length)))).trans
    ((reads_prefix enc (incident ends) a root _).trans (incident_parity ends root a))

omit [Fintype V] in
private theorem reads_gate {enc : Name V E ↪ Nat} {outputs : List Nat} (apart : Apart enc outputs)
    {ends : E → Sym2 V} (v : V) (b bit : Bool) (a : E → Bool)
    (parity : parityOn (Multigraph.incidence ends v) a = b) {g : Gate}
    (used : g ∈ block enc v (incident ends v) b) :
    (equation g).Holds (readAssignment (localReader enc ends outputs bit) a) := by
  have fact := block_readback enc (incident ends) v b a ((incident_parity ..).trans parity)
    (equation g) (List.mem_map_of_mem used)
  obtain ⟨x,y,z,hx,hy,hz⟩ := base_gate used
  obtain ⟨i,j,k,b⟩ := g
  simp only [equation,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at fact ⊢
  change i = enc x at hx
  change j = enc y at hy
  change k = enc z at hz
  rw [hx,hy,hz,reads_kept apart ends bit a,reads_kept apart ends bit a,reads_kept apart ends bit a]
  simpa only [hx,hy,hz] using fact

omit [DecidableEq E] [Fintype V] in
private theorem copy_exact (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (root : V) (out : Nat)
    (a : Nat → Bool) (zero : a (initial enc root) = false) :
    (equation (copyGate enc ends root out)).Holds a ↔ a out = a (terminal enc ends root) := by
  cases x : a (terminal enc ends root) <;> cases y : a out <;>
    simp [copyGate,equation,AffineEquation.Holds,zero,x,y,Bool.add_eq_xor]

omit [DecidableEq E] in
private theorem body_gate {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs : List Nat} {a : Nat → Bool}
    (model : (body enc ends charge root outputs).eval a = true) {g : Gate}
    (used : g ∈ network enc ends charge root outputs) : (equation g).Holds a := by
  apply (AffineCertificate.rows_equation a g).mp
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r
    (List.mem_flatMap.mpr ⟨g,used,hr⟩)

omit [DecidableEq E] in
private theorem at_vertex {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs : List Nat} {v : V} {g : Gate} (used : g ∈ vertex enc ends charge root v) :
    g ∈ network enc ends charge root outputs :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,mem_toList.mpr (mem_univ v),used⟩)

omit [DecidableEq E] in
theorem outputs_forced {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs : List Nat} (odd : parityOn univ charge = true) (atRoot : charge root = false)
    {a : Nat → Bool} (model : (body enc ends charge root outputs).eval a = true) :
    ∀ x ∈ outputs, a x = true := by
  have start : a (initial enc root) = false := by
    apply (pin_exact enc root 0 false a).mp
    exact body_gate model (at_vertex (v := root) (by simp [vertex,openBlock]))
  have terminal_value : a (terminal enc ends root) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro zero
    have obeys (v : V) : parityOn (Multigraph.incidence ends v) (a ∘ edge enc) = charge v := by
      rw [← incident_parity]
      apply block_projects enc v _ _ a
      intro q hq
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
      by_cases same : v=root
      · subst v
        simp only [block,List.mem_cons] at hg
        rcases hg with rfl | rfl | rest
        · exact (pin_exact ..).mpr start
        · exact (pin_exact ..).mpr (zero.trans atRoot.symm)
        · exact body_gate model (at_vertex (v := root) (by simp [vertex,openBlock,rest]))
      · exact body_gate model (at_vertex (v := v) (by simpa [vertex,same] using hg))
    have even := Tseitin.parityOn_univ_eq_false_of_forall obeys
    rw [odd] at even
    contradiction
  intro x hx
  have copy := body_gate model (List.mem_append_right _ (List.mem_map_of_mem hx))
  exact ((copy_exact enc ends root x a start).mp copy).trans terminal_value

theorem body_sat {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs : List Nat} (apart : Apart enc outputs) (connected : (Multigraph.toSimpleGraph ends).Connected)
    (odd : parityOn univ charge = true) (atRoot : charge root = false) :
    (body enc ends charge root outputs).Satisfiable := by
  obtain ⟨a,law⟩ := Tseitin.exists_forall_parityOn_incidence_eq connected charge root
  let assignment := readAssignment (localReader enc ends outputs true) a
  have rootParity : parityOn (Multigraph.incidence ends root) a = true := by simp [law,odd,atRoot]
  refine ⟨assignment,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
  obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hr
  have model : (equation g).Holds assignment := by
    rcases List.mem_append.mp hg with base | attached
    · obtain ⟨v,_,gate⟩ := List.mem_flatMap.mp base
      by_cases same : v=root
      · subst v
        have run : g ∈ openBlock enc root (incident ends root) := by simpa [vertex] using gate
        exact reads_gate apart root true true a rootParity ((open_sublist enc root _ true).subset run)
      · have localLaw : parityOn (Multigraph.incidence ends v) a = charge v := by simp [law,odd,same]
        exact reads_gate apart v (charge v) true a localLaw (by simpa [vertex,same] using gate)
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp attached
      apply (copy_exact enc ends root x assignment (reads_initial apart ends root true a)).mpr
      dsimp only [assignment]
      rw [reads_output enc ends outputs true a hx,reads_terminal apart ends root true a,rootParity]
  exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation _ g).mpr model) r used

omit [DecidableEq E] in
theorem body_width (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool) (root : V) (outputs : List Nat) :
    ∀ r ∈ body enc ends charge root outputs, r.length = 3 := by
  intro r hr
  obtain ⟨⟨x,y,z,b⟩,_,h⟩ := List.mem_flatMap.mp hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

omit [DecidableEq E] in
theorem body_length (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (charge : V → Bool)
    (root : V) (outputs : List Nat) {degree : Nat} (degrees : ∀ v, (Multigraph.incidence ends v).card ≤ degree) :
    (body enc ends charge root outputs).length ≤ 4*(Fintype.card V*(degree+2)+outputs.length) := by
  have localCount (v : V) : (vertex enc ends charge root v).length ≤ degree+2 := by
    apply (vertex_sublist enc ends charge root v).length_le.trans
    have fit := degrees v
    simp only [block,List.length_cons,List.length_map,List.length_zipIdx,incident,length_toList]
    omega
  have folded : ((univ : Finset V).toList.flatMap (vertex enc ends charge root)).length ≤ Fintype.card V*(degree+2) := by
    rw [List.length_flatMap]
    have bound := List.sum_le_length_nsmul ((univ : Finset V).toList.map fun v => (vertex enc ends charge root v).length)
      (degree+2) (by
        intro m hm
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
        exact localCount v)
    simpa only [List.length_map,length_toList,card_univ,nsmul_eq_mul,Nat.cast_id] using bound
  have four (gs : List Gate) : (gs.flatMap rows).length = 4*gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      obtain ⟨x,y,z,b⟩ := g
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4+4*gs.length = 4*(gs.length+1)
      omega
  rw [body,four,network,List.length_append,List.length_map]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right folded _)

omit [DecidableEq E] in
theorem outputs_present {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs : List Nat} {out : Nat} (listed : out ∈ outputs) :
    out ∈ (body enc ends charge root outputs).distinctVars := by
  let r : Clause Nat := [(initial enc root,true),(terminal enc ends root,true),(out,false)]
  have finalGate : copyGate enc ends root out ∈ network enc ends charge root outputs :=
    List.mem_append_right _ (List.mem_map_of_mem listed)
  have live : r ∈ body enc ends charge root outputs :=
    List.mem_flatMap.mpr ⟨_,finalGate,by simp [r,rows,copyGate]⟩
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,live,false,by simp [r]⟩)

private theorem low_origin {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs : List Nat} (apart : Apart enc outputs) (atRoot : charge root = false)
    {r : Clause Nat} (used : r ∈ body enc ends charge root outputs) :
    ∃ v, ∀ a, parityLaw ends charge v a → r.eval (readAssignment (localReader enc ends outputs false) a) = true := by
  obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp hg with base | copy
  · obtain ⟨v,_,live⟩ := List.mem_flatMap.mp base
    refine ⟨v,fun a law => ?_⟩
    have model := reads_gate apart v (charge v) false a law ((vertex_sublist enc ends charge root v).subset live)
    exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation _ g).mpr model) r inside
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp copy
    refine ⟨root,fun a law => ?_⟩
    let read := readAssignment (localReader enc ends outputs false) a
    have copy := (copy_exact enc ends root x read (reads_initial apart ends root false a)).mpr (by
      change readAssignment (localReader enc ends outputs false) a x =
        readAssignment (localReader enc ends outputs false) a (terminal enc ends root)
      rw [reads_output enc ends outputs false a hx,reads_terminal apart ends root false a]
      exact (law.trans atRoot).symm)
    exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation _ _).mpr copy) r inside

theorem conditioned_refutation_lower {enc : Name V E ↪ Nat} {ends : E → Sym2 V} {charge : V → Bool}
    {root : V} {outputs picked : List Nat} {scale degree fanIn width : Nat} (apart : Apart enc outputs)
    (atRoot : charge root = false) (listed : picked ⊆ outputs) (connected : (Multigraph.toSimpleGraph ends).Connected)
    (expand : ScaledExpansion (Multigraph.edgeCut ends) scale)
    (positive : 1 ≤ degree) (degrees : ∀ v, (Multigraph.incidence ends v).card ≤ degree)
    {p : Fact Nat} (proof : Derivation
      (ClauseInputs ((picked.map fun out => [(out,false)]) ++ (body enc ends charge root outputs).map List.dedup)) fanIn width p)
    (refutes : ∀ a, ¬p.holds a) : Fintype.card V ≤ (fanIn+1)*max 1 (scale*(width*degree)) := by
  let reader := localReader enc ends outputs false
  have readerSize (x : Nat) : (reader x).scope.card ≤ degree := by
    by_cases h : x ∈ outputs
    · simp [reader,localReader,h]
    · simpa [reader,localReader,h] using
        readback_width enc (incident ends) positive (by simpa [incident] using degrees) x
  have original (p : Fact Nat)
      (used : ClauseInputs ((picked.map fun out => [(out,false)]) ++ (body enc ends charge root outputs).map List.dedup) p) :
      ∃ v, Implies (parityLaw ends charge) {v} (pull reader p) := by
    obtain ⟨r,hr,rfl⟩ := used
    rcases List.mem_append.mp hr with units | rest
    · obtain ⟨out,live,rfl⟩ := List.mem_map.mp units
      refine ⟨root,fun a _ => ?_⟩
      apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨(out,false),List.mem_cons_self,reads_output enc ends outputs false a (listed live)⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
      obtain ⟨v,reason⟩ := low_origin apart atRoot hq
      refine ⟨v,fun a model => ?_⟩
      obtain ⟨l,hl,valid⟩ := (Clause.eval_eq_true_iff ..).mp (reason a (model v (mem_singleton_self _)))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr hl,valid⟩
  exact refutation_budget (parity_repair ends charge) expand readerSize original
    (fun _ hs => Tseitin.exists_forall_mem_parityOn_incidence_eq connected charge hs) proof refutes

end SharedTerminal

namespace VertexCircuit

variable [DecidableEq V] [Fintype E]

open SharedTerminal (terminal)

def edgeValues (enc : Name V E ↪ Nat) (a : Nat → Bool) : E → Bool := a ∘ edge enc

def read (enc : Name V E ↪ Nat) (ends : E → Sym2 V) : Nat → Read E := readback enc (incident ends)

def gates (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (v : V) (last : Option Bool) : List Gate :=
  match last with
  | none => SharedTerminal.openBlock enc v (incident ends v)
  | some b => block enc v (incident ends v) b

omit [DecidableEq E] in
theorem count_gates (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (v : V) (last : Option Bool) :
    (gates enc ends v last).length ≤ (Multigraph.incidence ends v).card+2 := by
  cases last with
  | none => simp [gates,SharedTerminal.openBlock,incident]
  | some b => simp [gates,block,incident]

theorem read_terminal (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (v : V) (a : E → Bool) :
    readAssignment (read enc ends) a (terminal enc ends v) = parityOn (Multigraph.incidence ends v) a :=
  (reads_prefix enc (incident ends) a v _).trans (incident_parity ends v a)

omit [DecidableEq E] in
theorem project (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (v : V) (last : Option Bool) (a : Nat → Bool)
    (model : ∀ g ∈ gates enc ends v last, (equation g).Holds a) :
    parityOn (Multigraph.incidence ends v) (edgeValues enc a) = a (terminal enc ends v) ∧
      (∀ b, last = some b → a (terminal enc ends v) = b) := by
  cases last with
  | none =>
    constructor
    · rw [← incident_parity]
      apply block_projects enc v _ _ a
      intro e he
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
      simp only [block,List.mem_cons] at hg
      rcases hg with rfl | rfl | rest
      · exact model _ (by simp [gates,SharedTerminal.openBlock])
      · exact (pin_exact ..).mpr rfl
      · exact model _ (by simp [gates,SharedTerminal.openBlock,rest])
    · simp
  | some b =>
    have final : a (terminal enc ends v) = b :=
      (pin_exact ..).mp (model _ (by simp [gates,block]))
    have parity : parityOn (Multigraph.incidence ends v) (edgeValues enc a) = b := by
      rw [← incident_parity]
      apply block_projects enc v _ _ a
      intro e he
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
      exact model g hg
    exact ⟨parity.trans final.symm,fun _ eq => Option.some.inj eq ▸ final⟩

theorem lift (enc : Name V E ↪ Nat) (ends : E → Sym2 V) (v : V) (last : Option Bool)
    (a : E → Bool) (pinned : ∀ b, last = some b → parityOn (Multigraph.incidence ends v) a = b)
    {g : Gate} (used : g ∈ gates enc ends v last) : (equation g).Holds (readAssignment (read enc ends) a) := by
  cases last with
  | none =>
    let b := prefixSum a (incident ends v) (incident ends v).length
    have source : g ∈ block enc v (incident ends v) b := (SharedTerminal.open_sublist enc v _ b).subset used
    exact block_readback enc (incident ends) v b a rfl _ (List.mem_map_of_mem source)
  | some b =>
    have agree := (incident_parity ends v a).trans (pinned b rfl)
    exact block_readback enc (incident ends) v b a agree _ (List.mem_map_of_mem used)

end VertexCircuit

end

end CanonicalResidual.AffineExpanderChain
