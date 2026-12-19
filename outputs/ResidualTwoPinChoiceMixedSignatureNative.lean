import ResidualTwoPinChoiceMixedSignature
import SupportBlindNative
import PvsNPNativeBridge

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.MixedSignature

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

abbrev Query := Literal Nat × Literal Nat
abbrev SelectorNames := (Nat × Nat) × ((Nat × Nat) × (Nat × Nat))

def selectors (name : Position → Nat) : SelectorNames :=
  ((name (0,.left),name (0,.right)),(name (1,.left),name (1,.right)),(name (2,.left),name (2,.right)))

def missing (names : SelectorNames) : List Query :=
  let main := names.1
  let x := names.2.1
  let y := names.2.2
  [((main.1,true),(main.2,true)),((x.1,false),(y.1,false)),((x.1,false),(y.2,false)),
    ((x.2,false),(y.1,false)),((x.2,false),(y.2,false))]

def containsPin (q : Query) (l : Literal Nat) : Bool := q.1 == l || q.2 == l

def hits (q t : Query) : Bool := containsPin q t.1 && containsPin q t.2

def consistent (q : Query) : Bool := !(q.1.1 == q.2.1) || q.1.2 == q.2.2

def answer (p : (Bool × SelectorNames) × Query) : Bool :=
  consistent p.2 && (p.1.1 || !((missing p.1.2).any (hits p.2)))

private theorem pinned_exact (a : Nat → Bool) (u v n : Nat) (b : Bool) :
    containsPin ((u,a u),(v,a v)) (n,b) = true ↔ Pinned a u v n b := by
  simp only [containsPin,Pinned,Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨.inl rfl,h⟩
    · exact ⟨.inr rfl,h⟩
  · rintro ⟨rfl | rfl,h⟩
    · exact .inl ⟨rfl,h⟩
    · exact .inr ⟨rfl,h⟩

theorem missing_exact (name : Position → Nat) (a : Nat → Bool) (u v : Nat) :
    ((missing (selectors name)).any (hits ((u,a u),(v,a v)))) = true ↔ Excluded name a u v := by
  simp only [missing,selectors,List.any_cons,List.any_nil,hits,Bool.or_false,Bool.or_eq_true,
    Bool.and_eq_true,pinned_exact,Excluded]
  tauto

theorem answer_exact {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    {name : Position → Nat} (inj : Function.Injective name)
    (perm : g.Perm ((Copies.network (mixed f)).relabel name))
    {b : Bool} (decides : b = true ↔ f.Satisfiable) (a : Nat → Bool) (u v : Nat) :
    answer ((b,selectors name),((u,a u),(v,a v))) = true ↔ ExtendsAt g a u v := by
  have agree : consistent ((u,a u),(v,a v)) = true := by
    by_cases same : u = v
    · subst v
      simp [consistent]
    · simp [consistent,same]
  rw [pair_signature shape inj perm]
  simp only [answer,agree,Bool.true_and,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,missing_exact,decides]

theorem answer_exact_query {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    {name : Position → Nat} (inj : Function.Injective name)
    (perm : g.Perm ((Copies.network (mixed f)).relabel name))
    {b : Bool} (decides : b = true ↔ f.Satisfiable) (q : Query) :
    answer ((b,selectors name),q) = true ↔
      ∃ a : Nat → Bool, g.eval a = true ∧ a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2 := by
  obtain ⟨⟨u,x⟩,⟨v,y⟩⟩ := q
  by_cases same : u = v
  · subst v
    by_cases agree : x = y
    · subst y
      exact answer_exact shape inj perm decides (fun _ => x) u u
    · have impossible : ¬ ∃ a : Nat → Bool, g.eval a = true ∧ a u = x ∧ a u = y := by
        rintro ⟨_,_,left,right⟩
        exact agree (left.symm.trans right)
      simp [answer,consistent,agree,impossible]
  · let a (n : Nat) := if n = u then x else y
    have ax : a u = x := ite_eq_left rfl
    have ay : a v = y := ite_eq_right (Ne.symm same)
    simpa only [ExtendsAt,ax,ay] using answer_exact shape inj perm decides a u v

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev M := encPair N N
private abbrev Names := encPair M (encPair M M)
private abbrev L := encPair N B
private abbrev Q := encPair L L
private abbrev In := encPair (encPair B Names) Q

theorem missing_poly : ComputableInPolyTime missing Names (encList Q) := by
  let a := fst M (encPair M M)
  let b := (snd M (encPair M M)).fst'
  let c := (snd M (encPair M M)).snd'
  have entry {l r : SelectorNames → Nat} (hl : ComputableInPolyTime l Names N)
      (hr : ComputableInPolyTime r Names N) (sign : Bool) :
      ComputableInPolyTime (fun n => ((l n,sign),(r n,sign))) Names Q :=
    (hl.prod (const sign)).prod (hr.prod (const sign))
  exact cons' (entry a.fst' a.snd' true) (cons' (entry b.fst' c.fst' false)
    (cons' (entry b.fst' c.snd' false) (cons' (entry b.snd' c.fst' false)
      (cons' (entry b.snd' c.snd' false) (const [])))))

theorem answer_poly : ComputableInPolyTime answer In B := by
  have contains : ComputableInPolyTime (fun p : Query × Literal Nat => containsPin p.1 p.2)
      (encPair Q L) B :=
    bool_or' (beq (fst Q L).fst' (snd Q L)) (beq (fst Q L).snd' (snd Q L))
  have same : ComputableInPolyTime (fun p : ((Bool × SelectorNames) × Query) × Query =>
      hits p.1.2 p.2) (encPair In Q) B := by
    let q := (fst In Q).snd'
    let t := snd In Q
    exact bool_and' (contains.comp (q.prod t.fst')) (contains.comp (q.prod t.snd'))
  have rejects := anyWithInput (list := fun p : (Bool × SelectorNames) × Query => missing p.1.2)
    (test := fun p t => hits p.2 t)
    (missing_poly.comp (fst (encPair B Names) Q).snd') same
  let first := (snd (encPair B Names) Q).fst'
  let second := (snd (encPair B Names) Q).snd'
  have agrees : ComputableInPolyTime (fun p : (Bool × SelectorNames) × Query => consistent p.2) In B :=
    bool_or' (bool_not.comp (beq first.fst' second.fst')) (beq first.snd' second.snd')
  exact bool_and' agrees (bool_or' (fst (encPair B Names) Q).fst' (bool_not.comp rejects))

theorem image_poly : ComputableInPolyTime image C C :=
  compile_poly.comp ((id' (encIn := C)).prod (const ([],[])))

theorem image_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (image f).IsExactThreeDistinct := by
  intro r used
  apply encoded_exact_three shape r
  rw [← assemble_eq,assemble]
  have one : r ∈ switches.relabel visit ++ numberedCopy 0 f := by
    simpa [image,Copies.compile,mixed,numberedCopy] using used
  exact (List.mem_append.mp one).elim (List.mem_append_left _)
    (fun row => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ row)))

def planted (n : Nat) : Bool := n == 1 || n == 4

theorem planted_model (f : CNF Nat) : (image f).eval planted = true := by
  rw [image,compile_exact,CNF.eval_relabel,network_exact]
  refine ⟨⟨1,rfl,rfl⟩,?_⟩
  intro i
  fin_cases i
  · have off (s : Slot) : planted (visit (0,s)) = false := by
      change ((3 * code s == 1) || (3 * code s == 4)) = false
      have miss1 : 3 * code s ≠ 1 := by omega
      have miss4 : 3 * code s ≠ 4 := by omega
      simp [miss1,miss4]
    have flat : (fun s : Slot => (planted ∘ visit) (0,s)) = (fun _ => false) := funext off
    change (localRows f).eval (fun s : Slot => (planted ∘ visit) (0,s)) = true
    rw [flat]
    apply (localRows_eval f _).mpr
    intro j
    exact (gadget_eval f[j] j false false (fun _ => false) (fun _ => false)
      (fun _ => false)).mpr ⟨rfl,rfl,rfl⟩
  · simp [source,mixed,localRows]
  · simp [source,mixed,localRows]

def reduce (f : CNF Nat) : CNF Nat := image (SupportBlindReduction.reduceThreeSAT f)

private theorem reduced_shape (f : CNF Nat) :
    (SupportBlindReduction.reduceThreeSAT f).IsExactThreeDistinct := by
  intro r used
  obtain ⟨len,count⟩ := (SupportBlindReduction.reduceThreeSAT_shape f).1 r used
  refine ⟨len,?_⟩
  have size : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    rw [List.length_map,len]
    exact count
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp size

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  image_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem reduce_shape (f : CNF Nat) : (reduce f).IsExactThreeDistinct :=
  image_shape (reduced_shape f)

theorem reduce_known_model (f : CNF Nat) : (reduce f).eval planted = true := planted_model _

theorem reduce_pair (f : CNF Nat) :
    ExtendsAt (reduce f) (fun _ => true) 0 3 ↔ f ∈ ThreeSAT := by
  rw [reduce,image_signature (reduced_shape f)]
  have excluded : Excluded visit (fun _ => true) 0 3 := .inl ⟨⟨.inl rfl,rfl⟩,⟨.inr rfl,rfl⟩⟩
  rw [or_iff_left (fun notExcluded => notExcluded excluded)]
  have corr := SupportBlindReduction.reduceThreeSAT_correct f
  exact ⟨fun sat => corr.mpr ⟨SupportBlindReduction.reduceThreeSAT_shape f,sat⟩,
    fun yes => (corr.mp yes).2⟩

abbrev KnownModel := {g : CNF Nat // g.IsExactThreeDistinct ∧ g.eval planted = true}

def encKnown : KnownModel ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def MainPin : Set KnownModel := {g | ExtendsAt g.1 (fun _ => true) 0 3}

def addPins (g : CNF Nat) : CNF Nat := [(0,true)] :: [(3,true)] :: g

theorem addPins_exact {g : CNF Nat} (shape : g.IsExactThreeDistinct) :
    addPins g ∈ ThreeSAT ↔ ExtendsAt g (fun _ => true) 0 3 := by
  have width : ∀ r ∈ addPins g,r.length ≤ 3 := by
    intro r hr
    simp only [addPins,List.mem_cons] at hr
    rcases hr with rfl | rfl | used
    · decide
    · decide
    · exact (shape _ used).1.le
  change ((∀ r ∈ addPins g,r.length ≤ 3) ∧ (addPins g).Satisfiable) ↔ _
  rw [and_iff_right width]
  simp only [CNF.Satisfiable,ExtendsAt,addPins,CNF.eval_cons,Clause.eval_cons,
    Clause.eval_nil,Bool.or_false,Bool.and_eq_true,Literal.eval,beq_iff_eq]
  exact exists_congr fun _ => ⟨fun ⟨p,q,fit⟩ => ⟨fit,p,q⟩,fun ⟨fit,p,q⟩ => ⟨p,q,fit⟩⟩

theorem addPins_poly : ComputableInPolyTime addPins C C :=
  cons' (const [(0,true)]) (cons' (const [(3,true)]) id')

theorem main_pin_npComplete : NPComplete encKnown MainPin := by
  let front (f : CNF Nat) : KnownModel := ⟨reduce f,reduce_shape f,reduce_known_model f⟩
  have push : PolyTimeReducible C encKnown ThreeSAT MainPin :=
    ⟨front,reduce_poly.of_enc_eq (fun _ => rfl),fun f => (reduce_pair f).symm⟩
  have query : ComputableInPolyTime (fun g : KnownModel => addPins g.1) encKnown C := by
    obtain ⟨a,b,code⟩ := addPins_poly.exists_degree
    exact (code.restrict _).computableInPolyTime
  have pull : PolyTimeReducible encKnown C MainPin ThreeSAT :=
    ⟨fun g => addPins g.1,query,fun g => (addPins_exact g.2.1).symm⟩
  exact ⟨PolyTimeReducible.mem_NP pull ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans push⟩

theorem P_eq_NP_of_known_model_pair (check : CNF Nat → Bool)
    (time : ComputableInPolyTime check C B)
    (correct : ∀ g : CNF Nat, g.IsExactThreeDistinct → g.eval planted = true →
      (check g = true ↔ ExtendsAt g (fun _ => true) 0 3))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (check ∘ reduce) (time.comp reduce_poly) _ enc
  intro f
  exact (correct (reduce f) (reduce_shape f) (reduce_known_model f)).trans (reduce_pair f)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.MixedSignature
