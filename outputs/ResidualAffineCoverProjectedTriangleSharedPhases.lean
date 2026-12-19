import ResidualAffineCoverProjectedTriangleBarrier
import ResidualAffineCoverProjectedSourceNative
import ResidualScopeGuardStarTriangleFreePadding
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedPhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open DistinctSupports (support support_triple)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape singleton_cap)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
  (support_relabel)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

abbrev Phase := Fin 16
abbrev Color := Fin 4
abbrev Local := Fin 13
abbrev Edge := Color × Literal Local × Literal Local

-- Each color is an induced matching in the two cycles joined by a two-edge path.
def edges : List Edge :=
  [(0,(0,true),(1,true)),
   (3,(1,false),(2,true)),
   (1,(2,false),(3,true)),
   (0,(3,false),(4,true)),
   (3,(4,false),(5,true)),
   (1,(5,false),(0,true)),
   (0,(6,false),(7,true)),
   (2,(7,false),(8,true)),
   (1,(8,false),(9,true)),
   (0,(9,false),(10,true)),
   (2,(10,false),(11,true)),
   (1,(11,false),(6,false)),
   (2,(0,false),(12,true)),
   (3,(12,false),(6,true))]

def bit (p : Phase) (c : Color) : Bool := p.val.testBit c.val

def localName (p : Phase) (v : Local) : Nat := 4 + 13 * p.val + v.val

def localRow (e : Edge) : Clause Local := [e.2.1,e.2.2]

def row (p : Phase) (e : Edge) : Clause Nat :=
  [(e.1.val,!bit p e.1),(localName p e.2.1.1,e.2.1.2),(localName p e.2.2.1,e.2.2.2)]

def block (p : Phase) : CNF Nat := edges.map (row p)

def family (ps : List Phase) : CNF Nat := ps.flatMap block

private theorem family_mem {ps : List Phase} {r : Clause Nat} :
    r ∈ family ps ↔ ∃ p ∈ ps, ∃ e ∈ edges, r = row p e := by
  simp only [family,block,List.mem_flatMap,List.mem_map,eq_comm]

private theorem row_model (a : Nat → Bool) (p : Phase) (e : Edge) :
    (row p e).eval a = ((a e.1.val == !bit p e.1) || (localRow e).eval (a ∘ localName p)) := rfl

private theorem phase_exists (a : Nat → Bool) : ∃ p : Phase, ∀ c : Color, a c.val = bit p c := by
  have h : ∀ u v w z : Bool, ∃ p : Phase,
      u = bit p 0 ∧ v = bit p 1 ∧ w = bit p 2 ∧ z = bit p 3 := by decide +kernel
  obtain ⟨p,h0,h1,h2,h3⟩ := h (a 0) (a 1) (a 2) (a 3)
  exact ⟨p,fun c => by fin_cases c <;> assumption⟩

private theorem bit_injective {p q : Phase} (same : ∀ c : Color, bit p c = bit q c) : p = q := by
  have h : ∀ p q : Phase, (∀ c : Color, bit p c = bit q c) → p = q := by decide +kernel
  exact h p q same

private theorem core_unsat (a : Local → Bool) (holds : ∀ e ∈ edges, (localRow e).eval a = true) : False := by
  have edge0 := holds ((0,(0,true),(1,true)) : Edge) (by decide)
  have edge1 := holds ((3,(1,false),(2,true)) : Edge) (by decide)
  have edge2 := holds ((1,(2,false),(3,true)) : Edge) (by decide)
  have edge3 := holds ((0,(3,false),(4,true)) : Edge) (by decide)
  have edge4 := holds ((3,(4,false),(5,true)) : Edge) (by decide)
  have edge5 := holds ((1,(5,false),(0,true)) : Edge) (by decide)
  have edge6 := holds ((0,(6,false),(7,true)) : Edge) (by decide)
  have edge7 := holds ((2,(7,false),(8,true)) : Edge) (by decide)
  have edge8 := holds ((1,(8,false),(9,true)) : Edge) (by decide)
  have edge9 := holds ((0,(9,false),(10,true)) : Edge) (by decide)
  have edge10 := holds ((2,(10,false),(11,true)) : Edge) (by decide)
  have edge11 := holds ((1,(11,false),(6,false)) : Edge) (by decide)
  have edge12 := holds ((2,(0,false),(12,true)) : Edge) (by decide)
  have edge13 := holds ((3,(12,false),(6,true)) : Edge) (by decide)
  simp only [localRow,Clause.eval,List.any_cons,List.any_nil,Bool.or_false,Literal.eval] at *
  cases x : a 0
  · have u1 : a 1 = true := by simpa [x] using edge0
    have u2 : a 2 = true := by simpa [u1] using edge1
    have u3 : a 3 = true := by simpa [u2] using edge2
    have u4 : a 4 = true := by simpa [u3] using edge3
    have u5 : a 5 = true := by simpa [u4] using edge4
    simp [u5,x] at edge5
  · have y : a 12 = true := by simpa [x] using edge12
    have z : a 6 = true := by simpa [y] using edge13
    have v1 : a 7 = true := by simpa [z] using edge6
    have v2 : a 8 = true := by simpa [v1] using edge7
    have v3 : a 9 = true := by simpa [v2] using edge8
    have v4 : a 10 = true := by simpa [v3] using edge9
    have v5 : a 11 = true := by simpa [v4] using edge10
    simp [v5,z] at edge11

private def skipColor (c : Color) (v : Local) : Bool :=
  ([0,6,1,2] : List Nat)[c.val]!.testBit v.val

private theorem skip_color_correct :
    ∀ c : Color, ∀ e ∈ edges, e.1 ≠ c → (localRow e).eval (skipColor c) = true := by
  decide +kernel

private theorem localName_inj {p q : Phase} {u v : Local} (same : localName p u = localName q v) :
    p = q ∧ u = v := by
  have hu := u.isLt
  have hv := v.isLt
  dsimp [localName] at same
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem family_sat_iff (ps : List Phase) : (family ps).Satisfiable ↔ ∃ p : Phase, p ∉ ps := by
  classical
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨p,phase⟩ := phase_exists a
    refine ⟨p,fun present => core_unsat (a ∘ localName p) ?_⟩
    intro e he
    have holds := List.all_eq_true.mp model (row p e) (family_mem.mpr ⟨p,present,e,he,rfl⟩)
    rw [row_model,phase,Bool.beq_not_self,Bool.false_or] at holds
    exact holds
  · rintro ⟨q,missing⟩
    have different (p : Phase) (other : p ≠ q) : ∃ c : Color, bit p c ≠ bit q c := by
      by_contra no
      exact other (bit_injective (by simpa only [not_exists,not_not] using no))
    let cut (p : Phase) : Color := if h : p ≠ q then Classical.choose (different p h) else 0
    have changeBit (p : Phase) (other : p ≠ q) : bit p (cut p) ≠ bit q (cut p) := by
      simpa only [cut,dite_eq_left other] using Classical.choose_spec (different p other)
    let a (v : Nat) : Bool :=
      if h : v < 4 then bit q ⟨v,h⟩
      else skipColor (cut ⟨((v-4) / 13) % 16,Nat.mod_lt _ (by decide)⟩)
        ⟨(v-4) % 13,Nat.mod_lt _ (by decide)⟩
    have anchor (c : Color) : a c.val = bit q c := dite_eq_left c.isLt
    have localValue (p : Phase) (v : Local) : a (localName p v) = skipColor (cut p) v := by
      have lo : ¬localName p v < 4 := by unfold localName; omega
      have idx : (localName p v - 4) / 13 % 16 = p.val := by
        have hv := v.isLt
        have hp := p.isLt
        dsimp [localName]
        omega
      have var : (localName p v - 4) % 13 = v.val := by
        have hv := v.isLt
        dsimp [localName]
        omega
      simp only [a,dite_eq_right lo]
      rw [show (⟨_,_⟩ : Phase) = p from Fin.ext idx,show (⟨_,_⟩ : Local) = v from Fin.ext var]
    refine ⟨a,List.all_eq_true.mpr ?_⟩
    intro r listed
    obtain ⟨p,hp,e,he,rfl⟩ := family_mem.mp listed
    have other : p ≠ q := fun eq => missing (eq ▸ hp)
    have localEq : a ∘ localName p = skipColor (cut p) := funext (localValue p)
    rw [row_model,anchor,localEq]
    by_cases color : e.1 = cut p
    · have sign := changeBit p other
      rw [color]
      cases left : bit p (cut p) <;> cases right : bit q (cut p) <;> simp_all
    · simp [skip_color_correct (cut p) e he color]


private theorem row_gate {p : Phase} {e : Edge} {x : Nat}
    (used : x ∈ support (row p e)) :
    x = e.1.val ∨ ∃ v : Local, x = localName p v := by
  simp only [row,support_triple,Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with h | h | h
  · exact .inl h
  · exact .inr ⟨e.2.1.1,h⟩
  · exact .inr ⟨e.2.2.1,h⟩

private theorem crossing {p q : Phase} {e d : Edge} (different : p ≠ q)
    {x : Nat} (shared : x ∈ support (row p e) ∩ support (row q d)) : x = e.1.val := by
  obtain ⟨left,right⟩ := Finset.mem_inter.mp shared
  rcases row_gate left with gate | ⟨u,here⟩
  · exact gate
  rcases row_gate right with gate | ⟨v,there⟩
  · have low := d.1.isLt
    simp only [localName] at here
    omega
  · exact (different (localName_inj (here.symm.trans there)).1).elim

private def rename (p : Phase) (v : Nat) : Nat := if v < 4 then v else v + 13 * p.val

private theorem rename_inj (p : Phase) : Function.Injective (rename p) := by
  intro u v same
  unfold rename at same
  split at same <;> split at same <;> omega

private def sign (p : Phase) (l : Literal Nat) : Literal Nat :=
  (l.1,if h : l.1 < 4 then !bit p ⟨l.1,h⟩ else l.2)

private theorem sign_support (p : Phase) (r : Clause Nat) : support (r.map (sign p)) = support r := by
  simp only [DistinctSupports.support,List.map_map]
  rfl

private theorem signs_shape {f : CNF Nat} (p : Phase) (shape : Shape f) :
    Shape (f.map (List.map (sign p))) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    simpa only [List.length_map,sign_support] using shape.1.1 old ho
  · intro r hr s hs diff
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    obtain ⟨other,hp,rfl⟩ := List.mem_map.mp hs
    simpa only [sign_support] using
      shape.1.2 old ho other hp (fun eq => diff (congrArg (List.map (sign p)) eq))
  · intro r hr s hs t ht rs st tr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    simp only [sign_support]
    exact shape.2 a ha b hb c hc
      (fun eq => rs (congrArg (List.map (sign p)) eq))
      (fun eq => st (congrArg (List.map (sign p)) eq))
      (fun eq => tr (congrArg (List.map (sign p)) eq))

private theorem row_from_zero (p : Phase) (e : Edge) :
    ((row 0 e).relabel (rename p)).map (sign p) = row p e := by
  have gate := e.1.isLt
  have r (v : Local) : ¬localName 0 v < 4 := by unfold localName; omega
  have h (v : Local) : localName 0 v + 13 * p.val = localName p v := by
    unfold localName
    have p0 : (0 : Phase).val = 0 := rfl
    omega
  have low (v : Local) : ¬localName p v < 4 := by unfold localName; omega
  simp only [row,Clause.relabel,List.map_cons,List.map_nil]
  simp [rename,sign,gate,r,h,low]

private theorem zero_shape : Shape (block 0) := by
  unfold Shape HornPair.LinearThree NoTriangle
  decide +kernel

theorem block_shape (p : Phase) : Shape (block p) := by
  have base := signs_shape p (zero_shape.relabel (rename_inj p))
  change Shape (((edges.map (row 0)).map (Clause.relabel (rename p))).map (List.map (sign p))) at base
  simpa only [List.map_map,Function.comp_def,row_from_zero,block] using base

private theorem in_block {e : Edge} (he : e ∈ edges) (p : Phase) : row p e ∈ block p :=
  List.mem_map.mpr ⟨e,he,rfl⟩

theorem family_shape (ps : List Phase) : Shape (family ps) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨p,_,e,he,rfl⟩ := family_mem.mp hr
    exact (block_shape p).1.1 _ (in_block he p)
  · intro r hr s hs diff
    obtain ⟨p,_,e,he,rfl⟩ := family_mem.mp hr
    obtain ⟨q,_,d,hd,rfl⟩ := family_mem.mp hs
    by_cases same : p = q
    · subst q
      exact (block_shape p).1.2 _ (in_block he p) _ (in_block hd p) diff
    · exact singleton_cap e.1.val (fun _ both => crossing same both)
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    obtain ⟨p,_,e,he,rfl⟩ := family_mem.mp hr
    obtain ⟨q,_,d,hd,rfl⟩ := family_mem.mp hs
    obtain ⟨w,_,g,hg,rfl⟩ := family_mem.mp ht
    have reverse {a b : Clause Nat} {v : Nat} (h : v ∈ support a ∩ support b) :
        v ∈ support b ∩ support a := by rwa [Finset.inter_comm]
    by_cases pq : p = q
    · subst q
      by_cases pw : p = w
      · subst w
        exact (block_shape p).2 _ (in_block he p) _ (in_block hd p) _ (in_block hg p)
          rs st tr _ hx _ hy _ hz
      · exact .inr (.inl ((crossing (Ne.symm pw) (reverse hy)).trans
          (crossing (Ne.symm pw) hz).symm))
    · by_cases qw : q = w
      · subst w
        exact .inr (.inr ((crossing pq (reverse hz)).trans (crossing pq hx).symm))
      · exact .inl ((crossing (Ne.symm pq) (reverse hx)).trans (crossing qw hy).symm)



def gates : SourceBackdoor.Names := [0,1,2,3]

theorem family_cover (ps : List Phase) : SourceBackdoor.Cover (SourceBackdoor.supports (family ps)) gates := by
  intro s used
  obtain ⟨r,hr,_,rfl⟩ := SourceBackdoor.supports_mem.mp used
  obtain ⟨p,_,e,_,rfl⟩ := family_mem.mp hr
  refine ⟨e.1.val,by simp [row],?_⟩
  have small := e.1.isLt
  simp [gates]
  omega

private def disjointEdge (c : Color) : Edge :=
  ([(0,(0,true),(1,true)),(1,(2,false),(3,true)),(2,(7,false),(8,true)),
    (3,(4,false),(5,true))] : List Edge)[c.val]!

private theorem disjoint_edge_mem : ∀ c : Color, disjointEdge c ∈ edges := by
  decide +kernel

private theorem disjoint_gate_rows (p : Phase) {c d : Color} (different : c ≠ d) :
    Disjoint (support (row p (disjointEdge c))) (support (row p (disjointEdge d))) := by
  have base : ∀ a b : Color, a ≠ b →
      Disjoint (support (row 0 (disjointEdge a))) (support (row 0 (disjointEdge b))) := by
    decide +kernel
  rw [← row_from_zero p (disjointEdge c),← row_from_zero p (disjointEdge d),
    sign_support,sign_support,support_relabel,support_relabel]
  exact (Finset.disjoint_image (rename_inj p)).mpr (base c d different)

theorem family_min_cover {ps : List Phase} {p : Phase} (present : p ∈ ps)
    {xs : SourceBackdoor.Names} (covers : SourceBackdoor.Cover (SourceBackdoor.supports (family ps)) xs) :
    4 ≤ xs.length := by
  classical
  have hit (c : Color) : ∃ v ∈ support (row p (disjointEdge c)), v ∈ xs := by
    have used : row p (disjointEdge c) ∈ family ps :=
      family_mem.mpr ⟨p,present,disjointEdge c,disjoint_edge_mem c,rfl⟩
    obtain ⟨v,located,inXs⟩ := covers _ (SourceBackdoor.supports_mem.mpr ⟨_,used,rfl,rfl⟩)
    exact ⟨v,List.mem_toFinset.mpr located,inXs⟩
  let pick (c : Color) : Nat := Classical.choose (hit c)
  have unique : Function.Injective pick := by
    intro a b equal
    by_contra different
    have left := (Classical.choose_spec (hit a)).1
    have right := (Classical.choose_spec (hit b)).1
    change pick a ∈ support (row p (disjointEdge a)) at left
    change pick b ∈ support (row p (disjointEdge b)) at right
    rw [← equal] at right
    exact (Finset.disjoint_left.mp (disjoint_gate_rows p different)) left right
  have small : Finset.univ.image pick ⊆ xs.toFinset := by
    intro v seen
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp seen
    exact List.mem_toFinset.mpr (Classical.choose_spec (hit c)).2
  have card := Finset.card_le_card small
  rw [Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_fin] at card
  exact card.trans (List.toFinset_card_le _)

theorem family_length (ps : List Phase) : (family ps).length = 14 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (block p ++ family ps).length = 14 * (p :: ps).length
    rw [List.length_append,ih]
    have size : (block p).length = 14 := rfl
    rw [size,List.length_cons]
    omega

def run (f : CNF Nat) : Option Bool :=
  (SourceBackdoor.attempt f).orElse (fun _ => ProjectedSource.runCNF f)

theorem run_exact {f : CNF Nat} {b : Bool} (got : run f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : SourceBackdoor.attempt f with
  | none => exact ProjectedSource.runCNF_exact (by simpa [run,first] using got)
  | some bit =>
    have eq : bit = b := by simpa [run,first] using got
    subst b
    exact SourceBackdoor.attempt_exact first

theorem run_preserves {f : CNF Nat} {b : Bool} (old : ProjectedSource.runCNF f = some b) :
    run f = some b := by
  cases first : SourceBackdoor.attempt f with
  | none => simp [run,first,old]
  | some bit =>
    have eq : bit = b := Bool.eq_iff_iff.mpr
      ((SourceBackdoor.attempt_exact first).trans (ProjectedSource.runCNF_exact old).symm)
    simp [run,first,eq]

theorem run_poly : ComputableInPolyTime run encCNF (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly SourceBackdoor.attempt_poly ProjectedSource.runCNF_poly

theorem run_family {ps : List Phase} (room : 2 ≤ ps.length) (b : Bool) :
    run (family ps) = some b ↔ (b = true ↔ ∃ p : Phase, p ∉ ps) := by
  constructor
  · intro got
    exact (run_exact got).trans (family_sat_iff ps)
  · intro correct
    have narrow : ∀ r ∈ family ps,r.length ≤ 3 := fun r hr => ((family_shape ps).1.1 r hr).1.le
    have fits : gates.length ≤ SourceBackdoor.budget (family ps) := by
      change 4 ≤ Nat.log 2 ((family ps).length + 1)
      rw [family_length]
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num; omega)
    obtain ⟨found,hit⟩ := SourceBackdoor.attempt_total narrow ⟨gates,family_cover ps,fits⟩
    have eq : found = b := Bool.eq_iff_iff.mpr
      (((SourceBackdoor.attempt_exact hit).trans (family_sat_iff ps)).trans correct.symm)
    simp [run,hit,eq]

def allPhases : List Phase := List.finRange 16

theorem allPhases_size : (family allPhases).length = 224 := by rw [family_length]; rfl

theorem allPhases_unsat : ¬ (family allPhases).Satisfiable := by
  intro sat
  obtain ⟨p,missing⟩ := (family_sat_iff allPhases).mp sat
  exact missing (by simp [allPhases])

theorem projected_abstains : ProjectedSource.runCNF (family allPhases) = none :=
  triangle_free_unsat_abstains (family_shape _).1 (family_shape _).2 allPhases_unsat

theorem run_refutes : run (family allPhases) = some false := by
  apply (run_family (by decide) false).mpr
  simp [allPhases]

theorem omit_any_phase (p : Phase) : run (family (allPhases.filter (· != p))) = some true := by
  have roomy : 2 ≤ (allPhases.filter (· != p)).length := by fin_cases p <;> decide +kernel
  apply (run_family roomy true).mpr
  simp only [true_iff]
  exact ⟨p,by simp⟩


end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedPhases
