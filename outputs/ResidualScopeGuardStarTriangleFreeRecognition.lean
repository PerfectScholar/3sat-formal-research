import ResidualScopeGuardStarTriangleFreeNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support)
open Padding (Shape)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N

private def names (r : Clause Nat) : List Nat := (r.map Prod.fst).dedup

private def shared (r s : Clause Nat) : List Nat := (names r).filter (names s).contains

private def meet (r s : Clause Nat) : Option Nat := (shared r s).find? (fun _ => true)

private def pairCheck (r s : Clause Nat) : Bool := (r == s) || decide ((shared r s).length ≤ 1)

private def tripleCheck (r s t : Clause Nat) : Bool :=
  let a := meet r s
  let b := meet s t
  let c := meet t r
  (r == s) || (s == t) || (t == r) ||
    (a == none) || (b == none) || (c == none) || (a == b) || (b == c) || (c == a)

private def linearCheck (f : CNF Nat) : Bool := f.all fun r => f.all (pairCheck r)

private def triangleCheck (f : CNF Nat) : Bool := f.all fun r => f.all fun s => f.all (tripleCheck r s)

def shapeCheck (f : CNF Nat) : Bool :=
  EUThreeSAT.syntaxCheck f && !f.isEmpty && linearCheck f && triangleCheck f

private theorem shared_mem (r s : Clause Nat) (v : Nat) : v ∈ shared r s ↔ v ∈ support r ∩ support s := by
  simp [shared,names,support]

private theorem shared_size (r s : Clause Nat) : (shared r s).length = (support r ∩ support s).card := by
  have same : (shared r s).toFinset = support r ∩ support s := by
    ext v
    simpa only [List.mem_toFinset] using shared_mem r s v
  have nd : (shared r s).Nodup := (List.nodup_dedup _).filter _
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card same)

private theorem meet_exact (r s : Clause Nat) (small : (support r ∩ support s).card ≤ 1) (v : Nat) :
    meet r s = some v ↔ v ∈ support r ∩ support s := by
  rw [← shared_mem]
  have few := (shared_size r s).trans_le small
  unfold meet
  cases eq : shared r s with
  | nil => simp
  | cons u tail =>
    have zero : tail.length = 0 := by simpa [eq] using few
    simp [List.length_eq_zero_iff.mp zero,eq_comm]

private theorem linearCheck_exact (f : CNF Nat) :
    linearCheck f = true ↔ ∀ r ∈ f, ∀ s ∈ f, r ≠ s → (support r ∩ support s).card ≤ 1 := by
  simp only [linearCheck,List.all_eq_true,pairCheck,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,shared_size]
  constructor
  · intro h r hr s hs ne
    exact (h r hr s hs).resolve_left ne
  · intro h r hr s hs
    by_cases eq : r = s
    · exact .inl eq
    · exact .inr (h r hr s hs eq)

private theorem triangleCheck_exact {f : CNF Nat} (thin : linearCheck f = true) :
    triangleCheck f = true ↔ NoTriangle f := by
  have close := (linearCheck_exact f).mp thin
  constructor
  · intro h r hr s hs t ht rs st tr x hx y hy z hz
    have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) s hs) t ht
    have a := (meet_exact r s (close r hr s hs rs) x).mpr hx
    have b := (meet_exact s t (close s hs t ht st) y).mpr hy
    have c := (meet_exact t r (close t ht r hr tr) z).mpr hz
    simpa [tripleCheck,rs,st,tr,a,b,c,Bool.or_eq_true,or_assoc] using check
  · intro h
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    apply List.all_eq_true.mpr
    intro t ht
    by_cases rs : r = s
    · simp [tripleCheck,rs]
    by_cases st : s = t
    · simp [tripleCheck,st]
    by_cases tr : t = r
    · simp [tripleCheck,tr]
    cases a : meet r s <;> cases b : meet s t <;> cases c : meet t r <;>
      simp [tripleCheck,a,b,c,rs,st,tr,Bool.or_eq_true,or_assoc]
    rename_i x y z
    exact h r hr s hs t ht rs st tr
      x ((meet_exact r s (close r hr s hs rs) x).mp a)
      y ((meet_exact s t (close s hs t ht st) y).mp b)
      z ((meet_exact t r (close t ht r hr tr) z).mp c)

private theorem arity_exact (f : CNF Nat) :
    f.IsExactThreeDistinct ↔ ∀ r ∈ f, r.length = 3 ∧ (support r).card = 3 := by
  constructor
  · intro h r hr
    have row := h r hr
    have size := List.toFinset_card_of_nodup row.2
    exact ⟨row.1,by simpa only [support,size,List.length_map] using row.1⟩
  · intro h r hr
    obtain ⟨length,card⟩ := h r hr
    refine ⟨length,?_⟩
    have same : (support r).card = (r.map Prod.fst).length := by rw [card,List.length_map,length]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp same

theorem shapeCheck_exact (f : CNF Nat) : shapeCheck f = true ↔ Shape f ∧ f ≠ [] := by
  have live : f.isEmpty = false ↔ f ≠ [] := by cases f <;> simp
  simp only [shapeCheck,Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff,Bool.not_eq_true',live]
  constructor
  · rintro ⟨⟨⟨arity,nonempty⟩,thin⟩,noThree⟩
    exact ⟨⟨⟨(arity_exact f).mp arity,(linearCheck_exact f).mp thin⟩,(triangleCheck_exact thin).mp noThree⟩,nonempty⟩
  · rintro ⟨⟨⟨arity,thin⟩,noThree⟩,nonempty⟩
    have yes := (linearCheck_exact f).mpr thin
    exact ⟨⟨⟨(arity_exact f).mpr arity,nonempty⟩,yes⟩,(triangleCheck_exact yes).mpr noThree⟩

private theorem names_poly : ComputableInPolyTime names R V :=
  (AutarkyProfile.dedup_poly N).comp (map (fst N B))

private theorem shared_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => shared p.1 p.2)
    (encPair R R) V := by
  have left := names_poly.comp (fst R R)
  have right := names_poly.comp (snd R R)
  exact (filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v)
    (fst V V) (contains (fst (encPair V V) N).snd' (snd (encPair V V) N))).comp (left.prod right)

private theorem meet_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => meet p.1 p.2)
    (encPair R R) (encOption N) :=
  findWithInput (test := fun (_ : Clause Nat × Clause Nat) (_ : Nat) => true) shared_poly (const true)

private theorem pairCheck_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => pairCheck p.1 p.2)
    (encPair R R) B := by
  have bound : ComputableInPolyTime (fun l : List Nat => decide (l.length ≤ 1)) V B := by fun_prop
  exact bool_or' (beq (fst R R) (snd R R)) (bound.comp shared_poly)

private theorem tripleCheck_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat × Clause Nat => tripleCheck p.1 p.2.1 p.2.2)
    (encPair R (encPair R R)) B := by
  let r := fst R (encPair R R)
  let s := (snd R (encPair R R)).fst'
  let t := (snd R (encPair R R)).snd'
  have a := meet_poly.comp (r.prod s)
  have b := meet_poly.comp (s.prod t)
  have c := meet_poly.comp (t.prod r)
  exact bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or'
    (beq r s) (beq s t)) (beq t r)) (beq a (const none))) (beq b (const none)))
    (beq c (const none))) (beq a b)) (beq b c)) (beq c a)

private theorem linearCheck_poly : ComputableInPolyTime linearCheck C B := by
  have each := allWithInput (test := fun (p : CNF Nat × Clause Nat) s => pairCheck p.2 s)
    (fst C R) (pairCheck_poly.comp ((fst (encPair C R) R).snd'.prod (snd (encPair C R) R)))
  exact allWithInput id' each

private theorem triangleCheck_poly : ComputableInPolyTime triangleCheck C B := by
  let p := fst (encPair (encPair C R) R) R
  let t := snd (encPair (encPair C R) R) R
  have r := p.fst'.snd'
  have s := p.snd'
  have tail := allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) t => tripleCheck p.1.2 p.2 t)
    (fst (encPair C R) R).fst' (tripleCheck_poly.comp (r.prod (s.prod t)))
  have row := allWithInput (test := fun (p : CNF Nat × Clause Nat) s => p.1.all (tripleCheck p.2 s)) (fst C R) tail
  exact allWithInput id' row

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck C B := by
  have empty : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) C B := by fun_prop
  exact bool_and' (bool_and' (bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck
    (bool_not.comp empty)) linearCheck_poly) triangleCheck_poly

theorem shape_npComplete : NPComplete C {f : CNF Nat | (Shape f ∧ f ≠ []) ∧ f.Satisfiable} := by
  refine ⟨?_,shape_npHard⟩
  have upper : PolyTimeReducible C C {f : CNF Nat | (Shape f ∧ f ≠ []) ∧ f.Satisfiable} ThreeSAT := by
    refine ⟨fun f => if shapeCheck f then f else ([[]] : CNF Nat),
      shapeCheck_poly.ite id' (const [[]]),?_⟩
    intro f
    change ((Shape f ∧ f ≠ []) ∧ f.Satisfiable) ↔ (if shapeCheck f then f else [[]]) ∈ ThreeSAT
    cases hit : shapeCheck f with
    | true =>
      have h := (shapeCheck_exact f).mp hit
      change _ ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
      exact ⟨fun p => ⟨fun r hr => (h.1.1.1 r hr).1.le,p.2⟩,fun p => ⟨h,p.2⟩⟩
    | false =>
      have no : ¬ (Shape f ∧ f ≠ []) := fun h => Bool.false_ne_true (hit.symm.trans ((shapeCheck_exact f).mpr h))
      simp [no,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact upper.mem_NP ThreeSAT_npComplete.1

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
