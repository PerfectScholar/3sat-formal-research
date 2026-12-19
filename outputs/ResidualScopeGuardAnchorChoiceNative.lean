import ResidualScopeGuardAnchorChoice

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChoice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev NN := encPair N N
private abbrev K := encPair V N

theorem node_poly : ComputableInPolyTime (fun p : Lit => node p.1 p.2) L N := by
  have value := (id' (encIn := B)).ite (const (encOut := N) 1) (const 0)
  have bit : ComputableInPolyTime Bool.toNat B N := value.of_enc_eq (fun b => by cases b <;> rfl)
  exact binary_add' (binary_mul' (const 2) (fst N B)) (bit.comp (snd N B))

private theorem row_poly (b c : Bool) : ComputableInPolyTime
    (fun p : Nat × Nat => ([(node p.1 b,false),(node p.2 c,true)] : Clause Nat)) NN R := by
  have left := node_poly.comp ((fst N N).prod (const (encOut := B) b))
  have right := node_poly.comp ((snd N N).prod (const (encOut := B) c))
  exact cons' (left.prod (const false)) (cons' (right.prod (const true)) (const []))

theorem block_poly : ComputableInPolyTime (fun p : Nat × Nat => block p.1 p.2) NN C := by
  change ComputableInPolyTime _ NN (encList R)
  have empty : ComputableInPolyTime (fun _ : Nat × Nat => ([] : CNF Nat)) NN (encList R) := const []
  have full := cons' (row_poly false false) (cons' (row_poly false true)
    (cons' (row_poly true false) (cons' (row_poly true true) empty)))
  unfold block
  exact ite_decide (condition := fun p : Nat × Nat => p.1 < p.2)
    (binary_lt' (fst N N) (snd N N)) full empty

private theorem inner_poly : ComputableInPolyTime (fun p : List Nat × Nat => p.1.flatMap (block p.2)) K (encList R) := by
  have names := (fst K N).snd'.prod (snd K N)
  exact flatMapWithInput (encA := N) (encB := R) (encIn := K)
    (f := fun (p : List Nat × Nat) (v : Nat) => block p.2 v) (fst V N) (block_poly.comp names)

theorem background_poly : ComputableInPolyTime background V C := by
  unfold background
  exact flatMapWithInput (encA := N) (encB := R) (encIn := V)
    (f := fun (ns : List Nat) (u : Nat) => ns.flatMap (block u)) id' inner_poly

private theorem flatMap_bound {A D : Type} (xs : List A) (f : A → List D) (cap : Nat)
    (bound : ∀ a ∈ xs, (f a).length ≤ cap) : (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    have first := bound a List.mem_cons_self
    have rest := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem encode_row_bound (f : CNF Nat) : (encode f).length ≤ 4 * f.distinctVars.length ^ 2 + f.length := by
  have local_ (u v : Nat) : (block u v).length ≤ 4 := by
    unfold block
    split <;> simp
  have inner (u : Nat) : (f.distinctVars.flatMap (block u)).length ≤ f.distinctVars.length * 4 :=
    flatMap_bound _ _ _ (fun v _ => local_ u v)
  have outer := flatMap_bound f.distinctVars (fun u => f.distinctVars.flatMap (block u))
    (f.distinctVars.length * 4) (fun u _ => inner u)
  simpa only [encode,background,List.length_append,List.length_map,pow_two,Nat.mul_left_comm,
    Nat.mul_comm,Nat.mul_assoc] using Nat.add_le_add_right outer f.length

theorem encode_poly : ComputableInPolyTime encode C C := by
  have tokenCost : ComputableInPolyTime token L L := node_poly.prod (const true)
  have clauses := map (map tokenCost)
  exact listAppend' (background_poly.comp (CNF.computableInPolyTime_distinctVars N)) clauses

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encode_poly (const (encode impossible))

theorem language_npHard : NPHard C Language :=
  EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

theorem P_eq_NP_if_cover_decider (solve : CNF Nat → Bool) (time : ComputableInPolyTime solve C B)
    (correct : ∀ f, f.Satisfiable → (∀ r ∈ f, r.length = 2 ∨ r.length = 3 ∧ ∀ l ∈ r, l.2 = true) →
      (solve f = true ↔ f ∈ Language)) {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  have eu : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => solve (reduce f),time.comp reduce_poly,?_⟩
    intro f
    exact ((correct _ (reduce_satisfiable f) (reduce_shape f)).trans (reduce_exact f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P eu enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChoice
