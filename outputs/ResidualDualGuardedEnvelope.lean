import ResidualGuardedPrivateEnvelope

namespace CanonicalResidual.PinSummary.ExteriorScope.DualGuardedEnvelope

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block Query accepts splitRows)
open GuardImplicationTable (build)
open GuardedPrivateEnvelope (PrivateBinary assume assume_width mustRows must_sound certifies certifies_sound)
open GuardedPrivateBinaryPackets (narrow narrow_exact)

set_option maxHeartbeats 460000
set_option maxRecDepth 23000

abbrev Banks := CNF Nat × CNF Nat
abbrev Work := (Block × Block) × Banks

def swapRows (b : Block) : Block := b.map Prod.swap

theorem swap_accepts (b : Block) (x a : Assignment) :
    accepts (swapRows b) a x ↔ accepts b x a := by
  constructor
  · intro h r used
    exact (h r.swap (List.mem_map_of_mem used)).symm
  · intro h r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    exact (h s hs).symm

theorem swap_binary {b : Block} (wide : ∀ r ∈ b,r.1.length ≤ 2) : PrivateBinary (swapRows b) := by
  intro r used
  obtain ⟨s,seen,rfl⟩ := List.mem_map.mp used
  exact wide s seen

def pools (q : Query) : Banks :=
  (GuardedPrivateEnvelope.pool q,BinaryCoreSummary.catalog (AffineCoordinatePackets.privateNames q.1 q.2))

def work (q : Query) : Work :=
  let b := splitRows q
  ((b,swapRows b),pools q)

def refutes (b : Block) (k : Banks) (c : Clause Nat) : Bool :=
  !TwoSAT.solve (k.2 ++ mustRows (build (assume k.1 c)) b)

private theorem thin_append {f g : CNF Nat} (hf : ∀ r ∈ f,r.length ≤ 2)
    (hg : ∀ r ∈ g,r.length ≤ 2) : ∀ r ∈ f++g,r.length ≤ 2 :=
  fun r used => (List.mem_append.mp used).elim (hf r) (hg r)

private theorem two_sat {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) :
    TwoSAT.solve g = true ↔ g.Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]

theorem refutes_sound {b : Block} {k : Banks} {c : Clause Nat} (shape : PrivateBinary b)
    (left : ∀ r ∈ k.1,r.length ≤ 2) (right : ∀ r ∈ k.2,r.length ≤ 2)
    (yes : refutes b k c = true) {x a : Assignment} (on : k.1.eval x = true)
    (peer : k.2.eval a = true) (model : accepts b x a) : c.eval x = true := by
  apply Bool.eq_true_of_not_eq_false
  intro gone
  have pin : (assume k.1 c).eval x = true :=
    by simp [assume,CNF.eval_append,AffineCertificate.assumptions_false gone,on]
  have width : ∀ r ∈ mustRows (build (assume k.1 c)) b,r.length ≤ 2 := by
    intro r used
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp used
    exact shape row (List.mem_filter.mp hr).1
  have localModel := must_sound (assume_width left c) pin model
  have contradiction_ := (two_sat (thin_append right width)).mpr
    ⟨a,by simp [CNF.eval_append,peer,localModel]⟩
  simp [refutes,contradiction_] at yes

def learn (b : Block) (catalogue : CNF Nat) (k : Banks) : CNF Nat :=
  catalogue.filter fun c => k.1.contains c || refutes b k c

theorem learn_sublist (b : Block) (catalogue : CNF Nat) (k : Banks) :
    (learn b catalogue k).Sublist catalogue := List.filter_sublist

theorem learn_retains {b : Block} {catalogue : CNF Nat} {k : Banks}
    (sub : k.1.Sublist catalogue) : k.1.Sublist (learn b catalogue k) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨k.1,sub,(List.filter_eq_self.mpr ?_).symm⟩
  intro r used
  exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))

theorem learn_sound {b : Block} {catalogue : CNF Nat} {k : Banks}
    (shape : PrivateBinary b) (left : ∀ r ∈ k.1,r.length ≤ 2) (right : ∀ r ∈ k.2,r.length ≤ 2)
    {x a : Assignment} (model : accepts b x a) (on : k.1.eval x = true)
    (peer : k.2.eval a = true) : (learn b catalogue k).eval x = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used).2 with prior | learned
  · exact (CNF.eval_eq_true_iff ..).mp on r (List.contains_iff_mem.mp prior)
  · exact refutes_sound shape left right learned on peer model

def step (p : Work) (k : Banks) : Banks :=
  (learn p.1.1 p.2.1 k,learn p.1.2 p.2.2 k.swap)

def Includes (l r : Banks) : Prop := l.1.Sublist r.1 ∧ l.2.Sublist r.2

theorem step_sublist (p : Work) (k : Banks) : Includes (step p k) p.2 :=
  ⟨learn_sublist ..,learn_sublist ..⟩

theorem step_retains {p : Work} {k : Banks} (before : Includes k p.2) : Includes k (step p k) :=
  ⟨learn_retains before.1,learn_retains (k := k.swap) before.2⟩

def rounds (q : Query) (n : Nat) : Banks := (step (work q))^[n] ([],[])

def size (k : Banks) : Nat := k.1.length + k.2.length

def close (q : Query) : Banks := rounds q (size (pools q))

theorem rounds_sublist (q : Query) (n : Nat) : Includes (rounds q n) (pools q) := by
  cases n with
  | zero => exact ⟨List.nil_sublist _,List.nil_sublist _⟩
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sublist ..

theorem rounds_nested (q : Query) (n k : Nat) : Includes (rounds q n) (rounds q (n+k)) := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  | succ k ih =>
    have kept := step_retains (p := work q) (rounds_sublist q (n+k))
    have step_eq : rounds q (n+(k+1)) = step (work q) (rounds q (n+k)) := by
      simp only [rounds,Nat.add_succ,Function.iterate_succ_apply']
    rw [step_eq]
    exact ⟨ih.1.trans kept.1,ih.2.trans kept.2⟩

theorem rounds_width (q : Query) (n : Nat) :
    (∀ r ∈ (rounds q n).1,r.length ≤ 2) ∧ (∀ r ∈ (rounds q n).2,r.length ≤ 2) := by
  have use := rounds_sublist q n
  exact ⟨fun _ hr => ((BinaryCoreSummary.catalog_spec _ _).mp (use.1.subset hr)).1,
    fun _ hr => ((BinaryCoreSummary.catalog_spec _ _).mp (use.2.subset hr)).1⟩

theorem rounds_sound {q : Query} (hidden : PrivateBinary (splitRows q))
    (front : PrivateBinary (swapRows (splitRows q))) {x a : Assignment}
    (model : accepts (splitRows q) x a) (n : Nat) :
    ((rounds q n).1).eval x = true ∧ ((rounds q n).2).eval a = true := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have width := rounds_width q n
    have mirrored := (swap_accepts (splitRows q) x a).mpr model
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact ⟨learn_sound hidden width.1 width.2 model ih.1 ih.2,
      learn_sound front width.2 width.1 mirrored ih.2 ih.1⟩

theorem length_le_of_includes {l r : Banks} (h : Includes l r) : size l ≤ size r :=
  Nat.add_le_add h.1.length_le h.2.length_le

theorem eq_of_includes_of_size {l r : Banks} (h : Includes l r) (size_ : size l = size r) : l = r := by
  have first := h.1.length_le
  have second := h.2.length_le
  unfold size at size_
  exact Prod.ext (h.1.eq_of_length (by omega)) (h.2.eq_of_length (by omega))

theorem close_fixed (q : Query) : step (work q) (close q) = close q := by
  have reaches (n : Nat) (k : Banks) (sub : Includes k (pools q))
      (room : size (pools q) ≤ size k+n) :
      step (work q) ((step (work q))^[n] k) = ((step (work q))^[n] k) := by
    induction n generalizing k with
    | zero =>
      change step (work q) k = k
      have included := step_retains (p := work q) sub
      have grows := length_le_of_includes included
      have cap : size (step (work q) k) ≤ size (pools q) := length_le_of_includes (step_sublist ..)
      exact (eq_of_includes_of_size included (by omega)).symm
    | succ n ih =>
      by_cases fixed : step (work q) k = k
      · rwa [Function.iterate_fixed fixed]
      · have keep := step_retains (p := work q) sub
        have growth := Nat.lt_of_le_of_ne (length_le_of_includes keep)
          (fun same => fixed (eq_of_includes_of_size keep same).symm)
        rw [Function.iterate_succ_apply]
        exact ih _ (step_sublist ..) (by omega)
  exact reaches _ ([],[]) ⟨List.nil_sublist _,List.nil_sublist _⟩ (by simp [size])

private theorem split_blend (q : Query) (x a : Assignment) :
    q.1.eval (blend q.2 x a) = true ↔ accepts (splitRows q) x a := by
  constructor
  · intro yes r used
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
    have known := (CNF.eval_eq_true_iff ..).mp yes c seen
    rwa [eval_blend,Bool.or_eq_true] at known
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rw [eval_blend,Bool.or_eq_true]
    exact yes _ (List.mem_map_of_mem used)

def dead (k : Banks) : Bool := !TwoSAT.solve k.1 || !TwoSAT.solve k.2

def found (p : Work) (k : Banks) : Bool :=
  p.2.1.any (certifies p.1.1 k.1) || p.2.2.any (certifies p.1.2 k.2)

def run (q : Query) : Option Bool :=
  let k := close q
  if dead k then some false else if found (work q) k then some true else none

def test (q : Query) : Bool :=
  narrow ((splitRows q).map Prod.snd) && narrow ((splitRows q).map Prod.fst)

def decideCut (q : Query) : Option Bool := if test q then run q else none

theorem cut_exact {q : Query} {ans : Bool} (hit : decideCut q = some ans) :
    ans = true ↔ q.1.Satisfiable := by
  unfold decideCut at hit
  split at hit
  · rename_i shape
    obtain ⟨hiddenRaw,frontRaw⟩ := Bool.and_eq_true_iff.mp shape
    have hidden : PrivateBinary (splitRows q) := fun r used =>
      (narrow_exact _).mp hiddenRaw _ (List.mem_map_of_mem used)
    have front : PrivateBinary (swapRows (splitRows q)) := swap_binary fun r used =>
      (narrow_exact _).mp frontRaw _ (List.mem_map_of_mem used)
    have width := rounds_width q (size (pools q))
    simp only [run] at hit
    split at hit
    · rename_i no
      obtain rfl := (Option.some.inj hit).symm
      have absurd (sat : q.1.Satisfiable) : False := by
        obtain ⟨x,model⟩ := sat
        have joined : blend q.2 x x = x := by funext v; simp [blend]
        have real : accepts (splitRows q) x x := (split_blend q x x).mp (by rwa [joined])
        have learned := rounds_sound hidden front real (size (pools q))
        have left : TwoSAT.solve (close q).1 = true := (two_sat width.1).mpr ⟨_,learned.1⟩
        have right : TwoSAT.solve (close q).2 = true := (two_sat width.2).mpr ⟨_,learned.2⟩
        simp only [dead,left,right,Bool.not_true,Bool.false_or] at no
        cases no
      exact ⟨fun h => (Bool.false_ne_true h).elim,fun sat => (absurd sat).elim⟩
    · split at hit
      · rename_i yes
        obtain rfl := (Option.some.inj hit).symm
        constructor
        · intro _
          rcases Bool.or_eq_true_iff.mp yes with h | h
          · obtain ⟨_,_,accepted⟩ := List.any_eq_true.mp h
            obtain ⟨x,a,model⟩ := certifies_sound hidden width.1 accepted
            exact ⟨_,(split_blend q x a).mpr model⟩
          · obtain ⟨_,_,accepted⟩ := List.any_eq_true.mp h
            obtain ⟨a,x,model⟩ := certifies_sound front width.2 accepted
            exact ⟨_,(split_blend q x a).mpr ((swap_accepts _ _ _).mp model)⟩
        · exact fun _ => rfl
      · contradiction
  · contradiction

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse fun _ => GuardedPrivateEnvelope.solveWith cap f

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {ans : Bool} (hit : solveWith cap f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact GuardedPrivateEnvelope.solve_with_exact (by simpa [solveWith,h] using hit)
  | some a =>
    obtain ⟨_,s,_,_,got,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : a = ans := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact got

end CanonicalResidual.PinSummary.ExteriorScope.DualGuardedEnvelope
