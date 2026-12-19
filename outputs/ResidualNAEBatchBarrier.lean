import ResidualNAEBinaryBarrier

/-! An all-ternary NAE input survives every single-row and two-row shortening. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

theorem same_edge_not_majority_closed {e : Finset Nat} (size : e.card = 3) (b c : Bool) :
    ¬ BoundaryStates.MajorityClosed (fun x => CNF.eval x [row e b,row e c] = true) := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp size
  let vertex : Finset Nat := {x,y,z}
  let one (v u : Nat) := if u = v then b else !b
  have model (v w : Nat) (hv : v ∈ vertex) (hw : w ∈ vertex) (different : w ≠ v) :
      CNF.eval (one v) [row vertex b,row vertex c] = true := by
    have first : (row vertex b).eval (one v) = true := eval_row.mpr ⟨v,hv,by simp [one]⟩
    have second : (row vertex c).eval (one v) = true := by
      cases b <;> cases c
      · exact eval_row.mpr ⟨v,hv,by simp [one]⟩
      · exact eval_row.mpr ⟨w,hw,by simp [one,different]⟩
      · exact eval_row.mpr ⟨w,hw,by simp [one,different]⟩
      · exact eval_row.mpr ⟨v,hv,by simp [one]⟩
    rw [CNF.eval_cons, CNF.eval_cons, CNF.eval_nil, first, second]
    rfl
  have hx : x ∈ vertex := by simp [vertex]
  have hy : y ∈ vertex := by simp [vertex]
  have hz : z ∈ vertex := by simp [vertex]
  intro closed
  have mid := closed (one x) (one y) (one z)
    (model x y hx hy xy.symm) (model y z hy hz yz.symm) (model z x hz hx xz)
  have accepted := (CNF.eval_eq_true_iff ..).mp mid (row vertex b) List.mem_cons_self
  obtain ⟨v,hv,bit⟩ := eval_row.mp accepted
  simp only [vertex,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> cases b <;>
    simp [one,BoundaryStates.majority,xy,xz,yz,xy.symm,xz.symm,yz.symm] at bit

theorem row_pair_declines {edges : Hypergraph} (size : ThreeUniform edges)
    {r s : Clause Nat} (hr : r ∈ encode edges) (hs : s ∈ encode edges) :
    BatchBinary.run ([],[r,s]) = none := by
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
  obtain ⟨q,hq,c,rfl⟩ := mem_encode.mp hs
  by_cases equal : e = q
  · subst q
    cases h : BatchBinary.run ([],[row e b,row e c]) with
    | none => rfl
    | some binary =>
      obtain ⟨width,pointwise⟩ := BatchBinary.run_sound h
      exfalso
      apply same_edge_not_majority_closed (size e he) b c
      intro x y z hx hy hz
      have ext a : binary.eval a = CNF.eval a [row e b,row e c] := pointwise a
      exact (ext _).symm.trans (BinaryCoreSummary.widthTwo_majority binary width _ _ _
        ((ext _).trans hx) ((ext _).trans hy) ((ext _).trans hz))
  · have first := shape_encode size _ (mem_encode.mpr ⟨e,he,b,rfl⟩)
    have second := shape_encode size _ (mem_encode.mpr ⟨q,hq,c,rfl⟩)
    exact BinaryPairScan.distinct_pair_refused first.1 first.2 second.2 (fun same => by
      rw [support_row,support_row] at same
      exact (equal same).elim)

theorem unpinned_prepare {edges : Hypergraph} (size : ThreeUniform edges) :
    BinaryPairScan.prepare (encode edges) = ([],encode edges) := by
  let f := encode edges
  have start := BinaryPairScan.start_ternary f (fun r hr => (shape_encode size r hr).1)
  have emptyWidth : LocalBinary.Binary ([] : CNF Nat) := by simp [LocalBinary.Binary]
  have localFixed : LocalBinary.Fixed (LocalBinary.start f) := by
    rw [start]
    intro r hr
    have shape := shape_encode size r hr
    exact LocalBinary.tryRow_none_of_free (background := fun _ => True)
      emptyWidth (fun _ _ => rfl) shape.1 shape.2 (fun a => ⟨a,trivial,fun _ _ => rfl⟩)
  have pairs : BinaryPairScan.Fixed ([],f) := by
    intro p listed
    let r := f.getD p.1 []
    let s := (BinaryPairScan.eraseAt f p.1).getD p.2 []
    have origins := BinaryPairScan.selected_mem (s := ([],f)) listed
    have seenR : r ∈ (BinaryPairScan.partition f p).1 := by change r ∈ [r,s]; simp
    have seenS : s ∈ (BinaryPairScan.partition f p).1 := by change s ∈ [r,s]; simp
    exact row_pair_declines size (origins r seenR) (origins s seenS)
  rw [BinaryPairScan.prepare,LocalBinary.saturate_of_fixed _ localFixed,start,
    BinaryPairScan.saturate_fixed_input pairs]

theorem encode_length (edges : Hypergraph) : (encode edges).length = 2 * edges.card := by
  simp [encode,List.length_flatMap,Nat.mul_comm]

private theorem exponential_pool (m : Nat) (enough : 3 ≤ m) : (m+1)^2 < 3^m := by
  obtain ⟨j,rfl⟩ : ∃ j, m = j+3 := ⟨m-3,by omega⟩
  clear enough
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      (j+1+3+1)^2 ≤ 3 * (j+3+1)^2 := by nlinarith [Nat.zero_le j]
      _ < 3 * 3^(j+3) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3^(j+3+1) := (Nat.mul_comm _ _).trans (pow_succ (3 : Nat) (j+3)).symm
      _ = 3^(j+1+3) := congrArg (fun e : Nat => (3 : Nat)^e) (by omega)

theorem batch_declines {edges : Hypergraph} (size : ThreeUniform edges)
    (enough : 3 ≤ (encode edges).length) : BinaryPairScan.tryGroups (encode edges) = none := by
  have outside : BatchBinary.capacity ([],encode edges) < 3^(encode edges).length := by
    simpa [BatchBinary.capacity] using exponential_pool _ enough
  have refused := BatchBinary.run_refuses_excess (fun r hr => (shape_encode size r hr).1) outside
  simp [BinaryPairScan.tryGroups,unpinned_prepare size,refused]

theorem many_edges_of_noncolorable {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (bad : ¬ ∃ a, Coloring edges a) : 5 < edges.card := by
  by_contra bound
  have whole : LargeUnions edges edges.card := fun s sub live small =>
    expand s sub live (small.trans (Nat.le_of_not_gt bound))
  have compatible : ∀ e ∈ edges, e ⊆ (∅ : Finset Nat) → Mixed e (fun _ => false) := by
    intro e he h
    have impossible := Finset.card_le_card h
    simp [size e he] at impossible
  obtain ⟨a,_,color⟩ := extend_coloring edges ∅ (fun _ => false) size whole compatible
    (.inl (by simp))
  exact bad ⟨a,color⟩

theorem scopes_decline_of_minimal {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 5) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    AffineScopes.tryScopes (encode edges) = none := by
  have throughTwo : LargeUnions edges 2 := fun s h live count =>
    expand s h live (count.trans (by decide))
  have enough : 3 ≤ (encode edges).length := by
    rw [encode_length]
    have h := many_edges_of_noncolorable size expand bad
    omega
  rw [earlier_entry_remaining_binary size expand bad minimal,
    lookahead_declines size throughTwo bad, batch_declines size enough]
  rfl

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.same_edge_not_majority_closed
#print axioms CanonicalResidual.NAE.unpinned_prepare
#print axioms CanonicalResidual.NAE.batch_declines
#print axioms CanonicalResidual.NAE.scopes_decline_of_minimal
