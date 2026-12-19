import ResidualChoiceFrontierMajorityValueSplitSignedOrientationEvidence

/-! A source model separates whole groups of controls at once. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

def signature (s : Samples) (x : Nat) : List Bool := s.map fun b => b.contains x

def signatures (f : Form) (s : Samples) : Finset (List Bool) := (visible f).toFinset.image (signature s)

def Separates (f : Form) (s : Samples) : Prop :=
  ∀ x ∈ visible f,∀ y ∈ visible f,(∃ b,Source f b ∧ b x ≠ b y) → signature s x ≠ signature s y

def Supported (f : Form) (s : Samples) : Prop :=
  ∀ b ∈ s,Source f b.contains ∧ b.Sublist (visible f)

theorem signatures_bound (f : Form) (s : Samples) : (signatures f s).card ≤ (visible f).toFinset.card :=
  Finset.card_image_le

theorem signatures_split {f : Form} {s : Samples} {w : List Nat} {x y : Nat}
    (xOn : x ∈ visible f) (yOn : y ∈ visible f)
    (same : signature s x = signature s y) (differentBits : w.contains x ≠ w.contains y) :
    (signatures f s).card < (signatures f (w::s)).card := by
  have image : (signatures f (w::s)).image List.tail = signatures f s := by
    simp only [signatures,Finset.image_image]
    rfl
  have bound : ((signatures f (w::s)).image List.tail).card ≤ (signatures f (w::s)).card :=
    Finset.card_image_le
  have collision : ¬ Set.InjOn List.tail (↑(signatures f (w::s)) : Set (List Bool)) := by
    intro unique
    have xMem : signature (w::s) x ∈ signatures f (w::s) :=
      Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr xOn,rfl⟩
    have yMem : signature (w::s) y ∈ signatures f (w::s) :=
      Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr yOn,rfl⟩
    have eq := unique xMem yMem same
    exact differentBits (List.cons.inj eq).1
  have strict := lt_of_le_of_ne bound (fun eq => collision ((Finset.card_image_iff).mp eq))
  rwa [image] at strict

private def remaining (f : Form) (s : Samples) : Nat :=
  (visible f).toFinset.card - (signatures f s).card

private theorem extend_signatures (f : Form) (s : Samples) (valid : Supported f s) :
    ∃ extra,extra.length ≤ remaining f s ∧ Supported f (extra ++ s) ∧ Separates f (extra ++ s) := by
  classical
  have finish (fuel : Nat) (current : Samples) (charge : remaining f current = fuel)
      (certified : Supported f current) :
      ∃ extra,extra.length ≤ fuel ∧ Supported f (extra ++ current) ∧ Separates f (extra ++ current) := by
    induction fuel using Nat.strong_induction_on generalizing current with
    | ind fuel smaller =>
      by_cases enough : Separates f current
      · exact ⟨[],Nat.zero_le _,certified,enough⟩
      · have missing : ∃ x ∈ visible f,∃ y ∈ visible f,
            (∃ b,Source f b ∧ b x ≠ b y) ∧ signature current x = signature current y := by
          by_contra impossible
          apply enough
          intro x hx y hy diff same
          exact impossible ⟨x,hx,y,hy,diff,same⟩
        obtain ⟨x,hx,y,hy,⟨a,ha,ne⟩,same⟩ := missing
        let witness := sampleOf f a
        have apart : witness.contains x ≠ witness.contains y := by
          rw [sampleOf_reads f a hx,sampleOf_reads f a hy]
          exact ne
        have expands := signatures_split hx hy same apart
        have count := signatures_bound f (witness::current)
        have less : remaining f (witness::current) < fuel := by
          unfold remaining at charge ⊢
          omega
        have trust : Supported f (witness::current) := by
          intro b used
          rcases List.mem_cons.mp used with rfl | rest
          · exact ⟨sampleOf_source ha,List.filter_sublist ..⟩
          · exact certified b rest
        obtain ⟨extra,size,good,separated⟩ := smaller _ less (witness::current) rfl trust
        refine ⟨extra ++ [witness],?_,?_,?_⟩
        · simp only [List.length_append,List.length_singleton]
          omega
        · simpa [List.append_assoc] using good
        · simpa [List.append_assoc] using separated
  exact finish _ s rfl valid

theorem small_separating_samples (f : Form) : ∃ s : Samples,
    s.length ≤ (visible f).toFinset.card - 1 ∧ Supported f s ∧ Separates f s := by
  obtain ⟨samples,length,valid,complete⟩ := extend_signatures f [] (by simp [Supported])
  have charge : remaining f [] ≤ (visible f).toFinset.card - 1 := by
    cases seen : visible f with
    | nil => simp [remaining,signatures,seen]
    | cons x rest =>
      have present : x ∈ visible f := seen.symm ▸ List.mem_cons_self
      have base : 0 < (signatures f []).card := Finset.card_pos.mpr
        ⟨signature [] x,Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr present,rfl⟩⟩
      unfold remaining
      rw [seen]
      omega
  exact ⟨samples,length.trans charge,by simpa using valid,by simpa using complete⟩

theorem separates_complete {f : Form} {s : Samples} (separation : Separates f s) : CompleteSamples f s := by
  classical
  intro p hp q hq issue
  obtain ⟨b,model,x,hx,y,hy,eq,diff⟩ := issue
  have separated := separation x.2 (alternative_control_seen hp hx) y.2 (alternative_control_seen hq hy)
    ⟨b,model,diff⟩
  have sample : ∃ w ∈ s,w.contains x.2 ≠ w.contains y.2 := by
    by_contra impossible
    apply separated
    apply List.map_congr_left
    intro w on
    by_contra nonequal
    exact impossible ⟨w,on,nonequal⟩
  obtain ⟨w,used,differentBits⟩ := sample
  exact (excludes_exact ..).mpr ⟨w,used,x,hx,y,hy,eq,differentBits⟩

theorem small_rejection_certificate {f : Form} (bad : NoOrder f) : ∃ s : Samples,
    s.length ≤ (visible f).toFinset.card - 1 ∧ Supported f s ∧ check (f,s) = true := by
  obtain ⟨s,count,trust,full⟩ := small_separating_samples f
  exact ⟨s,count,trust,check_complete_with_samples (fun w hw => (trust w hw).1) (separates_complete full) bad⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
