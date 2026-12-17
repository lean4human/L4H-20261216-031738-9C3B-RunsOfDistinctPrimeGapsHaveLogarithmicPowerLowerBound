import Target

def erdos852Gap (p : ℕ → ℕ) (i : ℕ) : ℕ := p (i+1)-p i

def erdos852Short (p : ℕ → ℕ) (n h y : ℕ) : Prop :=
  p (n+h)-p n ≤ y

def erdos852PrimePattern (p : ℕ → ℕ) (m : ℕ) (offsets : Finset ℕ) : Prop :=
  ∀ a ∈ offsets, ∃ i, p i = m+a

theorem erdos852_repeated_offsets (p : ℕ → ℕ) (mono : StrictMono p) {n h y : ℕ}
    (short : erdos852Short p n h y)
    (bad : ¬ Set.InjOn (erdos852Gap p) (Set.Ico n (n+h))) :
    ∃ a b q : ℕ, a < b ∧ b+q ≤ y ∧ 0 < q ∧ a+q ≤ b ∧
      erdos852PrimePattern p (p n) {0,a,a+q,b,b+q} := by
  classical
  have pair :
      ∃ i j : ℕ, n ≤ i ∧ i < j ∧ j < n+h ∧ erdos852Gap p i = erdos852Gap p j := by
    simp only [Set.InjOn,not_forall,Set.mem_Ico] at bad
    obtain ⟨i,hi,j,hj,e,ne⟩ := bad
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨i,j,hi.1,lt,hj.2,e⟩
    · exact ⟨j,i,hj.1,lt,hi.2,e.symm⟩
  obtain ⟨i,j,hi,hij,hj,he⟩ := pair
  let a := p i - p n
  let b := p j - p n
  let q := erdos852Gap p j
  have hpi : p n ≤ p i := mono.monotone hi
  have hpj : p n ≤ p j := mono.monotone (by omega)
  have hpij : p i < p j := mono hij
  have hpip : p i < p (i+1) := mono (by omega)
  have hpjp : p j < p (j+1) := mono (by omega)
  have hpnext : p (i+1) ≤ p j := mono.monotone (by omega)
  have hpmax : p (j+1) ≤ p (n+h) := mono.monotone (by omega)
  change p (n+h) - p n ≤ y at short
  have ei : p i + q = p (i+1) := by
    change p i + erdos852Gap p j = p (i+1)
    rw [← he]
    unfold erdos852Gap
    omega
  have ej : p j + q = p (j+1) := by unfold q erdos852Gap; omega
  refine ⟨a,b,q,by dsimp [a,b]; omega,by dsimp [b]; omega,by omega,by
    dsimp [a,b]
    omega,?_⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨n,by simp⟩
  · exact ⟨i,by dsimp [a]; omega⟩
  · exact ⟨i+1,by dsimp [a]; omega⟩
  · exact ⟨j,by dsimp [b]; omega⟩
  · exact ⟨j+1,by dsimp [b]; omega⟩

theorem erdos852_pattern_card (a b q : ℕ) (ab : a < b) (qpos : 0 < q) (ordered : a+q ≤ b) :
    ({0,a,a+q,b,b+q} : Finset ℕ).card =
      5 - (if a = 0 then 1 else 0) - (if a+q = b then 1 else 0) := by
  have h₁ : a < a+q := by omega
  have h₂ : b < b+q := by omega
  have h₃ : a+q < b+q := by omega
  have h₄ : a < b+q := by omega
  have h₅ : 0 < a+q := by omega
  have h₆ : 0 < b := by omega
  have h₇ : 0 < b+q := by omega
  simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton]
  split_ifs <;> omega
