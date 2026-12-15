import Target

def Sun.counterexampleValues : Fin 4 → ℤ := ![-8, -2, 4, 16]

theorem Sun.counterexample_injective : Function.Injective Sun.counterexampleValues := by
  decide

theorem Sun.every_order_has_collision :
    ∀ σ : Equiv.Perm (Fin 4),
      (∃ i j : Fin 4, i ≠ j ∧
        Sun.counterexampleValues (σ i) - Sun.counterexampleValues (σ (finRotate 4 i)) =
        Sun.counterexampleValues (σ j) - Sun.counterexampleValues (σ (finRotate 4 j))) ∨
      (∃ i j : Fin 4, i ≠ j ∧
        Sun.counterexampleValues (σ i) * Sun.counterexampleValues (σ (finRotate 4 i)) =
        Sun.counterexampleValues (σ j) * Sun.counterexampleValues (σ (finRotate 4 j))) := by
  decide

theorem Sun.rotate_cast {m n : ℕ} (h : m = n) (i : Fin m) :
    finRotate n (finCongr h i) = finCongr h (finRotate m i) := by
  subst n
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro target
  let value (i : Fin 4) : ℝ := (Sun.counterexampleValues i : ℝ)
  have hinj : Function.Injective value := by
    intro i j heq
    apply Sun.counterexample_injective
    change (Sun.counterexampleValues i : ℝ) = (Sun.counterexampleValues j : ℝ) at heq
    exact_mod_cast heq
  let A : Finset ℝ := Finset.univ.image value
  have hcard : A.card = 4 := by
    simp [A, Finset.card_image_of_injective _ hinj]
  have hnonzero (x : ℝ) (hx : x ∈ A) : x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> norm_num [value, Sun.counterexampleValues]
  have hnonsymm :
      ¬ (A.card = 4 ∧ ∃ s t : ℝ,
         ∀ x : ℝ, x ∈ A ↔ x = s ∨ x = -s ∨ x = t ∨ x = -t) := by
    rintro ⟨_,s,t,hs⟩
    have hm : (16:ℝ) ∈ A :=
      Finset.mem_image.mpr ⟨3, Finset.mem_univ _, by norm_num [value, Sun.counterexampleValues]⟩
    have hneg : (-16:ℝ) ∈ A := by
      apply (hs _).mpr
      rcases (hs _).mp hm with h | h | h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hneg
    fin_cases i <;> norm_num [value, Sun.counterexampleValues] at hi
  obtain ⟨a,hdiff,hprod⟩ := target A (by omega) hnonzero hnonsymm
  let encode : Fin 4 ≃ {x : ℝ // x ∈ A} := Equiv.ofBijective
      (fun i => ⟨value i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
      ⟨fun i j h => hinj (congrArg Subtype.val h), by
        intro x
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
        exact ⟨i, Subtype.ext hi⟩⟩
  let cast : Fin 4 ≃ Fin A.card := finCongr hcard.symm
  let σ : Equiv.Perm (Fin 4) := cast.trans (a.trans encode.symm)
  have hval (i : Fin 4) : (a (cast i)).val = (Sun.counterexampleValues (σ i) : ℝ) := by
    have h : encode (σ i) = a (cast i) := by simp [σ]
    exact (congrArg Subtype.val h).symm
  have hrot (i : Fin 4) : finRotate A.card (cast i) = cast (finRotate 4 i) := by
    exact Sun.rotate_cast hcard.symm i
  rcases Sun.every_order_has_collision σ with h | h
  · obtain ⟨i,j,hij,h⟩ := h
    apply hij
    apply cast.injective
    apply hdiff
    change (a (cast i)).val - (a (finRotate A.card (cast i))).val =
      (a (cast j)).val - (a (finRotate A.card (cast j))).val
    rw [hrot,hrot,hval,hval,hval,hval]
    exact_mod_cast h
  · obtain ⟨i,j,hij,h⟩ := h
    apply hij
    apply cast.injective
    apply hprod
    change (a (cast i)).val * (a (finRotate A.card (cast i))).val =
      (a (cast j)).val * (a (finRotate A.card (cast j))).val
    rw [hrot,hrot,hval,hval,hval,hval]
    exact_mod_cast h
