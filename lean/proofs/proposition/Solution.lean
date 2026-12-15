import Target

private def bit {ι : Type} (i : ι) (x : ι → Bool) : ℝ :=
  if x i then 1 else 0

private def configFlip {ι : Type} : (ι → Bool) ≃ (ι → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem bit_flip {ι : Type} (i : ι) (x : ι → Bool) :
    bit i (configFlip x) = 1 - bit i x := by
  cases h : x i <;> simp [bit, configFlip, h]

private theorem cumulant_of_flip {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) (hw : ∀ x, w (configFlip x) = w x)
    (i j k : ι) :
    let expect (f : (ι → Bool) → ℝ) :=
      (∑ x, w x * f x) / (∑ x, w x)
    let m (a : ι) := expect (bit a)
    let p (a b : ι) := expect (fun x => bit a x * bit b x)
    expect (fun x => bit i x * bit j x * bit k x) -
      m i * p j k - m j * p i k - m k * p i j + 2 * m i * m j * m k = 0 := by
  classical
  dsimp only
  let Z := ∑ x, w x
  let M (a : ι) := ∑ x, w x * bit a x
  let P (a b : ι) := ∑ x, w x * (bit a x * bit b x)
  let T := ∑ x, w x * (bit i x * bit j x * bit k x)
  change T / Z - M i / Z * (P j k / Z) - M j / Z * (P i k / Z) -
    M k / Z * (P i j / Z) + 2 * (M i / Z) * (M j / Z) * (M k / Z) = 0
  have reindex (f : (ι → Bool) → ℝ) :
      (∑ x, w x * f (configFlip x)) = ∑ x, w x * f x := by
    simpa only [hw] using (configFlip.sum_comp (fun x => w x * f x))
  have hM (a : ι) : M a = Z - M a := by
    have h := reindex (bit a)
    simp only [bit_flip, mul_sub, mul_one, Finset.sum_sub_distrib] at h
    exact h.symm
  have hT : T = Z - M i - M j - M k + P i j + P i k + P j k - T := by
    have h := reindex (fun x => bit i x * bit j x * bit k x)
    simp only [bit_flip] at h
    have expand (x : ι → Bool) : w x * ((1 - bit i x) * (1 - bit j x) * (1 - bit k x)) =
        w x - w x * bit i x - w x * bit j x - w x * bit k x +
          w x * (bit i x * bit j x) + w x * (bit i x * bit k x) +
          w x * (bit j x * bit k x) - w x * (bit i x * bit j x * bit k x) := by ring
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
    exact h.symm
  by_cases hz : Z = 0
  · simp [hz]
  have half (a : ι) : M a / Z = 1 / 2 := by
    apply (div_eq_iff hz).mpr
    linarith [hM a]
  rw [half, half, half]
  field_simp
  linarith [hT, hM i, hM j, hM k]

private abbrev TriangleEdge := {e : Fin 3 × Fin 3 // e.1 < e.2}

private abbrev wedge (i j : TriangleEdge) : Prop :=
  i ≠ j ∧ (i.val.1 = j.val.1 ∨ i.val.1 = j.val.2 ∨
    i.val.2 = j.val.1 ∨ i.val.2 = j.val.2)

private noncomputable def triangleEnergy (x : TriangleEdge → Bool) : ℝ := by
  classical
  exact (∑ i : TriangleEdge, ∑ j : TriangleEdge,
    if wedge i j then (-1 : ℝ) * bit i x * bit j x else 0) / (2 * ((3 : ℕ) : ℝ)) +
    ∑ i : TriangleEdge, (1 / 3 : ℝ) * bit i x

private def e01 : TriangleEdge := ⟨(0, 1), by decide⟩
private def e02 : TriangleEdge := ⟨(0, 2), by decide⟩
private def e12 : TriangleEdge := ⟨(1, 2), by decide⟩

private theorem sum_triangle (f : TriangleEdge → ℝ) :
    (∑ i, f i) = f e01 + f e02 + f e12 := by
  classical
  have huniv : (Finset.univ : Finset TriangleEdge) = {e01, e02, e12} := by
    decide +kernel
  rw [huniv]
  have h01 : e01 ∉ ({e02, e12} : Finset TriangleEdge) := by decide
  have h02 : e02 ∉ ({e12} : Finset TriangleEdge) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_singleton]
  ring

private theorem triangleEnergy_flip (x : TriangleEdge → Bool) :
    triangleEnergy (configFlip x) = triangleEnergy x := by
  classical
  unfold triangleEnergy
  simp only [sum_triangle, bit_flip]
  have h00 : ¬ wedge e01 e01 := by decide
  have h11 : ¬ wedge e02 e02 := by decide
  have h22 : ¬ wedge e12 e12 := by decide
  have h01 : wedge e01 e02 := by decide
  have h02 : wedge e01 e12 := by decide
  have h10 : wedge e02 e01 := by decide
  have h12 : wedge e02 e12 := by decide
  have h20 : wedge e12 e01 := by decide
  have h21 : wedge e12 e02 := by decide
  simp only [ite_eq_right h00, ite_eq_right h11, ite_eq_right h22, ite_eq_left h01, ite_eq_left h02, ite_eq_left h10,
    ite_eq_left h12, ite_eq_left h20, ite_eq_left h21, Nat.cast_ofNat]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  classical
  have hs := h 3 (by decide) (fun _ _ => -1) (fun _ => 1 / 3) (by intros; rfl)
  have hthird := fun i j k : TriangleEdge =>
    cumulant_of_flip (fun x => Real.exp (triangleEnergy x))
      (fun x => congrArg Real.exp (triangleEnergy_flip x)) i j k
  have hnot : 0 ≤ (-1 : ℝ) := (hs (fun i j k => (hthird i j k).le)).1 e01 e02
  norm_num at hnot
