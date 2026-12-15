-- trureturing-ref: 521e2bd77bf159c8600d3ccd9bd2bdc880ad3f1f
import Mathlib
import D5.S3.StatisticalMechanics.TwoStarGhsSignNecessityRefutation

theorem wishpool_disproof : ¬ (by
  classical
  exact
    ∀ n : ℕ, 0 < n →
      let Edge := { endpoints : Fin n × Fin n // endpoints.1 < endpoints.2 }
      let Config := Edge → Bool
      let isWedge (i j : Edge) : Prop :=
        i ≠ j ∧
          (i.val.1 = j.val.1 ∨ i.val.1 = j.val.2 ∨
           i.val.2 = j.val.1 ∨ i.val.2 = j.val.2)
      ∀ (interaction : Edge → Edge → ℝ) (field : Edge → ℝ),
        (∀ i j : Edge, isWedge i j → interaction i j = interaction j i) →
        let indicator (i : Edge) (x : Config) : ℝ := if x i then 1 else 0
        let hamiltonian (x : Config) : ℝ :=
          (Finset.univ.sum fun i : Edge =>
            Finset.univ.sum fun j : Edge =>
              if isWedge i j then interaction i j * indicator i x * indicator j x else 0) /
            (2 * (n : ℝ)) +
          (Finset.univ.sum fun i : Edge => field i * indicator i x)
        let weight (x : Config) : ℝ := Real.exp (hamiltonian x)
        let partitionFunction : ℝ := Finset.univ.sum weight
        let expect (f : Config → ℝ) : ℝ :=
          (Finset.univ.sum fun x : Config => weight x * f x) / partitionFunction
        let marginal (i : Edge) : ℝ := expect (indicator i)
        let pairMoment (i j : Edge) : ℝ :=
          expect (fun x => indicator i x * indicator j x)
        let ursell (i j k : Edge) : ℝ :=
          expect (fun x => indicator i x * indicator j x * indicator k x) -
            marginal i * pairMoment j k -
            marginal j * pairMoment i k -
            marginal k * pairMoment i j +
            2 * marginal i * marginal j * marginal k
        (∀ i j k : Edge, ursell i j k ≤ 0) →
          (∀ i j : Edge, 0 ≤ interaction i j) ∧ (∀ i : Edge, 0 ≤ field i)) :=
  D5.S3.StatisticalMechanics.TwoStarGhsSignNecessityRefutation.result
