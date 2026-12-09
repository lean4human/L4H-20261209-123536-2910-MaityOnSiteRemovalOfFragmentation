import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped Matrix Kronecker BigOperators

abbrev MaitySpin := Fin 3
abbrev MaityWord (L : ℕ) := Fin L → MaitySpin
abbrev MaitySiteMatrix := Matrix MaitySpin MaitySpin ℂ
abbrev MaityBondMatrix := Matrix (Fin 9) (Fin 9) ℂ
abbrev MaityChainMatrix (L : ℕ) := Matrix (MaityWord L) (MaityWord L) ℂ

abbrev MaityEdge (L : ℕ) := {p : Fin L × Fin L // p.1.val + 1 = p.2.val}

/-- The two-site basis is in lexicographic order, with `(a, b)` at index `3*a + b`. -/
def maityBondTensor (A B : MaitySiteMatrix) : MaityBondMatrix :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

/-- Embed a bond on an oriented adjacent pair, with the identity on its complement. -/
noncomputable def maityAdjacentBond {L : ℕ} (h : MaityBondMatrix) (e : MaityEdge L) :
    MaityChainMatrix L :=
  let Rest := {k : Fin L // k ≠ e.val.1 ∧ k ≠ e.val.2} → MaitySpin
  Matrix.of fun x y =>
    h (finProdFinEquiv (x e.val.1, x e.val.2)) (finProdFinEquiv (y e.val.1, y e.val.2)) *
      (1 : Matrix Rest Rest ℂ) (fun k => x k) (fun k => y k)

noncomputable def maityOnSiteTensor (L : ℕ) (A : MaitySiteMatrix) : MaityChainMatrix L :=
  Matrix.of fun x y => ∏ k, A (x k) (y k)

/-- The unital complex star algebra of the open-chain bonds in the standard basis. -/
noncomputable def maityBondAlgebra (L : ℕ) (h : MaityBondMatrix) :
    StarSubalgebra ℂ (MaityChainMatrix L) :=
  StarAlgebra.adjoin ℂ (Set.range (maityAdjacentBond (L := L) h))

def maityReducingProjection {L : ℕ} (A : StarSubalgebra ℂ (MaityChainMatrix L))
    (Q : MaityChainMatrix L) : Prop :=
  Qᴴ = Q ∧ Q * Q = Q ∧ ∀ B ∈ A, Commute Q B

/-- Sector projectors are minimal among the nonzero orthogonal reducing projections. -/
def maityMinimalSector {L : ℕ} (A : StarSubalgebra ℂ (MaityChainMatrix L))
    (Q : MaityChainMatrix L) : Prop :=
  maityReducingProjection A Q ∧ Q ≠ 0 ∧
    ∀ R, maityReducingProjection A R → R ≠ 0 → R * Q = R → R = Q

/-- One fixed spin-1 bond and one fixed on-site similarity work at every open length. -/
def wishpool_target_prop : Prop :=
  ∃ (h : MaityBondMatrix) (G K : MaitySiteMatrix),
    G * K = 1 ∧ K * G = 1 ∧ Gᴴ * G ≠ 1 ∧
    let h' := maityBondTensor G G * h * maityBondTensor K K
    ∀ L : ℕ, 2 ≤ L →
      (∀ e : MaityEdge L, maityOnSiteTensor L G * maityAdjacentBond h e *
        maityOnSiteTensor L K = maityAdjacentBond h' e) ∧
      (∃ Q : Fin (2 ^ L) → MaityChainMatrix L,
        (∀ i, maityMinimalSector (maityBondAlgebra L h) (Q i)) ∧
          Pairwise (fun i j => Q i * Q j = 0)) ∧
      (∀ Q, maityMinimalSector (maityBondAlgebra L h) Q → Q.rank ≤ 2 ^ L) ∧
      maityBondAlgebra L h' = ⊤
