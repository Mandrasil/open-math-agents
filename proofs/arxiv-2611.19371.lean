import OMAStatements.S_arxiv_2611_19371
import Mathlib

open Order
open Prod.Lex
open OMA.S_arxiv_2611_19371

lemma mem_rothe_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    toLex (i, j) ∈ rothe w ↔ toLex (i, w.symm j) ∈ inversions w := by
  simp [rothe, inversions, and_comm]

lemma mem_inversions_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (i k : Fin n) :
    toLex (i, k) ∈ inversions w ↔ toLex (i, w k) ∈ rothe w := by
  simp [rothe, inversions, and_comm]

lemma toLex_le_toLex_iff {α β : Type*} [LinearOrder α] [LinearOrder β] (a₁ a₂ : α) (b₁ b₂ : β) :
    toLex (a₁, b₁) ≤ toLex (a₂, b₂) ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ ≤ b₂) :=
  Prod.Lex.le_iff

lemma lt_of_lt_of_rothe_le {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n)
    (h_rothe : toLex (q, p) ∈ upperBounds (rothe w))
    {x y : Fin n} (hqx : q < x) (hxy : x < y) : w x < w y := by
  by_contra hle
  have hlt : w y < w x := by
    rcases lt_or_eq_of_le (not_lt.mp hle) with h1 | h2
    · exact h1
    · exfalso
      exact hxy.ne (w.injective h2.symm)
  have h_inv : toLex (x, y) ∈ inversions w := by
    simp [inversions, hxy, hlt]
  have h_rot : toLex (x, w y) ∈ rothe w := by
    rwa [← mem_inversions_iff]
  have h_le := h_rothe h_rot
  rw [toLex_le_toLex_iff] at h_le
  rcases h_le with hx | ⟨hx, _⟩
  · omega
  · omega

lemma le_iff_le_of_rothe_le {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n)
    (h_rothe : toLex (q, p) ∈ upperBounds (rothe w))
    {x y : Fin n} (hqx : q < x) (hqy : q < y) : w x ≤ w y ↔ x ≤ y := by
  constructor
  · intro hle
    rcases lt_or_ge y x with hlt | hge
    · have hlt_w := lt_of_lt_of_rothe_le w q p h_rothe hqy hlt
      omega
    · exact hge
  · intro hle
    rcases le_iff_lt_or_eq.mp hle with hlt | rfl
    · exact (lt_of_lt_of_rothe_le w q p h_rothe hqx hlt).le
    · exact le_rfl

lemma lt_of_lt_of_inversions_le {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n)
    (h : toLex (q, w.symm p) ∈ upperBounds (inversions w))
    {x y : Fin n} (hqx : q < x) (hxy : x < y) : w x < w y := by
  by_contra hle
  have hlt : w y < w x := by
    rcases lt_or_eq_of_le (not_lt.mp hle) with h1 | h2
    · exact h1
    · exfalso
      exact hxy.ne (w.injective h2.symm)
  have h_inv : toLex (x, y) ∈ inversions w := by
    simp [inversions, hxy, hlt]
  have h_le := h h_inv
  rw [toLex_le_toLex_iff] at h_le
  rcases h_le with hx | ⟨hx, _⟩
  · omega
  · omega

lemma le_iff_le_of_inversions_le {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n)
    (h_inv : toLex (q, w.symm p) ∈ upperBounds (inversions w))
    {x y : Fin n} (hqx : q < x) (hqy : q < y) : w x ≤ w y ↔ x ≤ y := by
  constructor
  · intro hle
    rcases lt_or_ge y x with hlt | hge
    · have hlt_w := lt_of_lt_of_inversions_le w q p h_inv hqy hlt
      omega
    · exact hge
  · intro hle
    rcases le_iff_lt_or_eq.mp hle with hlt | rfl
    · exact (lt_of_lt_of_inversions_le w q p h_inv hqx hlt).le
    · exact le_rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨h_mem, h_le⟩
    refine ⟨(mem_rothe_iff w q p).mp h_mem, fun a ha => ?_⟩
    have ha_eq : a = toLex ((ofLex a).1, (ofLex a).2) := rfl
    set i := (ofLex a).1
    set k := (ofLex a).2
    have ha' : toLex (i, k) ∈ inversions w := ha
    have h_rot : toLex (i, w k) ∈ rothe w := (mem_inversions_iff w i k).mp ha'
    have h_rot_le := h_le h_rot
    rw [toLex_le_toLex_iff] at h_rot_le
    rw [ha_eq, toLex_le_toLex_iff]
    rcases h_rot_le with hi | ⟨h_iq, hwk⟩
    · exact Or.inl hi
    · right
      refine ⟨h_iq, ?_⟩
      subst h_iq
      have hq_k : i < k := by
        simp only [inversions] at ha'
        exact ha'.1
      have hq_sp : i < w.symm p := by
        simp only [rothe] at h_mem
        exact h_mem.2
      have h_le_iff := (le_iff_le_of_rothe_le w i p h_le hq_k hq_sp).mp
      have hwk' : w k ≤ w (w.symm p) := by
        simpa using hwk
      exact h_le_iff hwk'
  · rintro ⟨h_mem, h_le⟩
    refine ⟨(mem_rothe_iff w q p).mpr h_mem, fun a ha => ?_⟩
    have ha_eq : a = toLex ((ofLex a).1, (ofLex a).2) := rfl
    set i := (ofLex a).1
    set j := (ofLex a).2
    have ha' : toLex (i, j) ∈ rothe w := ha
    have h_inv : toLex (i, w.symm j) ∈ inversions w := (mem_rothe_iff w i j).mp ha'
    have h_inv_le := h_le h_inv
    rw [toLex_le_toLex_iff] at h_inv_le
    rw [ha_eq, toLex_le_toLex_iff]
    rcases h_inv_le with hi | ⟨h_iq, h_sj⟩
    · exact Or.inl hi
    · right
      refine ⟨h_iq, ?_⟩
      subst h_iq
      have hq_sj : i < w.symm j := by
        simp only [rothe] at ha'
        exact ha'.2
      have hq_sp : i < w.symm p := by
        simp only [inversions] at h_mem
        exact h_mem.1
      have h_le_iff := (le_iff_le_of_inversions_le w i p h_le hq_sj hq_sp).mpr
      have h_wsj := h_le_iff h_sj
      simpa using h_wsj
