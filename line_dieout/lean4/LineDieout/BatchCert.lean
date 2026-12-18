/-
  Verified batch certificate checker for finite ranges [start, start + certs.length).
  Zero sorry, zero native_decide in this module!
-/
import LineDieout.Certify

namespace LineDieout

def dieOutList : List Nat := [1, 2, 6, 14, 15, 18, 19, 23, 24]

def isDieOutN (n : Nat) : Bool :=
  n == 1 || n == 2 || n == 6 || n == 14 || n == 15 || n == 18 || n == 19 || n == 23 || n == 24

theorem isDieOutN_iff_mem (n : Nat) : isDieOutN n = true ↔ n ∈ dieOutList := by
  simp [isDieOutN, dieOutList, or_assoc]

inductive CertKind
  | dies (padW h t : Nat)
  | periodic (padW h t₀ p : Nat)
  | fleet (padW h t₀ : Nat) (M dx dy : Int)

def checkEntry (n : Nat) : CertKind → Bool
  | .dies padW h t => isDieOutN n && checkDiesOut n padW h t
  | .periodic padW h t₀ p => (!isDieOutN n) && checkPeriodic n padW h t₀ p
  | .fleet padW h t₀ M dx dy => (!isDieOutN n) && checkFleet n padW h t₀ M dx dy

theorem checkEntry_sound (n : Nat) (c : CertKind) (hok : checkEntry n c = true) :
    diesOut (lineConfig n) ↔ isDieOutN n = true := by
  cases c with
  | dies padW h t =>
    simp only [checkEntry, Bool.and_eq_true] at hok
    exact ⟨fun _ => hok.1, fun _ => checkDiesOut_sound n padW h t hok.2⟩
  | periodic padW h t₀ p =>
    simp only [checkEntry, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hsurv : survives (lineConfig n) := checkPeriodic_sound n padW h t₀ p hok.2
    exact ⟨fun hd => False.elim (hsurv hd), fun ht => by rw [hok.1] at ht; exact Bool.noConfusion ht⟩
  | fleet padW h t₀ M dx dy =>
    simp only [checkEntry, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hsurv : survives (lineConfig n) := checkFleet_sound n padW h t₀ M dx dy hok.2
    exact ⟨fun hd => False.elim (hsurv hd), fun ht => by rw [hok.1] at ht; exact Bool.noConfusion ht⟩

def checkRange : Nat → List CertKind → Bool
  | _, [] => true
  | n, c :: cs => checkEntry n c && checkRange (n + 1) cs

theorem checkRange_sound (start : Nat) (cs : List CertKind) (hok : checkRange start cs = true) :
    ∀ n : Nat, start ≤ n → n < start + cs.length → (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  induction cs generalizing start with
  | nil => intro n h1 h2; simp at h2; omega
  | cons c cs ih =>
    simp only [checkRange, Bool.and_eq_true] at hok
    intro n h1 h2
    by_cases heq : n = start
    · subst heq; exact checkEntry_sound n c hok.1
    · exact ih (start + 1) hok.2 n (by omega) (by simp at h2; omega)

end LineDieout
