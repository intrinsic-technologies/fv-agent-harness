import Harness.Proofs.Guarantees.TlsJournalSpec
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ServiceObservableLibDispatch
import Harness.Proofs.ProcessTransportCursorBoundary

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open _root_.Harness.Spec.Headline (mbedCode mbedPc mbedReturn serviceUser)
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (SetupOp slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsPending)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def LowDuring (r : KernelRun) (i m : Nat) : Prop :=
  ∀ j, i ≤ j → j < m → serviceUser r j = true →
    (slotCpu r j).RIP.toNat < 0x100004c6e

def CleanLow (r : KernelRun) (i m : Nat) : Prop :=
  ∀ j, i ≤ j → j < m → serviceUser r j = true →
    (slotCpu r j).RIP.toNat < 0x100004c6e ∧ (slotCpu r j).RIP ≠ pcAt 0x90

def FillOrigin (r : KernelRun) (k j : Nat) : Prop :=
  ∃ (n : Nat) (s : Slot.CPU) (top : Nat) (read : Bool), k ≤ n ∧ n ≤ j ∧
    Boundary r n s ∧ Secure.Library.Primitive s top read ∧
    ∀ q, n ≤ q → q ≤ j → serviceUser r q = true → ¬ mbedCode (slotCpu r q).RIP

def SetupSafe (f : SecureForeign) : Prop :=
  f ≠ .mbedtls_ssl_init ∧ f ≠ .mbedtls_ssl_setup ∧
    f ≠ .mbedtls_ssl_free ∧ f ≠ .mbedtls_ssl_set_bio

def NoReset (r : KernelRun) (k i m : Nat) : Prop :=
  ∀ j, i ≤ j → j < m → serviceUser r j = true →
    (¬ mbedCode (slotCpu r j).RIP ∧ ((slotCpu r j).RIP = pcAt 0x90 → FillOrigin r k j)) ∨
    ∃ h f, i ≤ h ∧ h < j ∧ InLibrary r k h (h+1) f ∧
      ¬ CallbackSite (stackTop (slotCpu r (h+1))) ∧ SetupSafe f ∧ TlsPending r h j ∧
      ∀ x, h < x → x ≤ j → serviceUser r x = true → CallbackSite (slotCpu r x).RIP

def BeforeBio (r : KernelRun) (k b c : Nat) : Prop :=
  ∃ h l, b ≤ h ∧ h+1 < l ∧ l ≤ c ∧ CleanLow r b h ∧
    InLibrary r k h (h+1) .mbedtls_ssl_set_hostname ∧
    ¬ CallbackSite (stackTop (slotCpu r (h+1))) ∧
    TlsPending r h (l-1) ∧ mbedReturn (slotCpu r (h+1)) (slotCpu r l) ∧
    serviceUser r l = true ∧
    (∀ x, h < x → x < l → serviceUser r x = true → CallbackSite (slotCpu r x).RIP) ∧
    CleanLow r l c ∧ (slotCpu r h).RIP ≠ pcAt 0x90

def ActiveSetup (r : KernelRun) (k m : Nat) : Prop :=
  ArenaBefore r k m ∧
  ∃ a b c handoff, k ≤ a ∧ a+1 < b ∧ b ≤ c ∧ c < handoff ∧ handoff ≤ m ∧
    InLibrary r k a (a+1) .mbedtls_ssl_setup ∧
    ¬ CallbackSite (stackTop (slotCpu r (a+1))) ∧
    TlsPending r a (b-1) ∧ mbedReturn (slotCpu r (a+1)) (slotCpu r b) ∧
    serviceUser r b = true ∧ SetupOp.setup.success (slotCpu r b) ∧
    InLibrary r k c (c+1) .mbedtls_ssl_set_bio ∧
    ¬ CallbackSite (stackTop (slotCpu r (c+1))) ∧ BeforeBio r k b c ∧
    ∃ d, c+1 < d ∧ d ≤ handoff ∧ TlsPending r c (d-1) ∧
      mbedReturn (slotCpu r (c+1)) (slotCpu r d) ∧ serviceUser r d = true ∧
      (∀ x, c < x → x < d → serviceUser r x = true → CallbackSite (slotCpu r x).RIP) ∧
      NoReset r k d m ∧ (slotCpu r c).RIP ≠ pcAt 0x90

variable {r : KernelRun} {k i l m : Nat} {f : SecureForeign}

theorem LowDuring.join (left : LowDuring r i l) (right : LowDuring r l m) :
    LowDuring r i m := by
  intro j lo hi
  rcases Nat.lt_or_ge j l with h | h
  · exact left j lo h
  · exact right j h hi

theorem CleanLow.empty : CleanLow r i i := by
  intro j lo hi
  exact False.elim (Nat.not_lt_of_le lo hi)

theorem CleanLow.join (left : CleanLow r i l) (right : CleanLow r l m) :
    CleanLow r i m := by
  intro j lo hi
  rcases Nat.lt_or_ge j l with h | h
  · exact left j lo h
  · exact right j h hi

theorem CleanLow.low (h : CleanLow r i m) : LowDuring r i m :=
  fun j lo hi user => (h j lo hi user).1

theorem NoReset.empty : NoReset r k i i := by
  intro j lo hi
  exact False.elim (Nat.not_lt_of_le lo hi)

theorem NoReset.join (left : NoReset r k i l) (le : i ≤ l) (right : NoReset r k l m) :
    NoReset r k i m := by
  intro j lo hi user
  rcases Nat.lt_or_ge j l with h | h
  · exact left j lo h user
  rcases right j h hi user with ordinary | ⟨n,g,ln,rest⟩
  · exact .inl ordinary
  · exact .inr ⟨n,g,Nat.le_trans le ln,rest⟩

theorem NoReset.ofNonMbed
    (below : ∀ j, i ≤ j → j < m → serviceUser r j = true → ¬ mbedCode (slotCpu r j).RIP)
    (clear : ∀ j, i ≤ j → j < m → serviceUser r j = true →
      (slotCpu r j).RIP = pcAt 0x90 → FillOrigin r k j) : NoReset r k i m :=
  fun j lo hi user => .inl ⟨below j lo hi user, clear j lo hi user⟩

theorem NoReset.low (h : CleanLow r i m) : NoReset r k i m := by
  apply NoReset.ofNonMbed
  · intro j lo hi user inside
    simp only [mbedCode,mbedPc,Bool.and_eq_true,decide_eq_true_eq] at inside
    exact Nat.not_le_of_gt (h j lo hi user).1 inside.1
  · intro j lo hi user hit
    exact False.elim ((h j lo hi user).2 hit)

theorem NoReset.call (invoked : InLibrary r k i (i+1) f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1)))) (allowed : SetupSafe f)
    (pending : TlsPending r i (m-1))
    (region : ∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
    (src : (slotCpu r i).RIP ≠ pcAt 0x90) : NoReset r k i m := by
  intro j lo hi _
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst j
    exact .inl ⟨invoked.caller,fun hit => False.elim (src hit)⟩
  · exact .inr ⟨i,f,Nat.le_refl _,lt,invoked,outer,allowed,
      fun x ix xj => pending x ix (Nat.le_trans xj (by omega)),
      fun x ix xj => region x ix (Nat.lt_of_le_of_lt xj hi)⟩

theorem ActiveSetup.advance (h : ActiveSetup r k i) (le : i ≤ m)
    (seg : NoReset r k i m) : ActiveSetup r k m := by
  obtain ⟨a,b,c,n,ka,ab,bc,cn,ni,setup,outer,pending,back,user,success,bio,out,first,
    d,cd,dn,live,ret,atRet,region,prior,src⟩ := h.2
  exact ⟨h.1.mono le,a,b,c,n,ka,ab,bc,cn,Nat.le_trans ni le,setup,outer,pending,back,user,success,
    bio,out,first,d,cd,dn,live,ret,atRet,region,prior.join (Nat.le_trans dn ni) seg,src⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
