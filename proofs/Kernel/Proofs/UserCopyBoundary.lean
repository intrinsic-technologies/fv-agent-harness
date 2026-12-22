import Kernel.Proofs.Direct
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.AwsInterruptProfile
import Kernel.Spec.Guarantees.UserCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev lm := KernelLinkMap.pinned

def Spill (sp p : Addr) : Prop :=
  (UserCopy.kernelStack c6iMetalLayout).contains p ∧ p.toNat < sp.toNat

def AllowedIn (sp p : Addr) : Prop :=
  (∃ r ∈ UserCopy.transferBuffers lm, r.contains p) ∨
  ((UserCopy.kernelStack c6iMetalLayout).contains p ∧ sp.toNat + 8 ≤ p.toNat ∧
    p.toNat < sp.toNat + 8 + UserCopy.stackWindow)

def Target (sp q len : Addr) : Prop :=
  ∀ p : Addr, q.toNat ≤ p.toNat → p.toNat < q.toNat + len.toNat → AllowedIn sp p

def Out (a : PlatformState) (i : Fin 16) (p : Addr) : Prop :=
  ∃ off < (regRcx a.cpu).toNat,
    userByteAddress a.cpu.external i ((regRsi a.cpu).toNat + off) true p

def In (a : PlatformState) (p : Addr) : Prop :=
  (regRsi a.cpu).toNat ≤ p.toNat ∧ p.toNat < (regRsi a.cpu).toNat + (regRcx a.cpu).toNat ∧
    AllowedIn (regRsp a.cpu) p

def Logged (e : PlatformEnv) (sig : SignalSchedule) (a : PlatformState)
    (P : Addr → Prop) : Check := fun k x _ _ =>
  ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) →
    (Spill (regRsp a.cpu) p ∨ awsInterruptProfile.nmiStack.contains p) ∨ P p

def Run (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState)
    (P : Addr → Prop) : Prop :=
  ∀ t, k ≤ t →
    (∃ j c, Span e sig (Logged e sig a P) k a j c ∧ j ≤ t ∧
      (regRsp c.cpu).toNat = (regRsp a.cpu).toNat + 8) ∨
    ∃ c, Span e sig (Logged e sig a P) k a t c

def NoEntry (pc : Addr) : Prop :=
  pc ≠ lm.rxCopyEntryPc ∧ pc ≠ lm.copyFromUserPc ∧ pc ≠ lm.copyStrFromUserPc

def Site (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState)
    (i : Fin 16) : Prop :=
  (a.cpu.RIP = lm.rxCopyEntryPc →
    regRdi a.cpu = Transport.proc lm i ∧ Run e sig k a (Out a i)) ∧
  (a.cpu.RIP = lm.copyFromUserPc ∨ a.cpu.RIP = lm.copyStrFromUserPc → Run e sig k a (In a))

def Active (s : TraceStates) (i : Fin 16) (k : Nat) : Prop :=
  ∃ d < k, UserCopy.dispatched lm s d (k-1) i

def Boundary (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop :=
  let s := traceWith e sig b
  (s k).cpu.CPL = 0 →
    ∃ i, Site e sig k (s k) i ∧ ((s k).cpu.RIP = lm.rxCopyEntryPc → Active s i k)

def Coverage : Prop :=
  ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    (∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) → (traceWith e sig b k).cpu.CPL = 0 →
      Boundary e sig b k

variable {e : PlatformEnv} {sig : SignalSchedule} {a b : PlatformState}
  {s : TraceStates} {k t : Nat} {i : Fin 16} {P : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Site.other (h : NoEntry a.cpu.RIP) : Site e sig k a i :=
  ⟨fun eq => (h.1 eq).elim,fun hit => (h.2.2 (hit.resolve_left h.2.1)).elim⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.start (priv : (s k).cpu.CPL = 0) (pc : (s k).cpu.RIP = lm.blockedRetryPc)
    (arg : regRdi (s k).cpu = Transport.proc lm i) : Active s i (k+1) := by
  refine ⟨k,Nat.lt_succ_self _,by omega,priv,pc,arg,?_⟩
  intro r lo hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.current (h : Active s i k) (priv : (s k).cpu.CPL = 0)
    (pc : (s k).cpu.RIP ≠ lm.blockedRetryPc) :
    ∃ d < k, UserCopy.dispatched lm s d k i := by
  obtain ⟨d,lt,_,ring,atD,arg,kept⟩ := h
  refine ⟨d,lt,Nat.le_of_lt lt,ring,atD,arg,?_⟩
  intro j lo hi
  rcases Nat.lt_or_eq_of_le hi with smaller | rfl
  · exact kept j lo (by omega)
  · exact ⟨priv,pc⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.next (h : Active s i k) (priv : (s k).cpu.CPL = 0)
    (pc : (s k).cpu.RIP ≠ lm.blockedRetryPc) : Active s i (k+1) := by
  obtain ⟨d,lt,hist⟩ := h.current priv pc
  exact ⟨d,by omega,hist⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Boundary.ofSite (atK : traceWith e sig b k = a) (site : Site e sig k a i)
    (active : Active (traceWith e sig b) i k) : Boundary e sig b k := by
  subst a
  exact fun _ => ⟨i,site,fun _ => active⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Boundary.other (atK : traceWith e sig b k = a) (skip : NoEntry a.cpu.RIP) :
    Boundary e sig b k := by
  subst a
  exact fun _ => ⟨0,.other skip,fun hit => (skip.1 hit).elim⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem nmi {p : Addr} (h : NmiFrameBytes awsInterruptProfile p) :
    awsInterruptProfile.nmiStack.contains p := by
  change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at h
  exact ⟨Nat.le_trans (by decide) h.1,h.2⟩

end Kernel.Proofs.Direct.CopyGuard
