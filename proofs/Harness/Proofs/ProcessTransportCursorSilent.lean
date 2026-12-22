import Harness.Proofs.ProcessTransportCursorDelivery
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessWire (NoBell bellStep)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open JobChannel.CoreTransfer JobChannel.Gate JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n m t j l : Nat} {cfg : FilterConfig} {z : Socket}

theorem noSubmission (ok : FramesFromService r t) (start : User r.state j 0)
    (gap : Away r.state 0 j l) (le : l ≤ t)
    (other : Call _root_.Harness.Spec.Runtime.large r.state 0 j → nr r.state j ≠ 34) :
    NoBell r j l := by
  intro d lo hi
  apply Classical.byContradiction
  intro bell
  obtain ⟨a,posted,eq,_⟩ := bellStep ok (by omega : d < t) bell
  have original := posted.in_gap start gap (by omega) (by omega)
  rw [← original] at other
  exact other posted.request.2.1 posted.request.2.2.2.1

theorem AtCut.away (h : AtCut r k n cfg z) (ok : FramesFromService r t)
    (user : User r.state (k+n) 0) (off : serviceUser r (k+n+1) = false)
    (gap : Away r.state 0 (k+n) (k+m)) (le : n ≤ m) (bound : k+m ≤ t)
    (other : Call _root_.Harness.Spec.Runtime.large r.state 0 (k+n) → nr r.state (k+n) ≠ 34) :
    AtCut r k m cfg z := by
  refine h.interval le ?_ (noSubmission ok user gap bound other)
  intro i lo hi
  apply Quiet.of_inactive
  by_cases atStart : n = i
  · exact .inr (atStart ▸ off)
  · exact .inl (Bool.eq_false_iff.mpr fun u =>
      gap (k+i) (by omega) (by omega) (serviceUser_iff.mp u))

theorem AtCut.otherCall (h : AtCut r k n cfg z) (ok : FramesFromService r t)
    (call : Call _root_.Harness.Spec.Runtime.large r.state 0 (k+n))
    (other : nr r.state (k+n) ≠ 34)
    (gap : Away r.state 0 (k+n) (k+m)) (le : n ≤ m) (bound : k+m ≤ t) :
    AtCut r k m cfg z :=
  ⟨h.toRecorded.interval le (quietCall call gap),
    (noSubmission ok ⟨call.1,call.2.1⟩ gap bound (fun _ => other)).same (by omega)
      |>.trans h.frames⟩

theorem AtCut.parked (h : AtCut r k n cfg z) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered t) (first : k = userStart r t) (bound : k+n ≤ t)
    (user : User r.state (k+n) 0) (gap : Away r.state 0 (k+n) t)
    (other : Call _root_.Harness.Spec.Runtime.large r.state 0 (k+n) → nr r.state (k+n) ≠ 34) :
    WireFromTls r t :=
  h.finish kernel cov first bound
    (noSubmission (_root_.Harness.Proofs.ProcessKernel.frames kernel cov)
      user gap (Nat.le_refl _) other)

variable [zone : SiteScope]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] {s u : X86.State σ}

theorem CertStep.quiet (step : CertStep s u)
    (src : s.RIP = (r.state j).cpu.RIP) (dst : u.RIP = (r.state (j+1)).cpu.RIP) :
    Quiet r j := by
  obtain ⟨op,rip,_,_,_,low,no⟩ := step.certified
  constructor
  · exact Bool.eq_false_iff.mpr fun bad => no.1 (dst.trans (arrival_iff.mp bad).2.2)
  · have addr : (pcAt op.off).toNat = 0x100000000 + op.off := by
      change ((0x100000000 : BitVec 64) + BitVec.ofNat 64 op.off).toNat = _
      rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,show (0x100000000 : BitVec 64).toNat = 0x100000000 by rfl] <;> omega
    have early : mbedPc (r.state j).cpu.RIP = false := by
      rw [← src,rip,mbedPc,addr]
      have lt : ¬ (_root_.Harness.Spec.ServiceSlot.pcAt ServiceSite.libraryStart).toNat ≤ 0x100000000 + op.off := by
        change ¬ 0x100004c6e ≤ _
        omega
      rw [decide_eq_false lt,Bool.false_and]
    rw [callbackEntry,early,Bool.and_false]

theorem AtCut.ordinary (h : AtCut r k n cfg z) (ok : FramesFromService r t)
    (lt : k+n < t) (user : User r.state (k+n) 0) (step : CertStep s u)
    (src : s.RIP = (r.state (k+n)).cpu.RIP) (dst : u.RIP = (r.state (k+n+1)).cpu.RIP) :
    AtCut r k (n+1) cfg z :=
  ⟨h.toRecorded.interval (Nat.le_succ _) (by
     intro i lo hi
     have : i = n := by omega
     subst i
     exact step.quiet src dst),
    (sameAtUser ok lt user.1).trans h.frames⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
