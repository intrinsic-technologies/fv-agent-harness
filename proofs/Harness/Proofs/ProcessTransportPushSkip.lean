import Harness.Proofs.ProcessTransportBioInterior
import Harness.Proofs.ProcessTransportPushIdle
import Harness.Proofs.ProcessTransportCursorPrefix

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {d k n t : Nat} {s root : Slot.CPU} {vs : List CoreTransfer.Word}
  {cfg : FilterConfig} {z : Socket} {j : Nat}

theorem Linked.pushIdle (h : Linked r k n t cfg z s)
    (p : Horizon r k t) (run : Simulates r k t)
    (frame : Launch.Machine.Frame s 0xceb (d+5) (pcAt j :: vs))
    (rd : DataReadable s netState 4)
    (skip : memLoad s.external netState 32 ≠ 2 ∧ memLoad s.external netState 32 ≠ 3)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t cfg z u ∧ InsideBio r (k+n) (k+m) ∧
      Launch.Machine.Frame u j 0 vs ∧ Kept s u ∧ stackPtr u = stackPtr s + 8 ∧
      gpr u 0 = 0 ∧ Binary.Change s u ((stackPtr s).toNat-40) (stackPtr s).toNat := by
  obtain ⟨u,fr,path,saved,sp,zero,delta⟩ := certPushIdle frame rd skip limit safe
  cases path with
  | nil =>
    have impossible := congrArg BitVec.toNat sp
    rw [BitVec.toNat_add,show (8 : CoreTransfer.Word).toNat = 8 by rfl] at impossible
    have := (stackPtr s).isLt
    omega
  | cons edge tail =>
    rcases h.stepBio p run edge with done | ⟨i,lt,first,before⟩
    · exact .inl done
    rcases first.walkBio p run tail with done | ⟨m,le,last,after⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,last,before.join after,fr,saved,sp,zero,delta⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
