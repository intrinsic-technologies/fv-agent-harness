import Harness.Proofs.ProcessTransportCursorSilent

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PacketFilter Kernel.Spec.Layout Kernel.Spec.PageTable Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessSlotTransport (WindowMapped Agree ExecClear)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {j l k n m t : Nat} {s u : Slot.CPU} {cfg : FilterConfig} {z : Socket}

structure Boundary (r : KernelRun) (j : Nat) (s : Slot.CPU) : Prop where
  user : User r.state j 0
  clear : ExecClear (r.state j).cpu
  root : (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 0
  mapped : WindowMapped Slot.pages 0 (r.state j).cpu.external
  agree : Agree 0 (knownAt s.RIP) s (r.state j)

theorem Boundary.interrupt (h : Boundary r j s) (next : Next r.state 0 j l)
    (regs : ResumesAs (r.state j).cpu (r.state l).cpu)
    (flags : (r.state l).cpu.RFLAGS = expectedNmiSavedRflags (r.state j).cpu)
    (mem : Unchanged 0 (r.state j) (r.state l)) (clear : ExecClear (r.state l).cpu) :
    Boundary r l s := by
  obtain ⟨_,ip,gprs,_,fp,_,_,_,_,_,_,sys⟩ := regs
  have old := h.agree.regs
  have same : (r.state l).cpu.RFLAGS = (r.state j).cpu.RFLAGS := by
    rw [flags,expectedNmiSavedRflags,h.clear.repeatClear]
    rfl
  refine ⟨next.stop,clear,sys.2.1.trans h.root,
    fun v hv => (mem.mappings _ _ _).mp (h.mapped v hv),
    ⟨⟨old.rip.trans ip.symm,?_,?_,?_,old.mxcsr.trans fp.2.2.1.symm⟩,?_⟩⟩
  · intro g
    rw [gprs]
    exact old.gpr g
  · intro i tracked
    rw [same]
    exact old.flags i tracked
  · intro g
    rw [fp.1]
    exact old.xmm g
  · intro v hv
    exact (h.agree.bytes v hv).trans
      (mem.bytes _ (userByteAddress_in_slot (h.mapped v hv)) (fun a => a)).symm

structure Linked (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket) (s : Slot.CPU) :
    Prop extends Boundary r (k+n) s, AtCut r k n cfg z where
  bound : k+n ≤ t

theorem Linked.interrupt (h : Linked r k n t cfg z s) (ok : FramesFromService r t)
    (next : Next r.state 0 (k+n) (k+m)) (bound : k+m ≤ t) (span : k+m = k+n+2)
    (miss : ¬ Call _root_.Harness.Spec.Runtime.large r.state 0 (k+n))
    (regs : ResumesAs (r.state (k+n)).cpu (r.state (k+m)).cpu)
    (flags : (r.state (k+m)).cpu.RFLAGS = expectedNmiSavedRflags (r.state (k+n)).cpu)
    (mem : Unchanged 0 (r.state (k+n)) (r.state (k+m)))
    (clear : ExecClear (r.state (k+m)).cpu) : Linked r k m t cfg z s := by
  have off : serviceUser r (k+n+1) = false :=
    Bool.eq_false_iff.mpr fun user => next.away _ (by omega) (by omega)
      (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp user)
  exact ⟨h.toBoundary.interrupt next regs flags mem clear,
    h.toAtCut.away ok h.user off next.away (by omega) bound (fun call => False.elim (miss call)),
    bound⟩

theorem Linked.finish (h : Linked r k n t cfg z s) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered t) (first : k = userStart r t) (endAt : k+n = t) : WireFromTls r t :=
  h.toAtCut.finish kernel cov first h.bound (fun _ lo hi => by omega)

variable [zone : SiteScope]

theorem Linked.retire (h : Linked r k n t cfg z s) (ok : FramesFromService r t)
    (lt : k+n < t) (edge : CertStep s u) (dest : Boundary r (k+n+1) u) :
    Linked r k (n+1) t cfg z u :=
  ⟨dest,h.toAtCut.ordinary ok lt h.user edge h.agree.regs.rip dest.agree.regs.rip,by omega⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
