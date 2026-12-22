import Harness.Proofs.ProcessTransportAppHandshakeCalls
import Harness.Proofs.ProcessOfferStackEntry
import Harness.Proofs.ProcessTlsEntrySpCall
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open QueueProof (PostBase StartHistory ApplicationBank)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {n i j : Nat} {s a u root v : Slot.CPU} {op : SetupOp}

structure Caller (root s : Slot.CPU) : Prop where
  base : PostBase root
  sp : stackPtr s = 0x103fef930
  history : gpr s 3 = 0 → StartHistory root s

theorem Caller.initial (sp : stackPtr s = 0x103fef930)
    (upper : Upper s (stackPtr s + 24) (Secure.startBank root (pcAt 0x1af5)))
    (loc : stackPtr s + 80 = Http.Cpu.stackBuf root)
    (base : stackPtr root + 8 = Http.Cpu.stackBuf root)
    (clear : memLoad s.external Secure.verifiedAddr 8 ≠ 1) : Caller root s :=
  ⟨.ofAddress base (by rw [← loc,sp] <;> rfl),sp,fun _ => ⟨upper,loc,clear⟩⟩

theorem Caller.next (h : Caller root s) (p : Secure.Setup.State s i)
    (d : Secure.Setup.Continuing s v) : Caller root v :=
  ⟨h.base,d.sp.trans h.sp,fun _ => (h.history p.bx).continueSetup p d⟩

theorem Caller.approved (h : Caller root s) (sp : stackPtr v = stackPtr s)
    (done : gpr v 3 = 1) : Caller root v := by
  refine ⟨h.base,sp.trans h.sp,?_⟩
  intro zero
  rw [done] at zero
  contradiction

theorem Call.direct (c : Call s a u i j op) : TlsEntrySp.Direct i j := by
  rcases c.site with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> decide

theorem Call.bank (c : Call s a u i j op) (h : Caller root s) : ApplicationBank op.fn u := by
  obtain ⟨_,before⟩ := c.before
  have here := h.next before (Secure.Setup.Saved.same c.move.mem c.sp).cont
  rcases c.site with ⟨rfl,rfl,rfl⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · exact ApplicationBank.handshake h.base (here.history c.point.bx) c.point c.push
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem Call.observation {k : Nat} (c : Call s a u i j op) (h : Caller root s)
    (pre : Boundary r n a) (post : Boundary r (n+1) u)
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (arena : ArenaBefore r k n)
    (history : PostHistory r k n) :
    TlsEntrySp.Observation r n :=
  TlsEntrySp.Observation.afterPost
    (TlsEntrySp.Call.start pre post c.point.rip c.push (c.sp.trans h.sp) c.direct)
    ((c.bank h).arrival post c.push.rip) first arena history post c.push.rip
    (by rcases c.selected with rfl | rfl | rfl | rfl <;> decide)

theorem Caller.returned (h : Caller root s) (c : Call s a u i j op)
    (result : LibraryReturn op.fn u v) : Caller root v := by
  obtain ⟨_,p⟩ := c.before
  exact h.next p (c.resume result).2.cont

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
