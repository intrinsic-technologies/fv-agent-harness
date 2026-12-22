import Harness.Proofs.ProcessTransportAppHandshakeCalls
import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportCursorPending
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu SetupOp)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i j n m l : Nat} {s a u v : Slot.CPU} {op : SetupOp}

theorem Call.sampleInput (c : Call s a u i j op) (atU : Boundary r n u) :
    op.input (slotCpu r n) := by
  have reg := atU.projection.regs 7 (by decide)
  have args := c.input
  rcases c.selected with rfl | rfl | rfl | rfl
  · exact reg.trans args
  · refine ⟨reg.trans args.1,Eq.trans ?_ args.2⟩
    apply memLoad_congr
    intro b _
    unfold memByte
    rw [atU.projection.bytes]
  · exact reg.trans args
  · exact reg.trans args

theorem Call.sampleSuccess (c : Call s a u i j op) (atV : Boundary r m v)
    (ok : op.success v) : op.success (slotCpu r m) := by
  have pr : Bio.Projection v (slotCpu r m) :=
    ⟨atV.projection.rip.symm,fun g lt => (atV.projection.regs g lt).symm,
      fun x => (atV.projection.bytes x).symm⟩
  have reg := pr.regs 0 (by decide)
  have lo := congrArg (fun x : Word => x.setWidth 32) reg.symm
  rcases c.selected with rfl | rfl | rfl | rfl
  · exact lo.trans ok
  · exact lo.trans ok
  · exact fun zero => ok (reg.trans zero)
  · refine ⟨fun zero => ok.1 (reg.trans zero),?_⟩
    have source := pr.source ok.2
    rw [reg] at source
    exact source

theorem Call.top (c : Call s a u i j op) (atU : Boundary r n u) :
    Kernel.Spec.Machine.stackTop (slotCpu r n) = pcAt j := by
  obtain ⟨q,_⟩ := c.point.toPoint.push c.push
  exact atU.projection.top.trans q.bank.top

theorem Call.enter (c : Call s a u i j op) (p : Horizon r k t)
    (key : Main.bootKey r k ≠ none) (lo : k ≤ n) (hi : n < t)
    (atU : Boundary r (n+1) u) (arrive : serviceArrival r n op.fn.pc = true)
    (ip : (r.state n).cpu.RIP = a.RIP) :
    InLibrary r k n (n+1) op.fn ∧
    ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (n+1))) := by
  have info := _root_.Harness.Proofs.ProcessCut.start r t
  rw [← p.first] at info
  have first := info.2.resolve_right (fun eq => Nat.ne_of_lt (Nat.lt_of_le_of_lt lo hi) eq.1)
  have caller : ¬ mbedCode (r.state n).cpu.RIP := by rw [ip,c.point.rip]; exact c.caller
  have args : mbedArguments op.fn (slotCpu r (n+1)) :=
    ⟨c.tls,.inr (.inl ⟨op,rfl,c.sampleInput atU⟩)⟩
  have code : mbedCode (r.state (n+1)).cpu.RIP := by
    rw [← atU.agree.regs.rip,c.push.rip]
    exact c.code
  have away : ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (n+1))) := by
    rw [c.top atU]
    exact c.outer
  refine ⟨InLibrary.enter first key lo arrive caller args code ?_,away⟩
  intro eq
  apply away
  rw [eq]
  decide

theorem Call.observed (c : Call s a u i j op) (lo : l ≤ n) (later : n < m)
    (atU : Boundary r (n+1) u) (atV : Boundary r (m+1) v)
    (arrive : serviceArrival r n op.fn.pc = true) (before : serviceUser r m = true)
    (ret : LibraryReturn op.fn u v) (ok : op.success v) :
    tlsSetupBefore r (m+1+1) l [op] := by
  have sp : Kernel.Spec.Machine.stackPtr (slotCpu r (n+1)) =
      Kernel.Spec.Machine.stackPtr u := atU.projection.sp
  have back := atV.projection.rip.trans (ret.back.1.trans atU.projection.top.symm)
  have stack := atV.projection.sp.trans (ret.back.2.trans (congrArg (· + 8) sp.symm))
  exact ⟨n,m,lo,later,Nat.lt_succ_self _,arrive,c.sampleInput atU,before,
    serviceUser_iff.mpr atV.user,back,stack,c.sampleSuccess atV ok,trivial⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
