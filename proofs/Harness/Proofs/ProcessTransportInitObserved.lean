import Harness.Proofs.ProcessTransportInitJournal
import Harness.Proofs.ProcessTransportCursorLift
import Harness.Proofs.ProcessTransportBioProjection
import Harness.Proofs.Guarantees.AuthorizeSetup
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (serviceArrival serviceUser tlsSetupBefore)
open _root_.Harness.Spec.ServiceSecurity (SetupOp slotCpu)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet setupAppend serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n t a b i j f ra len : Nat} {cfg : FilterConfig}
  {z : Socket} {s u v : Slot.CPU} {arg : Word} {op : SetupOp} {ops tail : List SetupOp}

inductive ObjectCall : SetupOp → Nat → Word → Prop where
  | stream : ObjectCall .stream 0x1ebaa 0x100160130
  | config : ObjectCall .config 0x1f26f 0x1001602c0
  | roots : ObjectCall .roots 0x260f5 0x100160390

theorem ObjectCall.pc (c : ObjectCall op f arg) : op.fn.pc = f := by cases c <;> rfl

theorem ObjectCall.input (c : ObjectCall op f arg) (eq : gpr u 7 = arg) :
    op.input u := by cases c <;> exact eq

theorem ObjectCall.success (c : ObjectCall op f arg) (v : Slot.CPU) :
    op.success v := by cases c <;> trivial

theorem ObjectCall.observed (kind : ObjectCall op f arg) (call : Caller s u f ra arg)
    (result : Complete u v len) (na : n < a) (ab : a < b)
    (entry : Boundary r (k+a) u) (last : Boundary r (k+b) v)
    (arrived : serviceArrival r (k+a-1) f = true)
    (returning : serviceUser r (k+b-1) = true) :
    tlsSetupBefore r (k+b+1) (k+n) [op] := by
  have atEntry : Bio.Projection (Slot.cpu r (k+a)) u :=
    ⟨entry.rip,fun idx lt => entry.gpr idx lt,entry.bytes⟩
  have sp : stackPtr (Slot.cpu r (k+b)) = stackPtr v := last.liftGpr 4
  refine ⟨k+a-1,k+b-1,by omega,by omega,by omega,?_,?_,returning,?_,?_,?_,?_,True.intro⟩
  · rw [kind.pc]
    exact arrived
  · rw [show k+a-1+1 = k+a by omega]
    exact kind.input ((entry.liftGpr 7).trans call.argEq)
  · rw [show k+b-1+1 = k+b by omega]
    exact serviceUser_iff.mpr last.user
  · rw [show k+a-1+1 = k+a by omega,show k+b-1+1 = k+b by omega]
    exact last.liftIp.trans (result.ip.trans atEntry.top.symm)
  · rw [show k+a-1+1 = k+a by omega,show k+b-1+1 = k+b by omega]
    exact sp.trans (result.sp.trans (congrArg (· + 8) atEntry.sp.symm))
  · exact kind.success _

def JournalProgress (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (s : Slot.CPU) (dest : Nat) (ops : List SetupOp) : Prop :=
  (JournalQuiet r start t ∧ PostCalls r start t) ∨
    ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧
      Stage s u dest ∧ tlsSetupBefore r (k+m+1) (k+n) ops

theorem JournalProgress.next (first : JournalProgress start r k n t cfg z s i ops)
    (second : ∀ {m u}, JournalLinked start r k m t cfg z u → Secure.Setup.State u i →
      JournalProgress start r k m t cfg z u j tail) :
    JournalProgress start r k n t cfg z s j (ops ++ tail) := by
  rcases first with done | ⟨a,u,na,mid,one,h⟩
  · exact .inl done
  rcases second mid one.state with done | ⟨b,v,ab,last,two,g⟩
  · exact .inl done
  exact .inr ⟨b,v,Nat.lt_trans na ab,last,one.join two,setupAppend h g (by omega) (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
