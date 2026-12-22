import Harness.Proofs.ProcessTransportCursorLibrary
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open Kernel.Spec.Machine (stackTop stackPtr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j k n t : Nat} {f : SecureForeign} {s u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket}

theorem InLibrary.enter (first : FirstUser r.state k) (key : Main.bootKey r k ≠ none)
    (lo : k ≤ i) (entry : serviceArrival r i f.pc = true)
    (caller : ¬ mbedCode (r.state i).cpu.RIP) (args : mbedArguments f (slotCpu r (i+1)))
    (here : mbedCode (r.state (i+1)).cpu.RIP)
    (returnSite : stackTop (slotCpu r (i+1)) ≠ pcAt ServiceSite.connect) :
    InLibrary r k i (i+1) f := by
  refine ⟨first,key,lo,Nat.lt_succ_self _,entry,caller,args,?_,here,returnSite⟩
  intro a lt le _ ret
  obtain rfl : a = i+1 := by omega
  have bad := ret.2
  generalize stackPtr (slotCpu r (i+1)) = x at bad
  have eq : x + 0 = x + 8 := (BitVec.add_zero x).trans bad
  exact (by decide : (0 : BitVec 64) ≠ 8) ((BitVec.add_right_inj x).mp eq)

theorem Linked.libraryGuest (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (lib : TlsLibraryContractAt r t) (pending : InLibrary r k i (k+n) f)
    (online : z.phase = .online) (lt : k+n < t) (dest : Boundary r (k+n+1) u)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (dst : u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock) :
    SameTransport s u ∧ bioArguments (slotCpu r (i+1)) (Slot.cpu r (k+n+1)) ∧
    ((NoSend r (k+n) (k+n+1) ∧ Linked r k (n+1) t cfg z u) ∨
      (callbackEntry r (k+n) = true ∧
        Linked r k (n+1) t cfg (offer z (callbackData r (k+n))) u)) := by
  obtain ⟨same,args,step⟩ := h.library p lib pending online lt dest outer dst
  refine ⟨same.trans (fun x _ => (dest.bytes x).symm),args,?_⟩
  rcases step with ⟨no,last⟩ | ⟨hit,last⟩
  · exact .inl ⟨no,dest,last.toAtCut,last.bound⟩
  · exact .inr ⟨hit,dest,last.toAtCut,last.bound⟩

theorem InLibrary.throughCallback {b c : Nat} (h : InLibrary r k i j f)
    (start : b = j+1) (ord : b ≤ c) (path : NoSend r b c)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (back : mbedCode (r.state c).cpu.RIP) : InLibrary r k i c f := by
  refine ⟨h.first,h.key,h.lo,by have := h.before; omega,h.entry,h.caller,h.args,
    ?_,back,h.returnSite⟩
  intro a lo hi user ret
  by_cases before : a ≤ j
  · exact h.pending a lo before user ret
  have site : CallbackSite (slotCpu r a).RIP := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact path.region a (by omega) lt user
    · exact librarySite back
  exact outer (ret.1 ▸ site)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
