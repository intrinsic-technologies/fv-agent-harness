import Harness.Proofs.ProcessCoreEmissions
import Harness.Proofs.ProcessTransportCursorPrefix
import Harness.Proofs.ProcessTransportConnectSyscalls
import Harness.Proofs.ServiceSecureTrace
import Kernel.Proofs.ProcessSwitchServiceResume

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Proofs.Direct.ProcessSwitch (ServiceCallResume ServiceResumeAt)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessSlotTransport (Agree CodeAt ExecClear)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {j l k n m t i : Nat} {s u : Slot.CPU}
  {cfg : FilterConfig} {z : Socket}

structure ServiceView (r : KernelRun) (k n : Nat) : Prop
    extends JobChannel.HTTPS.Agent.ProcessCore.CoreView r k n where
  backed : ∀ i j, k ≤ j → j ≤ k+n → User r.state j i →
    ∀ p, (Kernel.Spec.Layout.c6iMetalLayout.slotRange i).contains p →
      (PhysicalMemory.read (r.state j).cpu.external p).isSome
  clock : ∀ i j l, k ≤ j → l ≤ k+n →
    Call _root_.Harness.Spec.Runtime.large r.state i j → Next r.state i j l →
    nr r.state j = 32 → ClockResult r.env r.state i k j l
  serviceResume : ∀ j l, k ≤ j → l ≤ k+n → Next r.state 0 j l →
    ServiceResumeAt _root_.Harness.Spec.Runtime.large r.env r.signals r.initial 0 j l

abbrev ViewAt (r : KernelRun) (k t : Nat) := ServiceView r k (t-k)

theorem codeAt (pos : Http.Cpu.At s i) {bs : Bytes} (pin : Slice image i bs) : CodeAt s bs := by
  have code := ServiceElf.slice_code pos.mapped pin
  intro d lt
  rw [pos.ip]
  exact (code _ (mem_codeRange _ bs d lt)).2

structure Resumed (r : KernelRun) (j l : Nat) : Prop where
  next : Next r.state 0 j l
  restore : ServiceCallResume r.state 0 j l
  clear : ExecClear (r.state l).cpu

structure Entered (r : KernelRun) (j t : Nat) (s : Slot.CPU) : Prop where
  call : Call _root_.Harness.Spec.Runtime.large r.state 0 j
  pc : (r.state (j+1)).cpu.GPR[1] = s.RIP + 2
  later : Away r.state 0 j t ∨ ∃ l, l ≤ t ∧ Resumed r j l

def Dispatches (r : KernelRun) (k t : Nat) : Prop :=
  ∀ {a : Slot.CPU} {j}, k ≤ j → j < t → Boundary r j a → CodeAt a [15,5] →
    Entered r j t a ∨ Interrupted r j t

def physicalEnv (r : KernelRun) (k t : Nat) : Secure.Environment Slot.Mem where
  external := fun _ _ _ => False
  syscall := fun a b => ∃ j l, k ≤ j ∧ l ≤ t ∧ Boundary r j a ∧
    Call _root_.Harness.Spec.Runtime.large r.state 0 j ∧ Next r.state 0 j l ∧ Boundary r l b

theorem Resumed.boundary (resume : Resumed r j l) (view : ViewAt r k t)
    (lo : k ≤ j) (hi : l ≤ t) {ptr : BitVec 64} {len : Nat}
    (back : SlotReturn 0 r.state j l s u ptr len) : Boundary r l u := by
  have ord := resume.next.order
  have root := view.root 0 l (by omega) (by omega) resume.next.stop
  have regs := back.agree.regs
  exact ⟨resume.next.stop,resume.clear,root,back.mapped,
    ⟨⟨regs.rip,regs.gpr,fun i hit => regs.flags i ⟨hit.1,rfl⟩,regs.xmm,regs.mxcsr⟩,
      back.agree.bytes⟩⟩

theorem Linked.issueQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (dispatch : Dispatches r k t) (code : CodeAt s [15,5]) (site : CallbackSite s.RIP) :
    WireFromTls r t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧ Entered r (k+m) t s ∧ NoSend r (k+n) (k+m) :=
  h.retryQuiet p (P := fun j => Entered r j t s)
    (fun j lo hi atJ => dispatch (by omega) hi atJ code) site

theorem Linked.issue (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (dispatch : Dispatches r k t) (code : CodeAt s [15,5]) :
    WireFromTls r t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧ Entered r (k+m) t s :=
  h.retry p (P := fun j => Entered r j t s)
    (fun j lo hi atJ => dispatch (by omega) hi atJ code)

theorem Linked.nonSend (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (entry : Entered r (k+n) t s) (other : nr r.state (k+n) ≠ 34) :
    WireFromTls r t ∨
      ∃ m, n < m ∧ k+m ≤ t ∧ Resumed r (k+n) (k+m) ∧ AtCut r k m cfg z := by
  rcases entry.later with gap | ⟨d,hi,back⟩
  · exact .inl (h.toAtCut.parked p.kernel p.cov p.first h.bound h.user gap (fun _ => other))
  · have ord := back.next.order
    have eq : k+(d-k) = d := by omega
    have ret : Resumed r (k+n) (k+(d-k)) := by rw [eq]; exact back
    exact .inr ⟨d-k,by omega,by omega,ret,
      h.toAtCut.otherCall p.frames entry.call other ret.next.away (by omega) (by omega)⟩

theorem Entered.reply (entry : Entered r (k+n) t s) (before : Boundary r (k+n) s)
    (ret : Resumed r (k+n) (k+m)) (bound : k+m ≤ t) (after : Boundary r (k+m) u) :
    (physicalEnv r k t).syscall s u :=
  ⟨k+n,k+m,by omega,bound,before,entry.call,ret.next,after⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
