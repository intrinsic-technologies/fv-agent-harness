import Harness.Proofs.ProcessTransportInitThroughSpec
import Harness.Proofs.ProcessTransportCursorPending
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTransportAppEntryStack
import Harness.Proofs.ProcessOfferStackEntry
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ProcessTlsEntrySpCall
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (serviceArrival mbedCode mbedArguments)
open _root_.Harness.Spec.ServiceSecurity (slotCpu SetupOp)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open _root_.Harness.Proofs.ProcessScrub (ServiceCallThrough Regular AtCall)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i n j l f ra : Nat}
    {s a u : Slot.CPU} {arg : Word} {op : SetupOp}

inductive TraceTarget : Nat → Nat → Word → Prop where
  | stream : TraceTarget 0x13d4 0x13e0 0x100160130
  | config : TraceTarget 0x13e0 0x13ec 0x1001602c0
  | roots : TraceTarget 0x13ec 0x13f8 0x100160390

inductive TraceObjectCall : SetupOp → Nat → Word → Prop where
  | stream : TraceObjectCall .stream 0x1ebaa 0x100160130
  | config : TraceObjectCall .config 0x1f26f 0x1001602c0
  | roots : TraceObjectCall .roots 0x260f5 0x100160390

theorem TraceObjectCall.pc (c : TraceObjectCall op f arg) : op.fn.pc = f := by cases c <;> rfl

theorem TraceObjectCall.input (c : TraceObjectCall op f arg) (eq : gpr u 7 = arg) :
    op.input u := by cases c <;> exact eq

theorem Pointer.observation (h : Pointer s a j arg) (push : Pushed a u f (pcAt ra))
    (kind : TraceObjectCall op f arg) (site : TlsEntrySp.Direct j ra)
    (sp : stackPtr s = 0x103fef930)
    (before : Boundary r l a) (after : Boundary r (l+1) u) :
    TlsEntrySp.Observation r l := by
  have bank : QueueProof.ApplicationBank op.fn u := by cases kind <;> exact True.intro
  have target : u.RIP = pcAt op.fn.pc := by rw [kind.pc]; exact push.rip
  intro k' stop fn reached
  refine TlsEntrySp.Observation.exempt
    (TlsEntrySp.Call.start before after h.point.rip push (h.sp.trans sp) site)
    (bank.arrival after target) ?_ reached
  intro g hit
  have eq : pcAt op.fn.pc = pcAt g.pc :=
    (after.projection.rip.trans target).symm.trans (arrival_iff.mp hit).2.2
  have addr : pcAt op.fn.pc ∈ [pcAt 0x1ebaa, pcAt 0x1f26f, pcAt 0x260f5] := by
    cases kind <;> decide
  rw [eq] at addr
  cases g <;> first | decide | exact absurd addr (by decide)

theorem Pointer.entered (h : Pointer s a j arg) (push : Pushed a u f (pcAt ra))
    (kind : TraceObjectCall op f arg) (target : TraceTarget i ra arg)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (kl : k ≤ l) (low : j < 0x4c6e)
    (before : Boundary r l a) (after : Boundary r (l+1) u) :
    InLibrary r k l (l+1) op.fn ∧
      ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (l+1))) := by
  have entry := h.call push
  have arrived : serviceArrival r l op.fn.pc = true := by
    rw [kind.pc]
    exact arrival_iff.mpr ⟨serviceUser_iff.mpr before.user,serviceUser_iff.mpr after.user,
      after.agree.regs.rip.symm.trans push.rip⟩
  have caller : ¬ mbedCode (r.state l).cpu.RIP := by
    rw [← before.agree.regs.rip,h.point.rip]
    intro code
    have lower : 0x100004c6e ≤ (pcAt j).toNat := by
      simp only [mbedCode,_root_.Harness.Spec.Headline.mbedPc,Bool.and_eq_true,decide_eq_true_eq] at code
      exact code.1
    change 0x100004c6e ≤ (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat at lower
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat] at lower
    omega
  have args : mbedArguments op.fn (slotCpu r (l+1)) :=
    ⟨by cases kind <;> decide,
      .inr (.inl ⟨op,rfl,kind.input ((after.liftGpr 7).trans entry.argEq)⟩)⟩
  have code : mbedCode (r.state (l+1)).cpu.RIP := by
    rw [← after.agree.regs.rip,push.rip]
    cases kind <;> unfold mbedCode <;> decide
  have outer : ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (l+1))) := by
    have top : Kernel.Spec.Machine.stackTop (slotCpu r (l+1)) = pcAt ra :=
      after.projection.top.trans entry.frame.bank.top
    rw [top]
    cases target <;> decide
  exact ⟨InLibrary.enter run.first key kl arrived caller args code
    (fun eq => outer (by rw [eq]; decide)),outer⟩

theorem Pointer.traceCall (h : Pointer s a j arg) (push : Pushed a u f (pcAt ra))
    (edge : ServiceStep a u) (kind : TraceObjectCall op f arg) (target : TraceTarget i ra arg)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (one : ServiceCallThrough) (kn : k ≤ n) (nt : n ≤ t) (here : Boundary r n s)
    (state : Secure.Setup.State s i) (sp : stackPtr s = 0x103fef930)
    (site : TlsEntrySp.Direct j ra := by decide) (low : j < 0x4c6e := by decide)
    (ok : ProtectedOffset j := by decide) :
    ServiceTrace.Through (Regular r k t) (fun b => ¬ AtCall r b) n t fun m =>
      ∃ l, n ≤ l ∧ l+1 = m ∧ Boundary r m u ∧ InLibrary r k l m op.fn ∧
        ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (l+1))) := by
  have src : s.RIP.toNat < 0x100004c6e := by
    rw [state.rip]; cases target <;> decide
  refine ServiceTrace.Through.bind
    (one run.horizon run.view run.forms h.edge (AppEntry.protectedAt h.point.rip ok)
      (.still h.mem) src kn nt here (fun _ dest => TlsEntrySp.Observation.offset dest h.point.rip low)) ?_
  rintro m nm mt _ ⟨_,_,_,_,mid⟩
  have small : a.RIP.toNat < 0x100004c6e := by
    rw [h.point.rip]
    change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat < _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  refine ServiceTrace.Through.bind
    (one run.horizon run.view run.forms edge (AppEntry.protectedAt push.rip
      (by cases kind <;> decide)) (AppEntry.privatePush h.point.toPoint push)
      small (Nat.le_trans kn nm) mt mid
      (fun pre post => h.observation push kind site sp pre post)) ?_
  rintro b _ bt _ ⟨l,ml,rfl,pre,post⟩
  exact .inr ⟨l+1,Nat.le_refl _,bt,.empty,l,Nat.le_trans nm ml,rfl,post,
    h.entered push kind target run key (by omega) low pre post⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
