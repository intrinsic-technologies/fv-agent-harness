import Kernel.Proofs.HighCopyIngressNetRxSent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.NetRun (Ledger GuardStep ClockCut PidRun)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalEntry Carry Transfer)
open Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {ip : Addr} {o : StepObs}

structure RxGuardTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  actual : traceWith e sig b k = a
  covered : CoveredPrefix e sig b k
  edge : Edge e sig k a c o
  tick : RxCallTick w e sig b j k a c o
  state : RxCallState w e sig b j k a
  paired : RxPaired w e sig b k a c o
  priv : a.cpu.CPL = 0
  guard : GuardStep w e sig b k
  clock : ClockCut e sig b (k+1) c
  pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)
  carry : Carry VisitInvariant w e sig b k a → Carry VisitInvariant w e sig b (k+1) c

theorem RxSentTick.advance (hb : Booted pin w e b)
    (edge : Edge e sig k a c o) (s : RxSentTick w e sig b j k a c o)
    (atK : traceWith e sig b k = a) (cv : CoveredPrefix e sig b k)
    (state : RxCallState w e sig b j k a) (ledger : Ledger w e sig b k)
    (held : Retained w (traceWith e sig b) (obsWith e sig b) k) :
    RxGuardTick w e sig b j k a c o ∧ RxCallState w e sig b j (k+1) c ∧
    Ledger w e sig b (k+1) ∧ Retained w (traceWith e sig b) (obsWith e sig b) (k+1) := by
  obtain ⟨_,next,out⟩ := edge.actual atK cv
  subst a c o
  have words := RxCallTick.words hb.1 s.1
  have guards := RxCallTick.guard hb edge s.1 state ledger s.2.1 s.2.2
  have post := state.next hb edge s.1
  exact ⟨⟨rfl,cv,edge,s.1,state,RxCallTick.paired hb.1 s.1,words.priv.1,(guards held).1,
    post.visit.calibrated.cut,words.pid,fun h =>
      ⟨(guards h.1).2,RxCallTick.preserve hb edge s.1 state.run h.2⟩⟩,
    post,ledger.advance (guards held).1,(guards held).2⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
