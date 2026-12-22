import Kernel.Proofs.QueueBootLinkWordsCore
import Kernel.Proofs.NicBarDisableBegin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicExec.Queue (CallerSpan callerKept)
open EntryRestore.Handoff (StringStep quietES)
open FlowCert (disableReq disableBytes FeatureEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a c : PlatformState} {start d h i j k n : Nat} {up : Bool}

theorem enterSeat (hb : Booted pin w e b) (pre : Start w e sig b start h up i x)
    (seat : TxSeat x) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 17 i x
      (fun j y => Entered w e sig b start h up i x j y ∧ TxSeat y) := by
  have plan := FlowCert.disableProtected (i := i) (sig := sig) hb.2.1 pre.ready.toReady
    pre.pc pre.sp pre.bp pre.bar
  apply (plan.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ step => ⟨.nicGuarded step.1,step.2⟩)).weaken
  rintro j y ⟨path,lo,entry⟩
  have part := caller entry path
  obtain ⟨word,freq,counters⟩ := preserve part hb.1
  have quiet : Span e sig (NicExec.Quiet w e sig) i x j y :=
    path.map fun _ _ _ _ _ s => s.1.1
  obtain ⟨ctrl,credits⟩ := pre.paid.state.throughQuiet quiet
  obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb pre.tx pre.mac pre.zero
    (path.map fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩) (quiet.map fun _ _ _ _ _ s => s.noTx)
  refine ⟨⟨command entry part pre.ready pre.tail,entry.rsi,entry.cx,entry.dx,entry.bp,
    (entry.regs 14 (by decide) (by decide)).trans pre.bar,
    (entry.regs 15 (by decide) (by decide)).trans pre.base,
    (congrArg BitVec.toNat (entry.regs 3 (by decide) (by decide))).trans pre.bx,
    pre.bound,by rw [freq]; exact pre.nz,pre.rx.quiet quiet counters,hist,zero,
    pre.paid.transfer (pre.paid.toSaved.keep ctrl word) (by omega) credits,ctrl,part⟩,
    seat.keep ctrl.same (part.frame.mono fun q hq => ⟨(txIndices_stable hb.1 hq).1.1,by
      unfold EgressRun.TxIndices Window at hq
      unfold Window
      omega⟩)⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable
