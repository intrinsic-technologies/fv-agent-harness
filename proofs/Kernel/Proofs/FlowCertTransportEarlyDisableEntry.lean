import Kernel.Proofs.FlowCertTransportEarlyLinkTicks
import Kernel.Proofs.FlowCertTransportEarlyGroups

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkDisable
open FlowCert (disableReq FeatureEntry)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

early_guard FlowCert.disableGuard

variable {start : Nat} {up : Bool}

theorem disableEntryKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x2092b0) (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (r14 : b.cpu.GPR[14] = 0xa8000040) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 17 i b
      (fun _ c => FeatureEntry w e disableReq b c) :=
  featureEntryKept he h (Checked.FlowCert.disableGuard pc sp bp r14) (by decide) (by decide) (by decide)

theorem disableEnterKept (hb : Booted pin w e b) (pre : LinkDisable.Start w e sig b start h up i x) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 17 i x
      (LinkDisable.Entered w e sig b start h up i x) := by
  have plan := disableEntryKept (i := i) (sig := sig) hb.2.1 pre.ready.toReady
    pre.pc pre.sp pre.bp pre.bar
  apply ((pcHistory plan).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ step => step.relabel (.nicGuarded step.logged.1))).weaken
  rintro j y ⟨path,lo,entry⟩
  have part := LinkDisable.caller entry path
  obtain ⟨word,freq,counters⟩ := LinkDisable.preserve part hb.1
  have quiet : Span e sig (NicExec.Quiet w e sig) i x j y :=
    path.map fun _ _ _ _ _ s => s.1.1
  obtain ⟨ctrl,credits⟩ := pre.paid.state.throughQuiet quiet
  obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb pre.tx pre.mac pre.zero
    (path.map fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩) (quiet.map fun _ _ _ _ _ s => s.noTx)
  exact ⟨LinkDisable.command entry part pre.ready pre.tail,entry.rsi,entry.cx,entry.dx,entry.bp,
    (entry.regs 14 (by decide) (by decide)).trans pre.bar,
    (entry.regs 15 (by decide) (by decide)).trans pre.base,
    (congrArg BitVec.toNat (entry.regs 3 (by decide) (by decide))).trans pre.bx,
    pre.bound,by rw [freq]; exact pre.nz,pre.rx.quiet quiet counters,hist,zero,
    pre.paid.transfer (pre.paid.toSaved.keep ctrl word) (by omega) credits,ctrl,part⟩

end Kernel.Proofs.Direct.NetRun.Early
