import Kernel.Proofs.FlowCertTransportEarlyLinkReport
import Kernel.Proofs.NicBarLinkDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkRoute
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r : Regs} {start dis : Nat} {up : Bool}

theorem linkFinishKept (hb : Booted pin w e b) (pre : LinkDrain.Begin w e sig b start dis h up i x)
    (tx : EgressRun.BeforeTx e sig b i x) (queues : LinkDrain.Queues x)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (regs : AdminRegs x.nic.cfg x.cpu.external) (marks : DmaRun.Markers x.cpu.external) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (LinkRoute.End w e sig b r i x) := by
  apply (linkTicksKept b (lastDrainKept hb.2.1 pre)).bind
  rintro k z ⟨out,path⟩
  obtain ⟨hist,off⟩ := out.history hb tx mac zero path
  have seg := Segment.pass out.toPass path
  have stk := (out.keep 4 (by decide) (by decide)).trans sp
  have tail : (memLoad z.cpu.external 0x62a9e0 16).toNat ≤ 11 := by rw [out.tail]; exact bound
  have rx := out.rx pre.rx
  rcases out.result with failure | ⟨ok,_⟩
  · apply (linkOfflineKept hb out.ready rx hist.tx off failure stk
      (by rw [out.frequency]; exact nz) (out.caller saved) tail).weaken
    exact fun done => LinkRoute.End.prepend seg done
  obtain ⟨q,t,l,sample⟩ := out.sample hb pre.rx tx queues ok
  apply (publishOnlineKept sample hb out.ready.toReady ok hist.mac off).plan.bind
  intro n a online
  obtain ⟨sp',saved',bound'⟩ := online.caller stk (out.caller saved) tail
  have live := LinkRoute.published hb rx (keepIdle pre.settled.state.idle out.same) (out.admin regs)
    (marks.frame (LinkDisable.acq out.mem)) online
  have pub : Segment w e sig k z n a :=
    ⟨online.path.map (fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩),online.fields,
      DmaRun.publish_frame online.out⟩
  apply (linkJumpKept hb live online.status online.out.ready online.out.rip sp' saved' bound').plan.weaken
  exact fun done => LinkRoute.End.prepend (seg.trans pub) done

end Kernel.Proofs.Direct.NetRun.Early
