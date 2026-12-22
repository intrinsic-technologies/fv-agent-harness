import Kernel.Proofs.FlowCertTransportEarlyLinkLast
import Kernel.Proofs.NicBarLinkDisable

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkPoll
open NicExec.Queue (PostedRss)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {start : Nat} {r : Regs} {R : Resume.Post}

theorem linkAfterRssKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (post : PostedRss w e sig b r i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (groups : x.nic.dev.ctrl.groups ≠ 0) (paid : x.nic.dev.ctrl.credits = 16)
    (tx : EgressRun.BeforeTx e sig b i x)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) k z
      (AfterRss w e sig b start x k z) := by
  have pre := LinkPoll.Initial.ofRss post bp nz groups paid tx history
  apply (linkPlanKept he pre).weaken
  intro j y out
  obtain ⟨_,_,_,_,link⟩ := post.cut
  exact ⟨out,post.fields.trans out.string,(out.keep 4 (by decide) (by decide)).trans pre.sp,
    (out.keep 5 (by decide) (by decide)).trans pre.bp,(out.keep 15 (by decide) (by decide)).trans link.ring,
    (out.keep 14 (by decide) (by decide)).trans pre.bar,out.rx link.rx,out.tx hb post.history.tx⟩

theorem linkTicksKept (b : PlatformState)
    (path : Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x R) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x
      (fun j y => R j y ∧ Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y) := by
  have tracked := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x)
    path (.zero _ _) (fun edge check prior =>
      ⟨(Assembly.Tick.nicRead (b := b) check.logged.1).replay,prior.snoc edge check.logged⟩)
  exact tracked.map fun _ _ _ _ _ p => p.1.relabel (.nicRead p.1.logged.1)

end Kernel.Proofs.Direct.NetRun.Early
