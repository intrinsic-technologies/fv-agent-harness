import Kernel.Proofs.RunGuardAdminAdoption
import Kernel.Proofs.NicAdminAttrJoint
import Kernel.Proofs.NicExecCommandStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem adminFromFeatures (hb : Booted pin w e b)
    (next : ∀ {p l a t i x r}, Ramfs.Returned w e sig b p l a → 62 ≤ t →
      t+10+Paging.cost ≤ l → AdminPrefix w e sig b i x → UserRun.TableFrame b x →
      NicExec.Admin.Start w e sig b t a.cpu.GPR r i x →
      Resume.Plan e sig (Assembly.Tick w e sig b) i x (Assembly.Slice.AtAdminReport w e sig b)) :
    Assembly.Slice.AdminPath w e sig b := by
  intro i x j z armed
  apply armed.fromAttributes hb
  intro l d u a reply _ok attrs
  apply ((attrs.adoption hb).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicQuiet s.1)).bind
  intro k c out
  rcases out with bad | good
  · have path := bad.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
      fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
    have pre := attrs.toAdminPrefix.read hb path
    exact bad.caller.rejectAttributes hb pre bad.watch.cursor bad.recovering bad.pc bad.sp
      bad.zero bad.saved bad.tail
  have pre := attrs.toAdminPrefix.quiet hb good.path
  obtain ⟨tables,p,q,m,t,ret,lo,hi,report,saved⟩ :=
    attrs.caller.afterMac good.path good.ready good.fixed good.stack
  have caller : NicExec.Queue.AtCaller w e sig b t m.cpu.GPR 2 k c :=
    ⟨good.ready,report,attrs.caller.files.nic hb.1 good.fixed,attrs.caller.ramfs.nic hb.1 good.fixed,
      pre.before,good.strings.ready attrs.caller.strings,good.tx,good.mac,good.prior,good.clear,
      good.events attrs.ring,good.admin,good.aenq,good.tail,good.off,saved,good.counters⟩
  have start : NicExec.Admin.Start w e sig b t m.cpu.GPR x.cpu.GPR k c :=
    ⟨caller,good.flag,good.marks,good.pc,good.sp,good.bp,good.saved,reply.bp,good.r12,reply.base,
      good.equal,report.session.nonzero,good.idle.early,
      by rw [good.dev]; exact attrs.produced,
      by rw [good.dev]; exact attrs.watch.active,
      by rw [good.dev]; exact attrs.watch.ready,
      by rw [good.dev]; exact attrs.enabled,
      good.head,good.clean⟩
  exact next ret lo hi pre tables start

end Kernel.Proofs.Direct.RunGuardCold
