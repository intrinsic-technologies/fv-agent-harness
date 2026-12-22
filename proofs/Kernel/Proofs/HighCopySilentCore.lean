import Kernel.Proofs.IngressRunBar
import Kernel.Proofs.IngressRunBootMemory
import Kernel.Proofs.RunGuardAdminPath
import Kernel.Proofs.IngressRunSliceInterval
import Kernel.Proofs.IngressRunMacPrefix
import Kernel.Proofs.UserRunMappedRing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z : PlatformState} {k i j : Nat} {o : StepObs}
open scoped X86.Machine.Hardware

namespace Silent

def Good (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x _ _ => ∀ {b rx y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y →
    PrivateBacked x.cpu.external → AtTick w e rx sig b k x y

class Safe (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Prop where
  good : ∀ {k x z o}, Edge e sig k x z o → P k x z o → Good w e sig k x z o

theorem quiet (q : NicExec.Quiet w e sig k x z o) : Good w e sig k x z o := by
  intro b rx y ctx pre
  refine ⟨?_,fun _ _ l r => ctx.quietEffects pre q l r⟩
  intro user
  rw [q.ring] at user
  contradiction

theorem bar (q : NicBar.Checked w e sig k x z o) : Good w e sig k x z o := by
  rcases q with irq | ⟨_,_,_,ret⟩
  · exact quiet irq.quiet
  intro b rx y ctx pre
  obtain ⟨pc,r,base,site,ip,reg⟩ := ret.site
  obtain ⟨t,issue,_⟩ := ret.bus
  have ready := ret.before.raise (sig k)
  refine ⟨?_,?_⟩
  · intro user
    rw [show x.cpu.CPL = 0 from ret.before.cpu.core.priv] at user
    contradiction
  · intro u v l r
    apply ctx.publicEffects pre issue.step _ _ _ l r
    · refine barIssue site ready ret.clear ?_ ?_ issue.step
      · exact (raised_fields (sig k) x).2.2.2.2.2.1.trans ip
      · rw [view_raise]
        exact reg
    · exact (congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans ready.cpu.free
    · rw [issue.ram]
      exact barKeep site.word _ _

theorem flagPublic {v : BitVec 32} {pc : Addr} {t : BusCpu}
    (site : NicExec.FlagSite pc v) (ready : Live.Ready w e a)
    (clear : ¬ Resume.Pending a) (ip : a.cpu.RIP = pc)
    (left : BusStep e a t) : PublicIssue e a t := by
  letI : Bindings := bindAt e a
  have cpu := ready.cpu.cpuInput clear
  obtain ⟨z,step,book,raw⟩ := site.raw cpu ip
  have eq := RunSecurity.bus_unique (show BusStep e a z from step) left
  subst z
  intro m status same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have fr : Frame Support a.cpu.external m := fun p hp => same p (support_public p hp)
  obtain ⟨u,step',book',raw'⟩ := site.raw (cpu.alternate other fr) ip
  exact ⟨u,step',NicExec.flagReplay (other := other) raw raw' (book.trans book'.symm)
    support_public same rfl rfl⟩

theorem flag {v : BitVec 32} {pc : Addr} (q : NicExec.FlagStep w e sig pc v k x z o) :
    Good w e sig k x z o := by
  rcases q with irq | hit
  · exact quiet irq.quiet
  intro b rx y ctx pre
  obtain ⟨t,issue,_⟩ := hit.service
  have ready := hit.before.raise (sig k)
  have ip := (congrArg View.pc (view_raise (sig k) x)).trans hit.ip
  refine ⟨?_,fun _ _ l r => ctx.publicEffects pre issue.uniform.1
    (flagPublic hit.site ready hit.clear ip issue.uniform.1) ?_ ?_ l r⟩
  · intro user
    rw [hit.ring] at user
    contradiction
  · exact (congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans ready.cpu.free
  · exact issue.frame.mono fun p hp window => support_public p (NicExec.flagSupport window) hp

instance safeQuiet : Safe w e sig (NicExec.Quiet w e sig) := ⟨fun _ => quiet⟩
instance safeGuard : Safe w e sig (NicExec.Guarded w e sig) := ⟨fun _ q => quiet q.1⟩
instance safeBar : Safe w e sig (NicBar.Checked w e sig) := ⟨fun _ => bar⟩
instance safeFlag {pc : Addr} {v : BitVec 32} :
    Safe w e sig (NicExec.FlagStep w e sig pc v) := ⟨fun _ => flag⟩
instance safeStop : Safe w e sig (NicExec.StopStep w e sig) :=
  ⟨by
    rintro _ _ _ _ _ (q | q)
    · exact quiet q.1
    · exact bar q⟩
instance safeProtect {P : Check} [Safe w e sig P] : Safe w e sig (Registry.PC.protect P) :=
  ⟨fun edge q => Safe.good (P := P) edge q.1⟩

end Silent
end Kernel.Proofs.Direct.RunIngress
