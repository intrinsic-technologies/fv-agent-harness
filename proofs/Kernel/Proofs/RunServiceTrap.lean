import Kernel.Proofs.RunServiceCpuDma
import Kernel.Proofs.TrapLandingScheduled
import Kernel.Proofs.TrapLandingSyscall
import Kernel.Proofs.EgressRunRegisterTrap
import Kernel.Proofs.RunServiceBetween

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions SlotModel.TrapLanding
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y z : PlatformState} {k j h : Nat} {o : StepObs} {i : Fin 16}

theorem CpuDma.userTrap (chk : UserStep w e sig k x y o) : CpuDma e sig k x := by
  rcases chk with trap | ⟨shade,edge,trap⟩
  · exact .trap trap
  obtain ⟨t,bus,_⟩ := retired_iff.mp edge
  have fr := (CpuDma.trap trap).bus bus
  rw [normalize_raise] at bus
  exact ⟨_,((shade.raise _).bus bus).ram,fr⟩

theorem CpuDma.debug (chk : SlotModel.TrapLanding.Debug.Step w e sig k x y o) :
    CpuDma e sig k x := by
  rcases chk with trap | ⟨_,_,iret⟩
  · exact .trap trap
  refine ⟨_,iret.iret.bus.ram,?_⟩
  change Frame _ x.cpu.external (raiseSignal (sig k) x).cpu.external
  rw [(raised_fields _ _).2.2.2.2.1]
  exact .refl _

theorem Preserves.userTrap (chk : UserStep w e sig k x y o) :
    Preserves e sig k x y o := (CpuDma.userTrap chk).preserves chk.live.quiet.2.2 (.landing chk)

theorem Between.userTrap (a : Between e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (UserStep w e sig) k x j y)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Between e sig b h j y :=
  a.through hb cov path (fun hit => ⟨hit.priv.1,.userTrap hit,hit.live.quiet.2.2⟩) frame down

theorem Between.dispatch (a : Between e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (ctx : Context w e x) (fault : UserRun.Trap i x) (sv : UserRun.UserSaved x) :
    ∃ v, UserFault.Hardware v ∧ Resume.PlanCost e sig (UserStep w e sig) (cost v) k x
      (fun j y => Dispatched w e i v x y ∧ Between e sig b h j y) := by
  obtain ⟨v,hv,plan⟩ := user_plan (sig := sig) (k := k) ctx fault sv
  refine ⟨v,hv,?_⟩
  apply plan.history.weaken
  rintro j y ⟨path,_,post⟩
  have fr : Frame OffStack x.cpu.external y.cpu.external := post.arrived.frame
  refine ⟨post,a.userTrap hb cov path (fr.mono ?_) ?_⟩
  · intro p hp
    refine ⟨counter_input hp,?_⟩
    unfold CounterBytes Window at hp
    unfold Window
    omega
  · intro down
    apply Eq.trans _ down
    apply MacLog.flag_frame
    intro f
    have mem := MacLog.flag_bss f
    apply fr
    refine ⟨.inl (.inl mem),?_⟩
    unfold inBSS at mem
    unfold Window
    omega

end Kernel.Proofs.Direct.RunService
