import Kernel.Proofs.UserRunOwner
import Kernel.Proofs.RegistryService
import Kernel.Proofs.ScheduleRunSelect
import Kernel.Proofs.RoleLoaderContext
import Kernel.Proofs.UserRunInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FaultDispatch (Owner guards_stable)
open ProcessRun (Roles RoleBytes field lm role_eq boot_now)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {b c d : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem AtUser.firstOwner (src : AtUser w sig k 0 c)
    (first : Registry.FirstState (traceWith e sig b) k) (actual : traceWith e sig b k = c) :
    Owner 0 c ∧ Roles (traceWith e sig b) k ∧ FsRun.Balanced c.cpu.external := by
  subst c
  have zero := first.topology.2.2.1 0
  rw [ite_eq_left (by decide)] at zero
  exact ⟨⟨src.ready.slot.root,first.topology.1.2.2,zero.2⟩,first.roles,first.balanced⟩

theorem UserEdge.firstTasks (path : Span e sig (UserEdge w e sig b 0) k c j d)
    (src : AtUser w sig k 0 c) (first : Registry.FirstState (traceWith e sig b) k)
    (actual : traceWith e sig b k = c) :
    field d 0 lm.procPidOff = 1 ∧ field d 1 lm.procStateOff = 1 := by
  subst c
  have stable := (UserEdge.protect path src).2.1
  have roles : Frame RoleBytes (traceWith e sig b k).cpu.external d.cpu.external :=
    stable.mono fun _ hp => guards_stable (.inr hp)
  have service := boot_now first.topology.1.1
  have next := first.topology.2.2.1 1
  rw [ite_eq_left (by decide)] at next
  have pid : field d 0 lm.procPidOff = field (traceWith e sig b k) 0 lm.procPidOff :=
    role_eq roles 0 (by decide) (by decide)
  have state : field d 1 lm.procStateOff = field (traceWith e sig b k) 1 lm.procStateOff :=
    role_eq roles 1 (by decide) (by decide)
  exact ⟨pid.trans service.pid,state.trans next.2⟩

theorem UserEdge.fpuOwner {i : Fin 16} (path : Span e sig (UserEdge w e sig b i) k c j d)
    (src : AtUser w sig k i c) :
    SlotModel.Schedule.owner d.cpu.external = SlotModel.Schedule.owner c.cpu.external := by
  have stable := (UserEdge.protect path src).2.1
  unfold SlotModel.Schedule.owner
  apply stable.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  change 0x20d1f8 ≤ p.toNat at lo
  change p.toNat < 0x20d1fc at hi
  omega

theorem UserEdge.savedContext {i u : Fin 16} {entry sp : Addr}
    (path : Span e sig (UserEdge w e sig b i) k c j d)
    (src : AtUser w sig k i c) (ctx : RoleLoader.Context c.cpu.external u entry sp) :
    RoleLoader.Context d.cpu.external u entry sp := by
  have stable := (UserEdge.protect path src).2.1
  apply ctx.frame
  apply stable.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [RoleLoader.proc_nat] at hp
  omega

end Kernel.Proofs.Direct.UserRun
