import Kernel.Proofs.KeyAfterUser
import Kernel.Proofs.RegistryLaunchPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable RunSecurity
open Schedule.UserReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {a b c x y z : PlatformState} {i j k n : Nat} {o : StepObs} {ip sp fl : Addr}
  {t : BusCpu}

def LaunchChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect (fun k x y o => SlotModel.KernelChecked w e sig k x y o ∨
    Schedule.Control w e sig k x y o ∧ ∃ ip sp fl, AtIret w e (raiseSignal (sig k) x) ip sp fl)

theorem LaunchChecked.original (h : LaunchChecked w e sig k x y o) :
    Registry.PC.protect (Registry.LaunchStep w e sig) k x y o :=
  ⟨h.1.imp_right And.left,h.2⟩

theorem LaunchChecked.uniform (h : LaunchChecked w e sig k x y o) :
    let u := raiseSignal (sig k) x
    valid w ∧ u.nic.cfg.dma = c6iMetalLayout.nicDma ∧ u.nic.cfg.mmioBase = w.nicMmioBase ∧
      ∃ t, InterruptReplay.Uniform e u t := by
  rcases h.1 with (pause | ⟨_,ret⟩) | ⟨_,_,_,_,site⟩
  · cases pause with
    | enter q =>
      have ready := q.before.raise (sig k)
      exact ⟨ready.world,ready.dma,ready.bar,_,RunNmi.uniform_enter q.prepared⟩
    | @leave l src _ _ _ _ q =>
      have cfg : (raiseSignal (sig (l+1)) x).nic.cfg = src.nic.cfg :=
        (congrArg NicState.cfg (raised_fields (sig (l+1)) x).1).trans q.enter.cfg
      exact ⟨q.before.world,cfg.symm ▸ q.before.dma,cfg.symm ▸ q.before.bar,_,q.returning.uniform⟩
  · have ready := ret.before.raise (sig k)
    obtain ⟨_,issue,_⟩ := ret.bus
    exact ⟨ready.world,ready.dma,ready.bar,_,issue.uniform⟩
  · exact ⟨site.ready.world,site.ready.dma,site.ready.bar,_,site.uniform⟩

theorem waiting_plan (h : Registry.Waiting w e sig b online ip sp fl i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (LaunchChecked w e sig) 1 i a
      (Registry.Returned w e sig b online ip sp fl) := by
  refine Live.single (I := Registry.Waiting w e sig b online ip sp fl)
    (G := Resume.Eligible sig) h ?_ ?_
  · intro k u _ _ now blocked
    have ready := now.inputState.ready
    have raised := ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) u) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have site : AtIret w e (raiseSignal (sig k) u) ip sp fl :=
      ⟨raised,clear,(raised_fields (sig k) u).2.2.2.2.2.1.trans now.pc,
        Registry.raised_return ready now.stack _,InterruptBuffer.ordered he _⟩
    obtain ⟨edge,_,post,carry⟩ := now.issue he clear
    exact ⟨_,_,edge,⟨.inr ⟨site.control ready,ip,sp,fl,site⟩,now.skip⟩,post,carry⟩
  · intro k u _ _ now go
    have text : inText u.cpu.RIP := by rw [now.pc]; unfold inText; decide
    obtain ⟨_,v,_,_,p⟩ := SlotModel.kernelHandler he now.inputState.ready
      now.inputState.kernel.segments text go
    exact ⟨_,v,Registry.PC.detour p.trip now.skip (.inl (.inl (.enter p))) (.inl (.inl (.leave p))),
      now.pause p,p.consumes⟩

theorem launch_plan (h : Registry.Scheduled w e sig b online i a)
    (he : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) (ipLow : ip.toNat < 2^47)
    (spLow : sp.toNat < 2^47) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0) :
    Resume.PlanCost e sig (LaunchChecked w e sig) 157 i a
      (Registry.Returned w e sig b online ip sp (SysTransition.sanitize 2)) := by
  have cert := Registry.PC.Checked.SlotModel.Schedule.initial_return (x := view a)
    pc r12 tf rsp rd ctx ipLow spLow
  have start := Registry.PC.followKernel (i := i) (sig := sig) (SlotModel.kernelHandler he)
    h.ready h.kernel cert (.refl _)
  refine (start.history.map (Q := LaunchChecked w e sig)
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).bind (m := 1) ?_
  rintro j d ⟨path,_,ready,kernel,keep,_,z,⟨y,r,p,stack,zero⟩,mt⟩
  have frame : Frame Registry.schedulerBytes a.cpu.external d.cpu.external :=
    (Registry.scheduler_return r p).trans (mt.mem.mono fun _ => Registry.scheduler_inputs)
  have current : Inside Registry.schedulerBytes 0x20d1f0 4 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inr (.inr ⟨lo,hi⟩))⟩
  have ax : d.cpu.GPR[0] = 0 := (congrArg (·[0]) mt.regs).trans zero
  have saved : d.cpu.GPR[4] = 0x123ffd8 := (congrArg (·[4]) mt.regs).trans p.sp
  have done := h.block (path.map fun _ _ _ _ _ check => check.1) ready kernel frame
  exact waiting_plan ⟨done,mt.pc.trans p.pc,ax,keep.root.trans root,
    (frame.load (n := 32) current).trans cur,
    AtReturn.of_slot ready kernel.segments kernel.data (stack.frame mt.mem) saved ipLow⟩ he

end Kernel.Proofs.Direct.KeyHandoff
