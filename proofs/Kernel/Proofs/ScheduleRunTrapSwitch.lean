import Kernel.Proofs.ScheduleRunSwitchPlan
import Kernel.Proofs.ScheduleRunPrctl
import Kernel.Proofs.SlotModelTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {o : StepObs} {ret : Addr}

theorem trap_pauses_mxcsr (path : Span e sig (SlotModel.Trap.Interruption w e sig) k b j c) :
    c.cpu.MXCSR = b.cpu.MXCSR := by
  refine path.fold (fun _ x => x.cpu.MXCSR = b.cpu.MXCSR) rfl ?_
  intro n x y r prev _ step
  refine Eq.trans ?_ prev
  cases step with
  | enter p => exact Eq.trans (congrArg (·.MXCSR) p.enter.cpu) (raise_mxcsr x (sig n))
  | @leave _ l u _ _ _ _ p =>
    have full : y.cpu.MXCSR = u.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have mid : x.cpu.MXCSR = u.cpu.MXCSR :=
      Eq.trans (congrArg (·.MXCSR) p.enter.cpu) (raise_mxcsr u (sig l))
    exact full.trans mid.symm

theorem trap_ret_mxcsr (edge : Edge e sig k b c o)
    (r : SlotModel.Trap.Retirement w e sig k b c o Form.ret) :
    c.cpu.MXCSR = b.cpu.MXCSR := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ra := r.before.raise (sig k)
  have pc : a.cpu.RIP = b.cpu.RIP := congrArg View.pc (view_raise (sig k) b)
  have viewEq : project (input e a) = view b := view_raise (sig k) b
  have guard : Form.ret.guard (project (input e a)) := viewEq.symm ▸ r.guard
  have bytes : Encoded (input e a).RIP [0xc3] := pc.symm ▸ r.site.bytes
  have bus : BusStep e a (returned (input e a)) :=
    (return_step (ra.cpuInput r.clear) bytes guard.1 rfl guard.2).1
  exact Eq.trans (congrArg (·.MXCSR) (SlotModel.stepCpu edge bus)) (raise_mxcsr b (sig k))

theorem trap_ret_stable (r : SlotModel.Trap.Retirement w e sig k b c o Form.ret) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  obtain ⟨t,issue,svc⟩ := r.bus
  have mem : t.external.ram = (raiseSignal (sig k) b).cpu.external := issue.ram
  have fr := svc.frame
  rw [mem,(raised_fields (sig k) b).2.2.2.2.1] at fr
  exact fr.mono fun _ hp => hp.2

def TrapSwitchCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Option (Fin 16)) : Check :=
  fun j x y r => SlotModel.Trap.Checked w e sig j x y r ∨ Switched w e sig j x y r i

theorem TrapSwitchCheck.run (h : TrapSwitchCheck w e sig i k b c o) : RunEdge w e sig k b c o :=
  h.elim SlotModel.Trap.Checked.run fun s => .live s.control.live

theorem TrapSwitchCheck.modelReplay (h : TrapSwitchCheck w e sig i k b c o) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with step | action
  · exact step.modelReplay
  · exact action.control.replay

theorem TrapSwitchCheck.replays (h : TrapSwitchCheck w e sig i k b c o) :
    MacLog.Replays e (raiseSignal (sig k) b) :=
  h.elim SlotModel.Trap.Checked.replays fun s => s.log

theorem TrapSwitchCheck.priv (h : TrapSwitchCheck w e sig i k b c o) :
    b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim SlotModel.Trap.Checked.priv fun s => ⟨s.control.ready.core.priv,s.ready.core.priv⟩

structure TrapSwitchRet (w : InitialWorld) (e : PlatformEnv) (i : Option (Fin 16))
    (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  segments : SlotModel.Trap.Segments c
  caches : SlotModel.Trap.Caches b c
  next : c.cpu.RIP = 0x2074ef
  selected : c.cpu.CR3 = root i
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  data : SlotModel.DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  system : UserState.System b.cpu → UserState.System c.cpu
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem Switched.back (h : Switched w e sig k b c o i) (back : UserRun.TrapBacked b.cpu.external) :
    UserRun.TrapBacked c.cpu.external := by
  apply SlotModel.Trap.Present.trap
  intro addr hp
  rw [h.stable addr (SlotModel.Trap.Inputs.stable h.ready.world hp)]
  exact SlotModel.Trap.Present.ofTrap h.control.ready.present back addr hp

theorem Switched.caches (h : Switched w e sig k b c o i) : SlotModel.Trap.Caches b c :=
  ⟨fun g => h.cs.trans g,fun g => h.ss.trans g,fun _ g => h.ss.trans g⟩

theorem trap_switch_write (handler : SlotModel.Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : SlotModel.Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    Resume.PlanCost e sig (TrapSwitchCheck w e sig i) 1 k b (fun _ c => TrapSwitchRet w e i b c) := by
  refine SlotModel.Trap.afterPausesWith handler h back seg (pc.symm ▸ encoded_cr3.1)
    (fun _ _ _ _ _ pause => .inl (.inl pause)) ?_
  intro n a _ path ha ba sa keep data caches ma fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have arg : a.cpu.GPR[7] = root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ := switch_action ha clear (ma.pc.trans pc) arg (target.kept keep)
  exact ⟨c,o,edge,.inr r,⟨r.ready,r.back ba,sa.transfer r.cs r.ss,caches.trans r.caches,
    r.next,r.selected,r.regs.trans regs,r.flags.trans ma.flags,data.trans r.data,
    r.mxcsr.trans (trap_pauses_mxcsr path),fun sys => r.system (sys.transfer keep.regs),
    fr.trans r.stable⟩,carry⟩

end Kernel.Proofs.Direct.Schedule
