import Kernel.Proofs.ScheduleRunSwitchPlan
import Kernel.Proofs.ScheduleRunFxRet
import Kernel.Proofs.ScheduleRunPrctl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {o : StepObs} {ret : Addr}

theorem ret_stable (r : SlotModel.Retirement w e sig k b c o Form.ret) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  obtain ⟨t,issue,svc⟩ := r.bus
  have mem : t.external.ram = (raiseSignal (sig k) b).cpu.external := issue.ram
  have fr := svc.frame
  rw [mem,(raised_fields (sig k) b).2.2.2.2.1] at fr
  exact fr.mono fun _ hp => hp.2

structure SwitchReturn (w : InitialWorld) (e : PlatformEnv) (i : Option (Fin 16))
    (b : PlatformState) (ret : Addr) (c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  pc : c.cpu.RIP = ret
  selected : c.cpu.CR3 = root i
  sp : c.cpu.GPR[4] = b.cpu.GPR[4] + 8
  keep : KeepsRegs [4] b.cpu.GPR c.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  data : SlotModel.DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  system : UserState.System b.cpu → UserState.System c.cpu
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem SwitchReturn.frame (r : SwitchReturn w e i b ret c) :
    Frame Inputs b.cpu.external c.cpu.external :=
  r.stable.mono fun _ hp => Inputs.stable r.ready.world hp

theorem switch_ret (handler : SlotModel.KernelHandler w e sig)
    (h : AtSwitchRet w e i b a)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (SwitchCheck w e sig i) 1 k a (fun _ c => SwitchReturn w e i b ret c) := by
  refine SlotModel.afterPausesKernel handler h.ready h.kernel (h.next.symm ▸ encoded_return.1)
    (fun _ _ _ _ _ pause => .inl (.inl pause)) ?_
  intro j y _ path hy sy ky dy my fy clear
  have pc : y.cpu.RIP = 0x2074ef := my.pc.trans h.next
  have site : SlotModel.Site y.cpu.RIP Form.ret := pc.symm ▸ ip2074ef
  have mt : Matches {view b with pc := 0x2074ef} (view y) :=
    ⟨pc,my.regs.trans h.regs,my.flags.trans h.flags,
      (h.stable.trans fy).mono fun _ hp => Inputs.stable hy.world hp⟩
  have guard : Form.ret.guard {view b with pc := 0x2074ef} := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary hy clear site g
  have r : SlotModel.Retirement w e sig j y c o Form.ret :=
    ⟨hy,sy.segments,clear,site,g,tracked,t,issue,svc⟩
  rw [eq] at res
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ky.trans r.kept
  refine ⟨c,o,edge,.inl (.inr ⟨_,r⟩),
    ⟨post,r.kernel sy,out.pc.trans word,keep.root.trans h.selected,?_,?_,out.flags,
      h.data.trans (dy.trans r.data),(ret_mxcsr edge r).trans ((pauses_mxcsr path).trans h.mxcsr),
      fun sys => (h.system sys).transfer keep.regs,h.stable.trans (fy.trans (ret_stable r))⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem switch_plan (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (SwitchCheck w e sig i) 2 k b (fun _ c => SwitchReturn w e i b ret c) :=
  (switch_write (k := k) handler h state pc src target).bind (m := 1)
    fun mid => switch_ret handler mid stack word low

end Kernel.Proofs.Direct.Schedule
