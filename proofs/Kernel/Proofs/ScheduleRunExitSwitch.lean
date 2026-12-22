import Kernel.Proofs.ScheduleRunTrapSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {o : StepObs} {ret : Addr}

structure TrapSwitchReturn (w : InitialWorld) (e : PlatformEnv) (i : Option (Fin 16))
    (b : PlatformState) (ret : Addr) (c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  segments : SlotModel.Trap.Segments c
  caches : SlotModel.Trap.Caches b c
  pc : c.cpu.RIP = ret
  selected : c.cpu.CR3 = root i
  sp : c.cpu.GPR[4] = b.cpu.GPR[4] + 8
  keep : KeepsRegs [4] b.cpu.GPR c.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  data : SlotModel.DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  system : UserState.System b.cpu → UserState.System c.cpu
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem TrapSwitchReturn.frame (r : TrapSwitchReturn w e i b ret c) :
    Frame Inputs b.cpu.external c.cpu.external :=
  r.stable.mono fun _ hp => Inputs.stable r.ready.world hp

theorem trap_switch_ret (handler : SlotModel.Trap.Handler w e sig)
    (h : TrapSwitchRet w e i b a)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (TrapSwitchCheck w e sig i) 1 k a (fun _ c => TrapSwitchReturn w e i b ret c) := by
  refine SlotModel.Trap.afterPausesWith handler h.ready h.back h.segments (h.next.symm ▸ encoded_return.1)
    (fun _ _ _ _ _ pause => .inl (.inl pause)) ?_
  intro j y _ path hy backing sy ky dy cache my fy clear
  have pc : y.cpu.RIP = 0x2074ef := my.pc.trans h.next
  have site : SlotModel.Trap.Site y.cpu.RIP Form.ret := .ofSlot (pc.symm ▸ ip2074ef)
  have mt : SlotModel.Trap.Matches {view b with pc := 0x2074ef} (view y) :=
    ⟨pc,my.regs.trans h.regs,my.flags.trans h.flags,
      (h.stable.trans fy).mono fun _ hp => SlotModel.Trap.Inputs.stable hy.world hp⟩
  have guard : Form.ret.guard {view b with pc := 0x2074ef} := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,r,post,bc,res,carry⟩ := SlotModel.Trap.ordinary hy backing clear site g
  rw [eq] at res
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ky.trans r.kept
  refine ⟨c,o,edge,.inl (.inr ⟨_,r⟩),
    ⟨post,bc,r.segments sy,h.caches.trans (cache.trans r.caches),out.pc.trans word,keep.root.trans h.selected,?_,?_,out.flags,
      h.data.trans (dy.trans r.data),(trap_ret_mxcsr edge r).trans ((trap_pauses_mxcsr path).trans h.mxcsr),
      fun sys => (h.system sys).transfer keep.regs,h.stable.trans (fy.trans (trap_ret_stable r))⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem trap_switch_plan (handler : SlotModel.Trap.Handler w e sig)
    (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (seg : SlotModel.Trap.Segments b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (TrapSwitchCheck w e sig i) 2 k b (fun _ c => TrapSwitchReturn w e i b ret c) :=
  (trap_switch_write (k := k) handler h back seg pc src target).bind (m := 1)
    fun mid => trap_switch_ret handler mid stack word low

end Kernel.Proofs.Direct.Schedule
