import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.ScheduleRunStartupDetail
import Kernel.Proofs.ScheduleRunPC
import Kernel.Proofs.ScheduleRunHeld

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Option (Fin 16)} {ret : Addr}

theorem start_switch_write_detail_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 1 k b
      (fun _ c => AtSwitchRet w e i b c) := by
  refine start_issue_at StartLog.pause env h s (pc.symm ▸ encoded_cr3.1) ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  intro j a ha sa kept data mt mx fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have arg : a.cpu.GPR[7] = root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ := switch_action ha clear (mt.pc.trans pc) arg (target.kept kept)
  exact ⟨c,o,edge,⟨⟨.control r.control r.log r.ready,.switched r⟩,
    .write r.control (r.pc.symm ▸ encoded_cr3.1) r.mxcsr⟩,
    ⟨r.ready,r.kernel sa,r.next,r.selected,r.regs.trans regs,r.flags.trans mt.flags,
      data.trans r.data,r.mxcsr.trans mx,fun sys => r.system (sys.transfer kept.regs),
      fr.trans r.stable⟩,carry⟩

theorem start_switch_detail_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Registry.PC.protect (StartLog w e sig)) 2 k b
      (fun _ c => SwitchReturn w e i b ret c) := by
  refine (start_switch_write_detail_logged (k := k) env h s pc src target).bind (m := 1) ?_
  intro j a r
  have stack' : Inside Inputs a.cpu.GPR[4] 8 := by rw [r.regs]; exact stack
  have read : memLoad a.cpu.external a.cpu.GPR[4] 64 = ret := by
    rw [r.regs]
    exact (r.stable.load (n := 64) (stack.mono fun _ hp => Inputs.stable h.world hp)).trans word
  refine (start_ret_at (sig := sig) (k := j) StartLog.pause StartLog.ret env r.ready r.kernel ip2074ef r.next
    (by decide) stack' read low).weaken ?_
  intro _ c back
  exact ⟨back.ready,back.kernel,back.pc,back.kept.root.trans r.selected,
    back.sp.trans (by rw [r.regs]),r.regs ▸ back.keep,back.flags.trans r.flags,
    r.data.trans back.data,back.mxcsr.trans r.mxcsr,
    fun sys => (r.system sys).transfer back.kept.regs,r.stable.trans back.stable⟩

theorem start_switch_detail (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 2 k b
      (fun _ c => SwitchReturn w e i b ret c) :=
  unrecord (start_switch_detail_logged env h s pc src target stack word low)

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {x y : View} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem owner_root_call (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (ne : current x.ram ≠ (slotNum i).setWidth 32)
    (read : memLoad x.ram (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Registry.PC.Cert SlotModel.Site 5 x
      (AtCall i (setOwner x.ram i) 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) := by
  have diff : current (setOwner x.ram i) ≠ (slotNum i).setWidth 32 := by
    unfold current setOwner
    rw [read_past _ _ _ _ _ (by decide)]
    exact ne
  have field : memLoad (setOwner x.ram i) (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i := by
    unfold setOwner
    refine (read_past _ _ _ _ _ ?_).trans read
    unfold Separate
    rw [field_nat i (off := 728) (by decide)]
    simp only [BitVec.reduceToNat]
    omega
  apply Registry.PC.Cert.bind (m := 4)
    (Registry.PC.Checked.SlotModel.Schedule.write_owner pc sp saved)
  intro a ha
  apply Registry.PC.Cert.bind (m := 2)
    (Registry.PC.Checked.SlotModel.Schedule.test_current ha)
  intro u hu
  exact Registry.PC.Checked.SlotModel.Schedule.root_call hu diff field

structure RootCall (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x2074ec
  sp : y.regs[4] = 0x123ff18
  src : y.regs[7] = c6iMetalLayout.slotPml4 i
  saved : Locals i y.regs
  word : memLoad y.ram 0x123ff18 64 = 0x201fad
  owned : owner y.ram = (slotNum i).setWidth 32
  frame : Frame (fun p => Inputs p ∧ ¬ Window 0x20d1f8 4 p ∧ ¬ Window 0x123ff18 8 p) x.ram y.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem root_call_view {z : View}
    (call : AtCall i (setOwner x.ram i) 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i) z)
    (mt : Matches z y) : RootCall i x y := by
  have ownerRead : Inside Inputs 0x20d1f8 4 := fpuOwner.mono fun _ hp => hp.input
  have stackRead : Inside Inputs 0x123ff18 8 := by direct_bounds
  refine ⟨mt.pc.trans call.pc,by rw [mt.regs,call.sp],by rw [mt.regs,call.src],
    mt.regs.symm ▸ call.saved,(mt.mem.load (n := 64) stackRead).trans call.word,?_,?_⟩
  · unfold owner
    rw [mt.mem.load (n := 32) ownerRead,call.ram,read_past _ _ _ _ _ (by decide)]
    exact read_back _ _ _ rfl (by decide)
  · refine Frame.trans ?_ (mt.mem.mono fun _ hp => hp.1)
    refine Frame.trans ?_ (call.frame.mono fun _ hp => hp.2.2)
    unfold setOwner
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩

theorem start_root_call_detail (env : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x201f90) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (ne : current b.cpu.external ≠ (slotNum i).setWidth 32)
    (read : memLoad b.cpu.external (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 5 k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        RootCall i (view b) (view c)) := by
  have cert := owner_root_call (x := view b) pc sp saved ne read
  apply (detailed_block (Registry.PC.followKernel (i := k) (kernelHandler env) h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,keep,data,_,call,mt⟩
  exact ⟨hc,sc,keep,data,root_call_view call mt⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
