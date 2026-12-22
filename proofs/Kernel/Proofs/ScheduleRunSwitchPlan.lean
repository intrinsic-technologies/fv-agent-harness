import Kernel.Proofs.ScheduleRunNmi
import Kernel.Proofs.ScheduleRunBasePlan
import Kernel.Proofs.SlotModelKernelPlan
import Kernel.Proofs.BootContinuationSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Option (Fin 16)} {a b c : PlatformState} {o : StepObs}

structure Switched (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) (i : Option (Fin 16)) : Prop where
  control : Control w e sig k b c o
  log : MacLog.Replays e (raiseSignal (sig k) b)
  pc : b.cpu.RIP = 0x2074ec
  src : b.cpu.GPR[7] = root i
  target : Installed b.cpu.external i
  ready : SlotModel.Ready w e c
  next : c.cpu.RIP = 0x2074ef
  selected : c.cpu.CR3 = root i
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  cs : c.cpu.CS = b.cpu.CS
  ss : c.cpu.SS = b.cpu.SS
  data : SlotModel.DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  system : UserState.System b.cpu → UserState.System c.cpu
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem switch_action (h : SlotModel.Ready w e b)
    (clear : ¬Resume.Pending (raiseSignal (sig k) b))
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    ∃ c o, Edge e sig k b c o ∧ Switched w e sig k b c o i ∧ Resume.Carries sig k b c := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ha := h.raise (sig k)
  have cpu := ha.cpuInput clear
  have rf := raised_fields (sig k) b
  have arg : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have tr : Installed a.cpu.external i := rf.2.2.2.2.1.symm ▸ target
  have loc : a.cpu.RIP = 0x2074ec := rf.2.2.2.2.2.1.trans pc
  have source : a.cpu.GPR[7] = root i := by rw [arg,src]
  have svc := switch_service h.world ha.precise ha.dma ha.bar cpu loc ha.vmx source tr
  have bus := (switch_uniform cpu loc ha.vmx source tr).1
  have replay : BootPair.ModelReplay w e sig k b :=
    BootPair.ModelReplay.switchRoot (i := i) h.world ⟨cpu,loc,ha.vmx,source,tr⟩
  obtain ⟨edge,live,post,carry,_,next,regs,flags,selected,_,writes⟩ :=
    switch_live h clear pc src target
  refine ⟨_,_,edge,⟨⟨h,clear,live,replay,writes,_,svc,rfl⟩,.unchanged bus rfl,pc,src,target,
    post,next,selected,regs,flags,?_,?_,(SlotModel.DataKept.raise b (sig k)).trans
      ⟨rfl,rfl,rfl,rfl,rfl⟩,raise_mxcsr b (sig k),?_,?_⟩,carry⟩
  · change a.cpu.CS = b.cpu.CS
    unfold a
    rcases sig k with _ | (_ | _) <;> rfl
  · change a.cpu.SS = b.cpu.SS
    unfold a
    rcases sig k with _ | (_ | _) <;> rfl
  · exact fun sys => switch_system (sys.transfer (SlotModel.Kept.raise b (sig k)).regs) e i
  · rw [← rf.2.2.2.2.1]
    exact svc.frame.mono fun _ hp => hp.2

theorem Switched.kernel (h : Switched w e sig k b c o i) (s : SlotModel.KernelState b) :
    SlotModel.KernelState c :=
  ⟨h.cs.symm ▸ s.cs,h.ss.trans s.ss,h.data.segments s.data⟩

def SwitchCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Option (Fin 16)) : Check :=
  fun j x y r => SlotModel.KernelChecked w e sig j x y r ∨ Switched w e sig j x y r i

theorem SwitchCheck.priv (h : SwitchCheck w e sig i k b c o) :
    b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim SlotModel.KernelChecked.priv fun s => ⟨s.control.ready.core.priv,s.ready.core.priv⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Installed.kept (h : Installed b.cpu.external i) (keep : SlotModel.Kept b a) :
    Installed a.cpu.external i := by
  cases i with
  | none => trivial
  | some j => exact SlotModel.Protected.supervisor h keep.tables

structure AtSwitchRet (w : InitialWorld) (e : PlatformEnv) (i : Option (Fin 16))
    (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  next : c.cpu.RIP = 0x2074ef
  selected : c.cpu.CR3 = root i
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  data : SlotModel.DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  system : UserState.System b.cpu → UserState.System c.cpu
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem switch_write (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    Resume.PlanCost e sig (SwitchCheck w e sig i) 1 k b (fun _ c => AtSwitchRet w e i b c) := by
  refine SlotModel.afterPausesKernel handler h state (pc.symm ▸ encoded_cr3.1)
    (fun _ _ _ _ _ pause => .inl (.inl pause)) ?_
  intro j a _ path ha sa keep data ma fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := ma.regs
  have arg : a.cpu.GPR[7] = root i := by rw [regs,src]
  obtain ⟨c,o,edge,r,carry⟩ := switch_action ha clear (ma.pc.trans pc) arg (target.kept keep)
  exact ⟨c,o,edge,.inr r,⟨r.ready,r.kernel sa,r.next,r.selected,r.regs.trans regs,
    r.flags.trans ma.flags,data.trans r.data,r.mxcsr.trans (pauses_mxcsr path),
    fun sys => r.system (sys.transfer keep.regs),fr.trans r.stable⟩,carry⟩

end Kernel.Proofs.Direct.Schedule
