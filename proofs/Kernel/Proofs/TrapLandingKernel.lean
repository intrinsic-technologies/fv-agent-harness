import Kernel.Proofs.TrapLandingCopy
import Kernel.Proofs.TrapLandingIret
import Kernel.Proofs.TrapLandingCall
import Kernel.Proofs.UserFaultSysDebug

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y : View} {sp fl : Addr} {c d : PlatformState}

theorem check_ip (pc : x.pc = 0x2071f9) (rsp : x.regs[4] = 0x121ffd0)
    (ip : memLoad x.ram 0x121ffd8 64 = 0x207070) :
    Trap.Cert 3 x (fun y => y.pc = 0x20720b ∧ y.regs = x.put 0 0x207070 ∧ y.ram = x.ram) := by
  ordinary_step ip2071f9 with [pc]
  ist_step Trap.ip207200 with [rsp]
  · ist_guard
  refine Trap.Cert.jcc32 ip207205 0x2074a0 0x20720b (by decide) (by decide) (by decide) rfl ?_
  apply Trap.Cert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x121ffd8#64 64 = 0x207070#64 from ip]
  rfl

theorem check_cs (pc : x.pc = 0x20720b) (rsp : x.regs[4] = 0x121ffd0)
    (cs : memLoad x.ram 0x121ffe0 64 = 8) :
    Trap.Cert 2 x (fun y => y.pc = 0x207217 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  ist_step Trap.ip20720b with [pc,rsp]
  · ist_guard
  refine Trap.Cert.jcc32 ip207211 0x2074a0 0x207217 (by decide) (by decide) (by decide) rfl ?_
  apply Trap.Cert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 64 = 8#64 from cs]
  rfl

def maskedFlags (fl : Addr) := BitVec.and fl 0xfffffffffffffcff#64
def adjusted (x : View) (fl : Addr) : Ram :=
  memStore (scratch x) 0x121ffe8 (maskedFlags fl)

structure BeforeReturn (x : View) (fl : Addr) (y : View) : Prop where
  pc : y.pc = 0x207221
  regs : y.regs = x.regs
  ram : y.ram = adjusted x fl

theorem adjust (pc : y.pc = 0x207217) (rsp : x.regs[4] = 0x121ffd8)
    (regs : y.regs = (pushed x).put 0 0x207070) (ram : y.ram = scratch x)
    (flags : memLoad x.ram 0x121ffe8 64 = fl) : Trap.Cert 2 y (BeforeReturn x fl) := by
  ist_step Trap.ip207217 with [pc,regs,ram,pushed,scratch]
  · ist_guard
  ist_step ip207220 with []
  · ist_guard
  apply Trap.Cert.done
  refine ⟨rfl,?_,?_⟩
  · apply Vector.ext
    intro i hi
    by_cases a : i = 0
    · subst i
      simp
    by_cases s : i = 4
    · subst i
      simp [rsp]
    simp (disch := omega)
  · unfold adjusted maskedFlags scratch
    rw [show memLoad x.ram 0x121ffe8#64 64 = fl from flags]
    rfl

theorem kernel_body (pc : x.pc = 0x2071f8) (rsp : x.regs[4] = 0x121ffd8)
    (h : KernelFrame sp fl x.ram) : Trap.Cert 8 x (BeforeReturn x fl) := by
  apply (push ip2071f8 pc rsp).bind (m := 7)
  rintro _ rfl
  have a : (pushed x).pc = 0x2071f9 := by change x.pc + 1 = _; rw [pc]; rfl
  have b : (pushed x).regs[4] = 0x121ffd0 := by simp [pushed,View.put]
  have ip : WordAt (pushed x).ram 0x121ffd8 0x207070 :=
    h.rip.past 0x121ffd0 x.regs[0] (by decide)
  have cs : WordAt (pushed x).ram 0x121ffe0 8 :=
    h.cs.past 0x121ffd0 x.regs[0] (by decide)
  apply (check_ip a b ip.read).bind (m := 4)
  rintro y ⟨iy,ry,my⟩
  apply (check_cs iy (by rw [ry]; simp [View.put,b]) (by rw [my]; exact cs.read)).bind (m := 2)
  rintro z ⟨iz,rz,mz⟩
  exact adjust iz rsp (rz.trans ry) (mz.trans my) h.flags.read

theorem BeforeReturn.saved (r : BeforeReturn x fl y) (h : KernelFrame sp fl x.ram) :
    KernelFrame sp (maskedFlags fl) y.ram := by
  rw [r.ram]
  unfold adjusted scratch
  refine ⟨?_,?_,WordAt.write _ _ _,?_,?_⟩
  all_goals
    iterate 2 apply WordAt.past _ _ _ (by decide)
  · exact h.rip
  · exact h.cs
  · exact h.rsp
  · exact h.ss

theorem BeforeReturn.frame (r : BeforeReturn x fl y) : Frame Inputs x.ram y.ram := by
  rw [r.ram]
  unfold adjusted
  refine Frame.afterWrite _ _ _ ((scratch_frame x).mono ?_) (by decide) ?_
  · unfold Inputs Direct.Workspace InitialArg inData BootPT.area inBSS ModuleInput Window
    intros
    omega
  · simp [Inputs,Direct.Workspace,InitialArg,inData,BootPT.area,inBSS,ModuleInput]
    intros
    omega

theorem saved_frame (h : UserRun.KernelSaved c d) (q : CallClean c) :
    KernelFrame (regRsp c.cpu) c.cpu.RFLAGS d.cpu.external := by
  obtain ⟨ss,rsp,flags,cs,rip,_⟩ := h.saved
  simp only [UserFault.Payload.pos,UserRun.syscallFrame,q.clear,Bool.false_eq_true,↓reduceIte]
    at ss rsp flags cs rip
  exact ⟨rip,cs,flags,rsp,ss⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
