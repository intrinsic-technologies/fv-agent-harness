import Kernel.Proofs.AssemblyDriverEntry
import Kernel.Proofs.SysTransitionPidGuard

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {x y : View} {sp fl : Addr} {c d : PlatformState}

def Site (pc : Addr) (op : Form) : Prop :=
  Registry.PC.Site Logged.Site pc op ∧ pc ≠ FsRun.lm.rxCopyEntryPc

abbrev Stub := AvoidCert Inputs Site

theorem marked {pc : Addr} {op : Form} (site : Logged.Site pc op)
    (ok : (pc == 0x202310) = false) (other : (pc == 0x205b90) = false) : Site pc op := by
  refine ⟨Visits.marked site ok,?_⟩
  intro hit
  change pc = 0x205b90 at hit
  rw [hit] at other
  contradiction

macro "driver_pc_ist " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine AvoidCert.issue (marked (Logged.ist $site (fun _ => rfl)) rfl rfl) ?_ ?_ (fun _ => Avoids.nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,$facts,*]))

macro "driver_pc_slot " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine AvoidCert.issue (marked (Logged.standard $site (fun _ => rfl)) rfl rfl) ?_ ?_ (fun _ => Avoids.nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.store64,Form.cld,$facts,*]))

macro "driver_pc_write " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine AvoidCert.issue (marked (Logged.ist $site (fun _ => rfl)) rfl rfl) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,$facts,*]))

theorem arm (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8)
    (cs : memLoad x.ram 0x121ffe0 8 = 8) :
    Stub 3 x (fun y => y.pc = 0x2071f8 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  driver_pc_slot ip2071f0 with [pc]
  driver_pc_ist ip2071f1 with [sp]
  · ist_guard
  refine AvoidCert.jcc (marked (Logged.standard ip2071f6 (fun _ => rfl)) rfl rfl) 0x207223 0x2071f8 (by decide) (by decide)
    (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  try direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 8 = 8#8 from cs]
  rfl

theorem push (pc : x.pc = 0x2071f8)
    (sp : x.regs[4] = 0x121ffd8) : Stub 1 x (fun y => y = pushed x) := by
  driver_pc_write ip2071f8 with [sp,pc]
  · ist_guard
  · exact Logged.write 0x121ffd0 _ (by decide) (by decide)
  apply AvoidCert.done
  simp [pushed,scratch,View.put,pc]

theorem check_ip (pc : x.pc = 0x2071f9) (rsp : x.regs[4] = 0x121ffd0)
    (ip : memLoad x.ram 0x121ffd8 64 = 0x207070) :
    Stub 3 x (fun y => y.pc = 0x20720b ∧ y.regs = x.put 0 0x207070 ∧ y.ram = x.ram) := by
  driver_pc_slot ip2071f9 with [pc]
  driver_pc_ist Trap.ip207200 with [rsp]
  · ist_guard
  refine AvoidCert.jcc32 (marked (Logged.standard ip207205 (fun _ => rfl)) rfl rfl) 0x2074a0 0x20720b (by decide) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x121ffd8#64 64 = 0x207070#64 from ip]
  rfl

theorem check_cs (pc : x.pc = 0x20720b) (rsp : x.regs[4] = 0x121ffd0)
    (cs : memLoad x.ram 0x121ffe0 64 = 8) :
    Stub 2 x (fun y => y.pc = 0x207217 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  driver_pc_ist Trap.ip20720b with [pc,rsp]
  · ist_guard
  refine AvoidCert.jcc32 (marked (Logged.standard ip207211 (fun _ => rfl)) rfl rfl) 0x2074a0 0x207217 (by decide) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 64 = 8#64 from cs]
  rfl

theorem adjust (pc : y.pc = 0x207217) (rsp : x.regs[4] = 0x121ffd8)
    (regs : y.regs = (pushed x).put 0 0x207070) (ram : y.ram = scratch x)
    (flags : memLoad x.ram 0x121ffe8 64 = fl) : Stub 2 y (BeforeReturn x fl) := by
  driver_pc_write Trap.ip207217 with [pc,regs,ram,pushed,scratch]
  · ist_guard
  · exact Logged.write 0x121ffe8 _ (by decide) (by decide)
  driver_pc_ist ip207220 with []
  · ist_guard
  apply AvoidCert.done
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
    (h : KernelFrame sp fl x.ram) : Stub 8 x (BeforeReturn x fl) := by
  apply (push pc rsp).bind (k := 7)
  rintro _ rfl
  have a : (pushed x).pc = 0x2071f9 := by change x.pc + 1 = _; rw [pc]; rfl
  have b : (pushed x).regs[4] = 0x121ffd0 := by simp [pushed,View.put]
  have ip : WordAt (pushed x).ram 0x121ffd8 0x207070 :=
    h.rip.past 0x121ffd0 x.regs[0] (by decide)
  have cs : WordAt (pushed x).ram 0x121ffe0 8 :=
    h.cs.past 0x121ffd0 x.regs[0] (by decide)
  apply (check_ip a b ip.read).bind (k := 4)
  rintro y ⟨iy,ry,my⟩
  apply (check_cs iy (by rw [ry]; simp [View.put,b]) (by rw [my]; exact cs.read)).bind (k := 2)
  rintro z ⟨iz,rz,mz⟩
  exact adjust iz rsp (rz.trans ry) (mz.trans my) h.flags.read

theorem kernel (pc : x.pc = 0x2071f0) (rsp : x.regs[4] = 0x121ffd8)
    (h : KernelFrame sp fl x.ram) : Stub 11 x (BeforeReturn x fl) := by
  apply (arm pc rsp (low h.cs)).bind (k := 8)
  rintro y ⟨iy,ry,my⟩
  apply (kernel_body (x := y) (sp := sp) (fl := fl) iy (by rw [ry,rsp])
    (by rw [my]; exact h)).weaken
  intro z hz
  refine ⟨hz.pc,hz.regs.trans ry,?_⟩
  rw [hz.ram]
  simp only [adjusted,scratch,ry,my]

theorem kernel_saved (h : UserRun.KernelSaved c d) (q : CallClean c) :
    Stub 11 (view d) (BeforeReturn (view d) c.cpu.RFLAGS) :=
  kernel h.pc h.rsp (saved_frame h q)

open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a : PlatformState} {o : StepObs}

def Guard (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k a c o => DriverLog.Guard e sig P k a c o ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc

variable [Kernel.Proofs.NetworkConfig]

theorem Guard.guarded (s : Guard e sig (Logged.Checked w e sig) k a c o) (hw : valid w) :
    RunService.GuardedCpu w e sig k a c o :=
  SlotModel.SysTransition.PidStep.guarded (.inl s.1.1) hw

theorem Guard.io (s : Guard e sig (Logged.Checked w e sig) k a c o) (b : PlatformState) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (raiseSignal (sig k) a)) := by
  intro p v mem
  refine ⟨fun lo hi => (s.1.2 p v mem (.inl (.inr (.inr (.inl ⟨lo,hi⟩))))).elim,?_,
    fun lo hi => (s.1.2 p v mem (.inl (.inr (.inr (.inr ⟨lo,hi⟩))))).elim⟩
  intro lo hi
  change 0x1620000 ≤ p.toNat at lo
  change p.toNat < 0x1630000 at hi
  exfalso
  have nmi : ¬ NmiFrameBytes awsInterruptProfile p := by
    rw [InterruptFrame.inside]
    omega
  have phys : Physical w e sig k a c o := s.1.1.1.1.1
  rcases phys with step | ⟨_,_,entry,_,_⟩
  · rcases step.step with (irq | ⟨_,ret⟩) | ⟨_,_,r⟩
    · cases irq with
      | enter pause =>
        exact nmi (perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
          (by decide) (by decide) pause.trip.delivery.stores p v mem)
      | leave pause =>
        rw [pause.trip.restore.stores] at mem
        contradiction
    · obtain ⟨_,issue,_⟩ := ret.bus
      rw [issue.log] at mem
      rcases issue.allowed.dest mem with ws | ist
      · have := ws.bounds
        omega
      · unfold Trap.Ist at ist
        omega
    · rw [r.iret.bus.stores] at mem
      contradiction
  · rcases entry.retirement.stores p v mem with slot | trap | scratch
    · have := (UserState.slot_high slot).1
      omega
    · change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
        (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at trap
      omega
    · exact nmi scratch

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC
