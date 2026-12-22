import Kernel.Proofs.ProcessParentScan
import Kernel.Proofs.RunGuardPhysicalOccupiedPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr RoleBytes lm)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (scanCost scan result frame_live active_state)
open Kernel.Proofs.Direct.ProcessParent (Through Safe Tick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a c : PlatformState} {o : StepObs} {x : View} {i : Fin 16} {code : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.kept {irq : Prop} (h : Action e sig k a c irq) :
    ChildBirth.Kept a.cpu.external c.cpu.external := by
  rcases h.physical.roles with frame | ⟨v,drop | free | zombie⟩
  · exact .frame frame
  · exact .parent drop
  · exact .release free
  apply ChildBirth.Kept.state zombie
  intro zero
  have gone : Kill.stateWord c.cpu.external v = 0 := by
    rcases h with ⟨_,fr⟩ | ⟨d,ok,_,fr⟩
    · exact (framedState fr v).trans zero
    exact (framedState fr v).trans (ok.free v zero)
  have dead : Kill.stateWord c.cpu.external v = 3 :=
    (Direct.ProcessRun.field_load c v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (Direct.ProcessRun.ProcStore.dword (d := 3) zombie (by decide) (by decide)))
  exact (by decide : (3#32) ≠ 0) (dead.symm.trans gone)

omit [Kernel.Proofs.NetworkConfig] in
theorem childLoop (pc : x.pc = 0x200ff7) (bx : x.regs[3] = entryAddr i) :
    Code (2 + scanCost i 16 x.ram) x (fun y => y.ram = scan i 16 x.ram) := by
  apply (entry_run pc).bind
  rintro y ⟨yp,ya,yk,yr⟩
  have yb : y.regs[3] = entryAddr i := (yk 3 (by decide) (by simp)).trans bx
  have go := scan_run (i := i) 15 (by decide) yp (by rw [ya]; rfl) yb
  rw [yr] at go
  exact go.weaken fun _ h => h.2.2

theorem KernelTick.scanTick (hit : KernelTick w e sig k a c o) : Tick k a c o :=
  ⟨hit.action.physical.roles,hit.detail.kernel.priv.1⟩

theorem TrapTick.scanTick (hit : TrapTick w e sig k a c o) : Tick k a c o :=
  ⟨hit.action.physical.roles,hit.detail.control.1.1.1.1.priv.1⟩

theorem throughKernel (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (pc : a.cpu.RIP = 0x200ff7) (bx : a.cpu.GPR[3] = entryAddr i) :
    Through e sig k a i := by
  have plan := followKernel (k := k) handler h seg (childLoop (x := view a) pc bx) (.refl _)
  apply (plan.plan.map (Q := Tick) (fun _ _ _ _ _ hit => hit.scanTick)).weaken
  rintro j u ⟨_,_,_,_,_,y,ram,mt⟩
  have fr := mt.mem
  rw [ram] at fr
  exact fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp)

theorem throughTrap (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (pc : a.cpu.RIP = 0x200ff7) (bx : a.cpu.GPR[3] = entryAddr i) :
    Through e sig k a i := by
  have plan := followTrap (k := k) handler h back seg (childLoop (x := view a) pc bx) (.refl _)
  apply (plan.plan.map (Q := Tick) (fun _ _ _ _ _ hit => hit.scanTick)).weaken
  rintro j u ⟨_,_,_,_,_,_,_,y,ram,mt⟩
  have fr := mt.ordinary.mem
  rw [ram] at fr
  exact fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp)

structure SafeKernelTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop extends KernelTick w e sig k a c o where
  parents : Safe e sig k a c

structure SafeTrapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop extends TrapTick w e sig k a c o where
  parents : Safe e sig k a c

theorem SafeKernelTick.physical (h : SafeKernelTick w e sig k a c o) :
    Physical.KernelTick w e sig k a c o := h.toKernelTick.physical

theorem SafeTrapTick.physical (h : SafeTrapTick w e sig k a c o) :
    Physical.TrapTick w e sig k a c o := h.toTrapTick.physical

def FinalView (a : PlatformState) (i : Fin 16) (code : BitVec 32) (y : View) : Prop :=
  y.pc = 0x201077 ∧ KeepsRegs [0,1,2] a.cpu.GPR y.regs ∧
    y.ram = result a.cpu.external i code

def KernelResult (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (i : Fin 16)
    (code : BitVec 32) : Resume.Post := fun _ c =>
  Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ y, FinalView a i code y ∧ Direct.Matches y (view c)

def TrapResult (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (i : Fin 16)
    (code : BitVec 32) : Resume.Post := fun _ c =>
  Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept a c ∧
    DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ y, FinalView a i code y ∧ Trap.Matches y (view c)

theorem KernelResult.roles (out : KernelResult w e a i code k c) :
    Frame RoleBytes (result a.cpu.external i code) c.cpu.external := by
  obtain ⟨_,_,_,_,_,y,⟨_,_,ram⟩,mt⟩ := out
  have fr := mt.mem
  rw [ram] at fr
  exact fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp)

theorem TrapResult.roles (out : TrapResult w e a i code k c) :
    Frame RoleBytes (result a.cpu.external i code) c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,y,⟨_,_,ram⟩,mt⟩ := out
  have fr := mt.ordinary.mem
  rw [ram] at fr
  exact fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp)

theorem followKernelSafe (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (pc : a.cpu.RIP = 0x200ff7) (bx : a.cpu.GPR[3] = entryAddr i)
    (st : a.cpu.GPR[14] = code.setWidth 64) (alive : Transport.live lm a i) :
    Resume.PlanCost e sig (SafeKernelTick w e sig) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (KernelResult w e a i code) := by
  have active := active_state ((frame_live (c := a) (.refl _) i).mp alive)
  have cert := orphanScan (x := view a) (i := i) (code := code) pc bx st active.1 active.2
  have plan : Resume.PlanCost e sig (KernelTick w e sig) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (KernelResult w e a i code) := followKernel handler h seg cert (.refl _)
  have short := throughKernel (k := k) handler h seg pc bx
  exact (short.protect (code := code) alive plan (fun hit => hit.scanTick)
    (fun hit => hit.action.kept) (fun out => out.roles)).map
    fun _ _ _ _ _ hit => ⟨hit.1,hit.2⟩

theorem followTrapSafe (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (pc : a.cpu.RIP = 0x200ff7) (bx : a.cpu.GPR[3] = entryAddr i)
    (st : a.cpu.GPR[14] = code.setWidth 64) (alive : Transport.live lm a i) :
    Resume.PlanCost e sig (SafeTrapTick w e sig) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (TrapResult w e a i code) := by
  have active := active_state ((frame_live (c := a) (.refl _) i).mp alive)
  have cert := orphanScan (x := view a) (i := i) (code := code) pc bx st active.1 active.2
  have plan : Resume.PlanCost e sig (TrapTick w e sig) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (TrapResult w e a i code) := followTrap handler h back seg cert (.refl _)
  have short := throughTrap (k := k) handler h back seg pc bx
  exact (short.protect (code := code) alive plan (fun hit => hit.scanTick)
    (fun hit => hit.action.kept) (fun out => out.roles)).map
    fun _ _ _ _ _ hit => ⟨hit.1,hit.2⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
