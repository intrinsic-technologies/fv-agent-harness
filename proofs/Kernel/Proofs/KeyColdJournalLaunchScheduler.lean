import Kernel.Proofs.KeyColdJournalLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i cut : Nat} {online : Bool} {ip sp : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem pickFrame {x y z : View} (first : Schedule.First x y)
    (pick : Schedule.Pick {y with pc := 0x201f30} z) (mt : Matches z (view c)) :
    Frame Registry.schedulerBytes x.ram c.cpu.external := by
  have keep : Frame Registry.schedulerBytes x.ram y.ram := by
    rw [first.ram]
    refine (Schedule.firstStack_frame _).mono ?_
    intro p hp
    have outside := (Registry.scheduler_frame hp 0).2
    unfold Window at outside ⊢
    omega
  have next : Frame Registry.schedulerBytes y.ram z.ram := by
    rw [pick.ram]
    refine (Schedule.pickStack_frame {y with pc := 0x201f30}).mono ?_
    intro p hp
    have outside := (Registry.scheduler_frame hp 0).2
    unfold Window at outside ⊢
    omega
  exact (keep.trans next).trans (mt.mem.mono fun _ => Registry.scheduler_inputs)

omit [Kernel.Proofs.NetworkConfig] in
private theorem pickWords {x y z : View} (first : Schedule.First x y)
    (pick : Schedule.Pick {y with pc := 0x201f30} z) (mt : Matches z (view c)) :
    memLoad c.cpu.external 0x123ff18 64 = 0x201f43 ∧
    memLoad c.cpu.external 0x123ff48 64 = 0x2071e4 := by
  have mem : Frame Inputs z.ram c.cpu.external := mt.mem
  rw [mem.load (a := 0x123ff18) (n := 64) (by direct_bounds),
    mem.load (a := 0x123ff48) (n := 64) (by direct_bounds),pick.ram]
  simp (disch := decide) [Schedule.pickStack,first.ram,Schedule.firstStack,read_back,read_past]

theorem Journals.pickPlan (h : Journals e sig b i)
    (start : Registry.Scheduled w e sig b online i a) (he : EnvValid c6iMetalLayout e)
    (checked : ∀ {x : View}, x.pc = 0x20815d → x.regs[4] = 0x123ffd0 →
      Registry.PC.Cert SlotModel.Site 16 x (fun z => ∃ y, Schedule.First x y ∧
        Schedule.Pick {y with pc := 0x201f30} z))
    (pc : a.cpu.RIP = 0x20815d) (rsp : a.cpu.GPR[4] = 0x123ffd0) :
    Resume.PlanCost e sig (Registry.PC.protect (Registry.LaunchStep w e sig)) 16 i a
      (fun j c => Registry.Scheduled w e sig b online j c ∧ Journals e sig b j ∧
        SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        c.cpu.RIP = 0x208510 ∧ c.cpu.GPR[4] = 0x123ff18 ∧
        c.cpu.GPR[3] = Schedule.stackTF ∧ c.cpu.GPR[5] = 0x123ff40 ∧
        memLoad c.cpu.external 0x123ff18 64 = 0x201f43 ∧
        memLoad c.cpu.external 0x123ff48 64 = 0x2071e4 ∧
        ∃ y z, Schedule.First (view a) y ∧ Schedule.Pick {y with pc := 0x201f30} z ∧
          Matches z (view c)) := by
  have cert := checked (x := view a) pc rsp
  have plan := Registry.PC.followKernel (i := i) (sig := sig) (SlotModel.kernelHandler he)
    start.ready start.kernel cert (.refl _)
  apply (plan.history.map (Q := Registry.PC.protect (Registry.LaunchStep w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).weaken
  rintro j c ⟨path,_,ready,kernel,kept,data,z,⟨y,first,pick⟩,mt⟩
  have past := h.span start.state path fun step _ => Clean.kernel step.1
  have endState := start.block (path.map fun _ _ _ _ _ step => step.1)
    ready kernel (pickFrame first pick mt)
  obtain ⟨rd,ret⟩ := pickWords first pick mt
  exact ⟨endState,past,kept,data,mt.pc.trans pick.pc,(congrArg (·[4]) mt.regs).trans pick.sp,
    (congrArg (·[3]) mt.regs).trans pick.tf,(congrArg (·[5]) mt.regs).trans pick.bp,rd,ret,
    y,z,first,pick,mt⟩

theorem Journals.firstUser (h : Journals e sig b i)
    (start : Registry.Scheduled w e sig b online i a) (he : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) (ipLow : ip.toNat < 2^47)
    (spLow : sp.toNat < 2^47) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0)
    (prior : Registry.PC.Before (traceWith e sig b) i) (stop : Resume.Ceases sig cut) :
    let state := traceWith e sig b
    ∃ j, i + 157 ≤ j ∧ j + 2 * Resume.budget sig cut j (state j) ≤
      i + 157 + 2 * Resume.budget sig cut i a ∧
      Registry.Returned w e sig b online ip sp (SysTransition.sanitize 2) j (state j) ∧
      Registry.FirstState state j ∧ Journals e sig b j ∧
      (∀ k, i ≤ k → k < j → BootPair.ModelReplay w e sig k (state k)) :=
  h.firstState start (start.launch_plan he pc r12 tf rsp rd ctx ipLow spLow root cur) prior stop

def ForRestore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (online : Bool) (ip sp : Addr) : Resume.Post := fun j c =>
  Registry.Scheduled w e sig b online j c ∧ c.cpu.RIP = 0x201fc1 ∧
    c.cpu.GPR[12] = SlotModel.Schedule.stride 0 ∧ c.cpu.GPR[3] = Schedule.stackTF ∧
    c.cpu.GPR[4] = 0x123ff20 ∧ memLoad c.cpu.external 0x123ff48 64 = 0x2071e4 ∧
    RoleLoader.Context c.cpu.external 0 ip sp ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 0 ∧
    memLoad c.cpu.external 0x20d1f0 32 = 0

end Kernel.Proofs.Direct.KeyHandoff
