import Kernel.Proofs.KeyColdJournal
import Kernel.Proofs.RegistryLaunchPlan
import Kernel.Proofs.ScheduleRunFirst
import Kernel.Proofs.ScheduleRunSwitchPlan
import Kernel.Proofs.ScheduleRunFx
import Kernel.Proofs.ScheduleRunIretPlan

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
  {a b c d : PlatformState} {i j : Nat} {o : StepObs} {online : Bool}
  {ip sp fl : Addr}

theorem Clean.slotPause (h : SlotModel.Interruption w e sig i a c o) :
    Clean e sig i a c o := by
  cases h with
  | enter p => exact fun ordinary => (ordinary p.trip.block).elim
  | leave p =>
    intro _ _ _ hit
    rw [p.trip.restore.stores] at hit
    cases hit

theorem Clean.slot (h : SlotModel.Checked w e sig i a c o) : Clean e sig i a c o := by
  rcases h with pause | ⟨_,ret⟩
  · exact Clean.slotPause pause
  obtain ⟨_,issue,_⟩ := ret.bus
  apply Clean.offStack
  intro _ p v hit
  rw [issue.log] at hit
  have := (issue.allowed.dest hit).bounds
  change ¬ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1209000)
  omega

theorem Clean.kernel (h : SlotModel.KernelChecked w e sig i a c o) : Clean e sig i a c o :=
  Clean.slot h.checked

theorem Clean.scheduleControl (h : Schedule.Control w e sig i a c o) :
    Clean e sig i a c o := by
  intro _ _ _ hit
  rw [h.stores] at hit
  cases hit

theorem Clean.launch (h : Registry.LaunchStep w e sig i a c o) : Clean e sig i a c o :=
  h.elim Clean.kernel Clean.scheduleControl

theorem Clean.protectedLaunch
    (h : Registry.PC.protect (Registry.LaunchStep w e sig) i a c o) : Clean e sig i a c o :=
  Clean.launch h.1

theorem Journals.firstPick {x : View} (h : Journals e sig b i)
    (atI : traceWith e sig b i = a) (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e a) (kernel : SlotModel.KernelState a)
    (pc : x.pc = 0x20815d) (rsp : x.regs[4] = 0x123ffd0) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (SlotModel.KernelChecked w e sig) 16 i a (fun j c =>
      (SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧ ∃ z, (∃ y, Schedule.First x y ∧
          Schedule.Pick {y with pc := 0x201f30} z) ∧ Matches z (view c)) ∧
      Journals e sig b j ∧ traceWith e sig b j = c) :=
  h.plan atI (SlotModel.Schedule.first_pick_plan he ready kernel pc rsp mt)
    fun step _ => Clean.kernel step

theorem Journals.launch (h : Journals e sig b i) (atI : traceWith e sig b i = a)
    (path : Span e sig (Registry.PC.protect (Registry.LaunchStep w e sig)) i a j d) :
    Journals e sig b j :=
  h.span atI path fun step _ => Clean.protectedLaunch step

theorem Journals.restore (h : Journals e sig b i)
    (start : Registry.Scheduled w e sig b online i a) (he : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) (ipLow : ip.toNat < 2^47)
    (spLow : sp.toNat < 2^47) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0) :
    Resume.PlanCost e sig (SlotModel.KernelChecked w e sig) 156 i a (fun j c =>
      Registry.Waiting w e sig b online ip sp (SysTransition.sanitize 2) j c ∧
        Journals e sig b j) := by
  have path := start.initial_return (SlotModel.kernelHandler he)
    pc r12 tf rsp rd ctx ipLow spLow root cur
  apply (h.plan start.state path (fun step _ => Clean.kernel step)).weaken
  rintro _ _ ⟨⟨ready,_,_,rip,ax,cr3,current,stack,_⟩,past,_⟩
  exact ⟨⟨ready,rip,ax,cr3,current,stack⟩,past⟩

theorem Journals.firstState {cut n : Nat} (h : Journals e sig b i)
    (start : Registry.Scheduled w e sig b online i a)
    (plan : Resume.PlanCost e sig (Registry.PC.protect (Registry.LaunchStep w e sig)) n i a
      (Registry.Returned w e sig b online ip sp fl))
    (prior : Registry.PC.Before (traceWith e sig b) i) (stop : Resume.Ceases sig cut) :
    let state := traceWith e sig b
    ∃ j, i + n ≤ j ∧ j + 2 * Resume.budget sig cut j (state j) ≤
      i + n + 2 * Resume.budget sig cut i a ∧
      Registry.Returned w e sig b online ip sp fl j (state j) ∧
      Registry.FirstState state j ∧ Journals e sig b j ∧
      (∀ k, i ≤ k → k < j → BootPair.ModelReplay w e sig k (state k)) := by
  obtain ⟨j,c,path,lo,hi,done⟩ := plan.finish stop
  have before := prior.through start.state start.covered path
  have actual := done.state
  rw [← actual] at hi done
  exact ⟨j,lo,hi,done,done.history before,h.launch start.state path,
    fun k le lt => ((path.traced start.state start.covered).2.2 k le lt).1.modelReplay⟩

end Kernel.Proofs.Direct.KeyHandoff
