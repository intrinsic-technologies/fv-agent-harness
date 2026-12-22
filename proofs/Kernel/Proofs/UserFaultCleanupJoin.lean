import Kernel.Proofs.UserFaultCleanupCompare
import Kernel.Proofs.UserFaultCleanupSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
open Kernel.Proofs.Direct.UserMap (countAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c d : PlatformState} {s i : Fin 16} {a : Addr}

structure Unmapped (w : InitialWorld) (e : PlatformEnv) (s i : Fin 16) (a : Addr)
    (b c : PlatformState) : Prop where
  selected : Trap.Selected w e s c
  effect : ExitEffect i a b c
  pc : c.cpu.RIP = 0x200fc5
  sp : c.cpu.GPR[4] = a
  fp : memLoad c.cpu.external 0x20d1f8 32 = memLoad b.cpu.external 0x20d1f8 32
  slot : memLoad c.cpu.external 0x20d1f0 32 = memLoad b.cpu.external 0x20d1f0 32
  count : memLoad c.cpu.external (countAddr i) 64 = 0
  installed : SlotInit.Installed i c.cpu.external

structure Cleaned (w : InitialWorld) (e : PlatformEnv) (s i : Fin 16) (a : Addr)
    (b c : PlatformState) : Prop where
  machine : ExitMachine w e c
  effect : ExitEffect i a b c
  pc : c.cpu.RIP = 0x200ff7
  sp : c.cpu.GPR[4] = a
  fp : memLoad c.cpu.external 0x20d1f8 32 = afterOwner b.cpu.external i
  slot : memLoad c.cpu.external 0x20d1f0 32 =
    if s = i then 0xffffffff else memLoad b.cpu.external 0x20d1f0 32
  root : c.cpu.CR3 = if s = i then c6iMetalLayout.kernelPml4 else c6iMetalLayout.slotPml4 s
  count : memLoad c.cpu.external (countAddr i) 64 = 0
  installed : SlotInit.Installed i c.cpu.external

theorem Cleaned.inactive (h : Cleaned w e s i a b c) (ne : s ≠ i) :
    Trap.Selected w e s c :=
  ⟨h.machine.ready,h.machine.seg,h.machine.system,h.machine.image,h.root.trans (ite_eq_right ne),
    h.machine.memory,h.machine.off⟩

theorem Unmapped.test (h : Unmapped w e s i a b c) (he : EnvValid c6iMetalLayout e)
    (idx : b.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanupStep w e sig) (ownerCost b.cpu.external i + 2) k c
      (fun _ d => Tested w e s i a c d) := by
  have saved : c.cpu.GPR[15] = bump i.val :=
    (h.effect.keep 15 (by decide) (by decide)).trans idx
  apply (testPlan (k := k) (sig := sig) he h.selected h.pc h.sp saved).recount
  unfold ownerCost ownsFp
  rw [h.fp]

theorem Unmapped.finish (h : Unmapped w e s i a b c) (he : EnvValid c6iMetalLayout e)
    (ha : ExitStack a) (paging : Paging.LayoutWords b.cpu.external)
    (active : Direct.UserMap.current b.cpu.external i ↔ s = i)
    (test : Tested w e s i a c d) :
    Resume.PlanCost e sig (CleanupStep w e sig) (if s = i then 5 else 0) k d
      (fun _ f => Cleaned w e s i a b f) := by
  have pc := test.pc
  have current : Direct.UserMap.current c.cpu.external i ↔ s = i := by
    unfold Direct.UserMap.current at active ⊢
    rw [h.slot]
    exact active
  have fp := test.fp
  unfold afterOwner ownsFp at fp
  rw [h.fp] at fp
  have first := h.effect.trans test.effect
  have count := test.count.trans h.count
  have inst := h.installed.frame (test.tables.mono fun p hp => UserState.pages_area i p hp)
  by_cases same : s = i
  · subst i
    rw [ite_eq_left (current.mpr rfl)] at pc
    rw [ite_eq_left rfl]
    have root := (OffExit.paging ha first.frame paging).root
    apply (switchPlan (k := k) (sig := sig) he test.selected pc test.sp ha root).weaken
    intro _ f sw
    exact ⟨sw.machine,first.trans sw.effect,sw.pc,sw.sp,sw.fp.trans fp,
      sw.slot.trans (ite_eq_left rfl).symm,sw.root.trans (ite_eq_left rfl).symm,sw.pages.trans count,
      inst.frame (sw.tables.mono fun p hp => UserState.pages_area s p hp)⟩
  · rw [ite_eq_right (mt current.mp same)] at pc
    rw [ite_eq_right same]
    exact .here ⟨.selected test.selected,first,pc,test.sp,fp,
      (test.slot.trans h.slot).trans (ite_eq_right same).symm,
      test.selected.root.trans (ite_eq_right same).symm,count,inst⟩

theorem Unmapped.continuePlan (h : Unmapped w e s i a b c) (he : EnvValid c6iMetalLayout e)
    (ha : ExitStack a) (paging : Paging.LayoutWords b.cpu.external)
    (active : Direct.UserMap.current b.cpu.external i ↔ s = i)
    (idx : b.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanupStep w e sig)
      (ownerCost b.cpu.external i + 2 + if s = i then 5 else 0) k c
      (fun _ d => Cleaned w e s i a b d) :=
  (h.test he idx).bind fun test => h.finish he ha paging active test

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
