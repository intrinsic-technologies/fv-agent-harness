import Kernel.Proofs.UserRunSysDebug
import Kernel.Proofs.RunNmiFlags

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure CallClean (c : PlatformState) : Prop where
  clear : c.cpu.Repeat_String_Operation = false
  flags : ∃ f : Addr, c.cpu.RFLAGS = SysTransition.entryFlags (Runtime.setSlice f 16 1 0)

theorem call_clean (e : PlatformEnv) (a : PlatformState) (n : Nat) (ip : Addr) :
    CallClean (complete e a (UserRun.callResult (input e a) n ip)).1 := by
  unfold UserRun.callResult UserRun.normalExit
  split <;> exact ⟨rfl,(input e a).RFLAGS,rfl⟩

def resumeFlags (old fl : Addr) : Addr :=
  RunNmi.iretFlags old (BitVec.and fl 0xfffffffffffffcff#64)

structure Clean (f : Addr) : Prop where
  tf : f.extractLsb' 8 1 = 0
  mask : f.extractLsb' 9 1 = 0
  df : f.extractLsb' 10 1 = 0
  nt : f.extractLsb' 14 1 = 0
  rf : f.extractLsb' 16 1 = 0

theorem entry_clean (f : Addr) : Clean (SysTransition.entryFlags (Runtime.setSlice f 16 1 0)) := by
  unfold SysTransition.entryFlags
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have zero : i = 0 := by omega
  all_goals
    subst i
    simp only [BitVec.getLsbD_extractLsb',Nat.add_zero,BitVec.getLsbD_or,BitVec.getLsbD_and]
    first
    | rw [getLsbD_setSlice_one_self _ _ _ (by decide)]; rfl
    | cases (Runtime.setSlice f 16 1 0).getLsbD 8 <;> rfl
    | cases (Runtime.setSlice f 16 1 0).getLsbD 9 <;> rfl
    | cases (Runtime.setSlice f 16 1 0).getLsbD 10 <;> rfl
    | cases (Runtime.setSlice f 16 1 0).getLsbD 14 <;> rfl

theorem CallClean.clean {c : PlatformState} (h : CallClean c) : Clean c.cpu.RFLAGS := by
  obtain ⟨f,eq⟩ := h.flags
  rw [eq]
  exact entry_clean f

end Kernel.Proofs.Direct.SlotModel.TrapLanding
