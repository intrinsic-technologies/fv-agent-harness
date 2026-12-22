import Kernel.Proofs.FamilyExecCommitStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t u : Nat} {ip len : Addr}

structure ExecStringEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n : Nat) (len : Addr) (l : Nat) (f : PlatformState) : Prop
    extends ExecStackState w e sig b i j a n l f where
  size : memLoad f.cpu.external 0x210b18 64 = len
  call : ExecStackCopy i (execStringAddr len) 0x210b20 len 0x201797 (view f)
  ptr : (view f).regs[14] = execStringAddr len

theorem ExecMapped.stringEntry (v : ExecMapped w e sig b i j a n t d)
    (hb : Booted pin w e b) (size : memLoad d.cpu.external 0x210b18 64 = len) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 9 t d
      (ExecStringEntry w e sig b i j a n len) := by
  have proof := execStringCall v.pc v.regs size
  have plan := v.stack.leafPlan hb proof fun h => by
    rw [h.2.2]
    exact execStackWrite _ (.inl rfl)
  apply plan.weaken
  rintro l f ⟨next,fr,z,⟨call,ptr,_⟩,mt⟩
  exact ⟨next,(fr.load execStackSize).trans size,call.actual mt,by rw [mt.regs,ptr]⟩

structure ExecStrings (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (n l : Nat)
    (f : PlatformState) : Prop extends ExecStackState w e sig b i j a n l f where
  pc : (view f).pc = 0x201881
  regs : StackRegs i 0x123fe40 (view f)
  ptr : (view f).regs[14] = execStringAddr (memLoad f.cpu.external 0x210b18 64)
  copy : ∃ len t d u c, ExecStringEntry w e sig b i j a n len t d ∧
    ExecCopyVisit w e sig b i j a (execStringAddr len) 0x210b20 len 0x201797 t d u c ∧
    c.cpu.GPR[0] = 0

theorem ExecStringEntry.backPlan (v : ExecStringEntry w e sig b i j a n len t d)
    (next : ExecStackState w e sig b i j a n u c)
    (out : ExecCopyVisit w e sig b i j a (execStringAddr len) 0x210b20 len 0x201797 t d u c)
    (hb : Booted pin w e b) (small : len.toNat ≤ 4096) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 2 u c (ExecStrings w e sig b i j a n) := by
  have ok : (view c).regs[0] = 0 := out.result.result.trans (execStringAccess v.pages small)
  have ptr : (view c).regs[14] = execStringAddr len := out.result.r14.trans v.ptr
  have regs := out.regs v.call
  have size : memLoad c.cpu.external 0x210b18 64 = len :=
    (out.frame.load execLocalSize).trans v.size
  have proof := execStringBack (x := view c) out.result.pc ok
  have plan := next.leafPlan hb proof fun h => by rw [h.2.2]; exact .refl _
  apply plan.weaken
  rintro l f ⟨state,fr,z,⟨pc,same,_⟩,mt⟩
  have eq := mt.regs.trans same
  exact ⟨state,mt.pc.trans pc,⟨by rw [eq,regs.sp],by rw [eq,regs.bp],by rw [eq,regs.bx]⟩,
    by rw [eq,ptr,fr.load execStackSize,size],len,t,d,u,c,v,out,ok⟩

theorem ExecStringEntry.strings (v : ExecStringEntry w e sig b i j a n len t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecStrings w e sig b i j a n) := by
  have small := execStringSize v.toExecStackState.args
  rw [v.size] at small
  obtain ⟨cost,_,plan⟩ := v.toExecStackState.copyPlan cut hb v.call (by decide)
    (execStringBuffer small)
  exact ⟨cost+2,plan.bind fun h => v.backPlan h.1 h.2 hb small⟩

theorem ExecMapped.stringsPlan (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecStrings w e sig b i j a n) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (v.stringEntry here.boot rfl)
    (S := ExecStrings w e sig b i j a n) fun entry => entry.strings cut here.boot
  exact ⟨9+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
