import Kernel.Proofs.FamilyExecCommitBreak

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (Written)
open Direct.UserAlloc (brkArea BrkBounds)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {j n l t u : Nat} {x y z : View} {endVa : Addr} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem execBreakActual (h : Written i endVa x y) (mt : Matches y z) :
    Frame (ExecRestoreBytes i) x.ram z.ram ∧ ExecBreaks x.ram z.ram := by
  have fr := (execBreakFrame h).trans (mt.mem.mono fun _ hp => hp.input)
  refine ⟨fr,?_⟩
  intro v
  by_cases eq : v = i
  · subst v
    exact .inr (h.bounds.brk.frame (mt.mem.mono fun _ hp => execBreakInput hp))
  · exact .inl (fr.mono fun _ hp => execOtherBreak hp eq)

structure ExecCommitted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecRestoring w e sig b i j a m l f where
  pc : (view f).pc = 0x20186c
  sp : (view f).regs[4] = 0x123fe50
  heap : BrkBounds f.cpu.external i

theorem ExecSegmented.breakPlan (v : ExecSegmented w e sig b i j a d.cpu.external t c)
    (vec : ExecVectors w e sig b i j a n u d) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 3 t c
      (ExecCommitted w e sig b i j a d.cpu.external) := by
  have area : Inside (ExecRestoreBytes i) 0x123feb0 8 := by
    refine ⟨by decide,by decide,fun _ lo hi => .inr (.inr ?_)⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window; omega
  have read : memLoad (view c).ram 0x123feb0 64 = memLoad d.cpu.external 0x123feb0 64 :=
    v.frame.load area
  obtain ⟨_,lo,hi⟩ := vec.elfBounds
  have stores := execBreakStores v.pc v.regs.bx v.info read lo hi
  have plan := v.toExecRestoring.toExecKernelVisit.finishLeafPlan hb stores fun h mt =>
    ⟨(execBreakActual h mt).1.mono (fun _ => .inl),(execBreakActual h mt).2⟩
  apply plan.weaken
  rintro l f ⟨next,y,h,mt⟩
  have ctx := (h.context v.context).frame (mt.mem.mono fun _ hp => execContextInput hp)
  have owner : Schedule.owner f.cpu.external = 0xffffffff :=
    (mt.mem.load (a := 0x20d1f8) (n := 32) (by direct_bounds)).trans
      ((execBreakOwner h).trans v.unowned)
  refine ⟨⟨next,ctx,owner,v.frame.trans (execBreakActual h mt).1⟩,mt.pc.trans h.pc,?_,
    h.bounds.brk.frame (mt.mem.mono fun _ hp => execBreakInput hp)⟩
  rw [mt.regs]
  exact (h.regs 4 (by decide) (by decide)).trans v.regs.sp

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
