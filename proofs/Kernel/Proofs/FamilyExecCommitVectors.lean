import Kernel.Proofs.FamilyExecCommitVectorBack
import Kernel.Proofs.FamilyExecCommitStrings

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs OnStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t u argc envc total : Nat} {ip ptr va src len ret : Addr}

theorem ExecStackState.info (v : ExecStackState w e sig b i j a n t d) :
    memLoad d.cpu.external 0x123fe58 64 = 0x123fea8 := by
  obtain ⟨_,_,mapped,fr⟩ := v.origin
  exact (fr.load execMapSaved).trans mapped.info

theorem ExecCopyVisit.savedSp (v : ExecCopyVisit w e sig b i j a va src len ret t d l f)
    (hw : valid w) :
    memLoad f.cpu.external 0x123fe60 64 = memLoad d.cpu.external 0x123fe60 64 := by
  apply v.result.frame.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨Direct.Inputs.stable hw (.inl (.inr (.inl ⟨by omega,by omega⟩))),?_,?_⟩
  · change ¬ Window 0x123fdf0 88 p
    unfold Window
    omega
  · intro hit
    have high := Direct.UserCopy.Bulk.slot_high (i := i) (a := p) hit
    omega

structure ExecVectorEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n : Nat) (ptr : Addr) (total l : Nat) (f : PlatformState) : Prop
    extends ExecStackState w e sig b i j a n l f where
  bound : total ≤ 32
  fits : OnStack (execVectorAddr ptr total) (execVectorBytes total)
  call : ExecStackCopy i (execVectorAddr ptr total) 0x211c20 (execVectorBytes total) 0x20195e (view f)
  savedSp : memLoad f.cpu.external 0x123fe60 64 = execVectorAddr ptr total
  strings : ∃ t d, ExecStrings w e sig b i j a n t d ∧ ptr = (view d).regs[14] ∧
    Frame ExecStackLocal d.cpu.external f.cpu.external

theorem ExecStrings.vectorEntry (v : ExecStrings w e sig b i j a n t d)
    (hb : Booted pin w e b)
    (ac : memLoad d.cpu.external 0x210b10 32 = BitVec.ofNat 32 argc)
    (ec : memLoad d.cpu.external 0x210b14 32 = BitVec.ofNat 32 envc)
    (bound : argc + envc ≤ 32) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) (execVectorCost argc envc + 8) t d
      (ExecVectorEntry w e sig b i j a n (view d).regs[14] (argc+envc)) := by
  have proof := execVectorCall v.pc ⟨v.regs,rfl⟩ ac ec bound
  have plan := v.toExecStackState.leafPlan hb proof fun h => h.frame
  apply plan.weaken
  rintro l f ⟨state,fr,z,h,mt⟩
  have fits := execVectorFits (execStringSize v.toExecStackState.args) bound
  rw [← v.ptr] at fits
  exact ⟨state,bound,fits,h.call.actual mt,(mt.mem.load (by direct_bounds)).trans h.saved,t,d,v,rfl,fr⟩

structure ExecVectors (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (n l : Nat)
    (f : PlatformState) : Prop extends ExecStackState w e sig b i j a n l f where
  pc : (view f).pc = 0x2017b4
  regs : StackRegs i 0x123fe40 (view f)
  elfInfo : (view f).regs[15] = 0x123fea8
  low : (memLoad f.cpu.external 0x123fe60 64).toNat < 2^47
  copy : ∃ ptr total t d u c, ExecVectorEntry w e sig b i j a n ptr total t d ∧
    ExecCopyVisit w e sig b i j a (execVectorAddr ptr total) 0x211c20 (execVectorBytes total)
      0x20195e t d u c ∧ c.cpu.GPR[0] = 0 ∧ memLoad f.cpu.external 0x123fe60 64 = execVectorAddr ptr total

theorem ExecVectorEntry.backPlan (v : ExecVectorEntry w e sig b i j a n ptr total t d)
    (next : ExecStackState w e sig b i j a n u c)
    (out : ExecCopyVisit w e sig b i j a (execVectorAddr ptr total) 0x211c20
      (execVectorBytes total) 0x20195e t d u c) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 7 u c (ExecVectors w e sig b i j a n) := by
  have ok : (view c).regs[0] = 0 := out.result.result.trans (v.pages.access v.fits)
  have saved := (out.savedSp hb.1).trans v.savedSp
  have proof := execVectorBack (x := view c) out.result.pc ok (out.regs v.call) next.info
  have plan := next.leafPlan hb proof fun h => by rw [h.2.2.2]; exact .refl _
  apply plan.weaken
  rintro l f ⟨state,_,z,⟨pc,regs,info,ram⟩,mt⟩
  have sp : memLoad f.cpu.external 0x123fe60 64 = execVectorAddr ptr total := by
    refine (mt.mem.load (by direct_bounds)).trans ?_
    rw [ram]
    exact saved
  refine ⟨state,mt.pc.trans pc,execActualRegs regs mt,by rw [mt.regs,info],?_,
    ptr,total,t,d,u,c,v,out,ok,sp⟩
  rw [sp]
  have hi := v.fits.2.2
  omega

theorem ExecVectorEntry.vectors (v : ExecVectorEntry w e sig b i j a n ptr total t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecVectors w e sig b i j a n) := by
  obtain ⟨cost,_,plan⟩ := v.toExecStackState.copyPlan cut hb v.call (by decide)
    (execVectorBuffer v.bound)
  exact ⟨cost+7,plan.bind fun h => v.backPlan h.1 h.2 hb⟩

theorem ExecStrings.vectorsPlan (v : ExecStrings w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecVectors w e sig b i j a n) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨argv,envp,h⟩ := v.toExecStackState.args
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (v.vectorEntry here.boot h.argc h.envc h.small)
    (S := ExecVectors w e sig b i j a n) fun entry => entry.vectors cut here.boot
  exact ⟨execVectorCost argv.length envp.length + 8 + m,by omega,plan⟩

theorem ExecMapped.stackPlan (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecVectors w e sig b i j a n) := by
  obtain ⟨cost,pos,strings⟩ := v.stringsPlan cut
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable strings
    (S := ExecVectors w e sig b i j a n) fun entry => by
      obtain ⟨r,_,tail⟩ := entry.vectorsPlan cut
      exact ⟨r,tail⟩
  exact ⟨cost+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
