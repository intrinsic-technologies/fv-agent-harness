import Kernel.Proofs.FamilyExecCommitVectors
import Kernel.Proofs.FamilyExecSlotResetPlan
import Kernel.Proofs.FamilyExecSlotCopyVisitStack
import Kernel.Proofs.FamilyExecQueueVectorCall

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

def ExecQueueBytes (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p

theorem ExecQueueBytes.range {p : Addr} (hp : ExecQueueBytes p) :
    0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  simp only [ExecQueueBytes,RunService.CounterBytes,EgressRun.TxIndices,Window] at hp
  omega

theorem ExecQueueBytes.input {p : Addr} (hp : ExecQueueBytes p) : Inputs p := by
  have r := hp.range
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem execQueueStore {m : Ram} (a : Addr) {k : Nat} (v : BitVec k)
    (away : a.toNat + k/8 ≤ 0x62a9c0 ∨ 0x62a9ec ≤ a.toNat) (bounded : a.toNat + k/8 ≤ 2^64) :
    Frame ExecQueueBytes m (memStore m a v) :=
  Frame.afterWrite m a v (Frame.refl _) bounded fun _ hp lo hi => by
    have := hp.range
    omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem execCopyQueue (hw : valid w)
    (post : HighCert.BulkActual w true i va src len 0x123fe00 ret (view d) f) :
    Frame ExecQueueBytes d.cpu.external f.cpu.external := by
  refine post.frame.mono ?_
  intro p hp
  have r := hp.range
  refine ⟨Direct.Inputs.stable hw hp.input,?_,?_⟩
  · change ¬ Window 0x123fdf0 88 p
    unfold Window
    omega
  · intro hit
    have high := Direct.UserCopy.Bulk.slot_high (i := i) (a := p) hit
    omega

theorem ExecMapped.stringEntryQ (v : ExecMapped w e sig b i j a n t d)
    (hb : Booted pin w e b) (size : memLoad d.cpu.external 0x210b18 64 = len) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) 9 t d (fun l f =>
      ExecStringEntry w e sig b i j a n len l f ∧
        Frame ExecQueueBytes d.cpu.external f.cpu.external) := by
  have proof := execStringCall v.pc v.regs size
  have plan := v.stack.leafPlanS hb proof fun h => by
    rw [h.2.2]
    exact execStackWrite _ (.inl rfl)
  apply plan.weaken
  rintro l f ⟨next,fr,z,⟨call,ptr,ram⟩,mt⟩
  have q : Frame ExecQueueBytes d.cpu.external z.ram := by
    rw [ram]
    exact execQueueStore _ _ (by decide) (by decide)
  exact ⟨⟨next,(fr.load execStackSize).trans size,call.actual mt,by rw [mt.regs,ptr]⟩,
    q.trans (mt.mem.mono fun _ hp => ExecQueueBytes.input hp)⟩

theorem ExecStringEntry.backPlanQ (v : ExecStringEntry w e sig b i j a n len t d)
    (next : ExecStackState w e sig b i j a n u c)
    (out : ExecCopyVisit w e sig b i j a (execStringAddr len) 0x210b20 len 0x201797 t d u c)
    (hb : Booted pin w e b) (small : len.toNat ≤ 4096) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) 2 u c (fun l f =>
      ExecStrings w e sig b i j a n l f ∧ Frame ExecQueueBytes c.cpu.external f.cpu.external) := by
  have ok : (view c).regs[0] = 0 := out.result.result.trans (execStringAccess v.pages small)
  have ptr : (view c).regs[14] = execStringAddr len := out.result.r14.trans v.ptr
  have regs := out.regs v.call
  have size : memLoad c.cpu.external 0x210b18 64 = len :=
    (out.frame.load execLocalSize).trans v.size
  have proof := execStringBack (x := view c) out.result.pc ok
  have plan := next.leafPlanS hb proof fun h => by rw [h.2.2]; exact .refl _
  apply plan.weaken
  rintro l f ⟨state,fr,z,⟨pc,same,ram⟩,mt⟩
  have eq := mt.regs.trans same
  have q : Frame ExecQueueBytes c.cpu.external z.ram := by
    rw [ram]
    exact .refl _
  exact ⟨⟨state,mt.pc.trans pc,⟨by rw [eq,regs.sp],by rw [eq,regs.bp],by rw [eq,regs.bx]⟩,
    by rw [eq,ptr,fr.load execStackSize,size],len,t,d,u,c,v,out,ok⟩,
    q.trans (mt.mem.mono fun _ hp => ExecQueueBytes.input hp)⟩

theorem ExecStringEntry.stringsQ (v : ExecStringEntry w e sig b i j a n len t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecStrings w e sig b i j a n l f ∧ Frame ExecQueueBytes d.cpu.external f.cpu.external) := by
  have small := execStringSize v.toExecStackState.args
  rw [v.size] at small
  obtain ⟨cost,_,plan⟩ := v.toExecStackState.copyPlanS cut hb v.call (by decide)
    (execStringBuffer small)
  exact ⟨cost+2,plan.bind fun h => (v.backPlanQ h.1 h.2 hb small).weaken fun q =>
    ⟨q.1,(execCopyQueue hb.1 h.2.result).trans q.2⟩⟩

theorem ExecMapped.stringsPlanQ (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecStrings w e sig b i j a n l f ∧ Frame ExecQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (v.stringEntryQ here.boot rfl)
    (S := fun l f => ExecStrings w e sig b i j a n l f ∧
      Frame ExecQueueBytes d.cpu.external f.cpu.external) fun entry => by
      obtain ⟨r,tail⟩ := entry.1.stringsQ cut here.boot
      exact ⟨r,tail.weaken fun q => ⟨q.1,entry.2.trans q.2⟩⟩
  exact ⟨9+m,by omega,plan⟩

theorem ExecStrings.vectorEntryQ (v : ExecStrings w e sig b i j a n t d)
    (hb : Booted pin w e b)
    (ac : memLoad d.cpu.external 0x210b10 32 = BitVec.ofNat 32 argc)
    (ec : memLoad d.cpu.external 0x210b14 32 = BitVec.ofNat 32 envc)
    (bound : argc + envc ≤ 32) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) (execVectorCost argc envc + 8) t d (fun l f =>
      ExecVectorEntry w e sig b i j a n (view d).regs[14] (argc+envc) l f ∧
        Frame ExecQueueBytes d.cpu.external f.cpu.external) := by
  have proof := execVectorCallP v.pc ⟨v.regs,rfl⟩ ac ec bound
  have plan := v.toExecStackState.leafPlanS hb proof fun h => h.1.frame
  apply plan.weaken
  rintro l f ⟨state,fr,z,⟨h,q⟩,mt⟩
  have fits := execVectorFits (execStringSize v.toExecStackState.args) bound
  rw [← v.ptr] at fits
  exact ⟨⟨state,bound,fits,h.call.actual mt,(mt.mem.load (by direct_bounds)).trans h.saved,
    t,d,v,rfl,fr⟩,
    (q : Frame ExecQueueBytes (view d).ram z.ram).trans
      (mt.mem.mono fun _ hp => ExecQueueBytes.input hp)⟩

theorem ExecVectorEntry.backPlanQ (v : ExecVectorEntry w e sig b i j a n ptr total t d)
    (next : ExecStackState w e sig b i j a n u c)
    (out : ExecCopyVisit w e sig b i j a (execVectorAddr ptr total) 0x211c20
      (execVectorBytes total) 0x20195e t d u c) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) 7 u c (fun l f =>
      ExecVectors w e sig b i j a n l f ∧ Frame ExecQueueBytes c.cpu.external f.cpu.external) := by
  have ok : (view c).regs[0] = 0 := out.result.result.trans (v.pages.access v.fits)
  have saved := (out.savedSp hb.1).trans v.savedSp
  have proof := execVectorBack (x := view c) out.result.pc ok (out.regs v.call) next.info
  have plan := next.leafPlanS hb proof fun h => by rw [h.2.2.2]; exact .refl _
  apply plan.weaken
  rintro l f ⟨state,_,z,⟨pc,regs,info,ram⟩,mt⟩
  have sp : memLoad f.cpu.external 0x123fe60 64 = execVectorAddr ptr total := by
    refine (mt.mem.load (by direct_bounds)).trans ?_
    rw [ram]
    exact saved
  have q : Frame ExecQueueBytes c.cpu.external z.ram := by
    rw [ram]
    exact .refl _
  refine ⟨⟨state,mt.pc.trans pc,execActualRegs regs mt,by rw [mt.regs,info],?_,
    ptr,total,t,d,u,c,v,out,ok,sp⟩,q.trans (mt.mem.mono fun _ hp => ExecQueueBytes.input hp)⟩
  rw [sp]
  have hi := v.fits.2.2
  omega

theorem ExecVectorEntry.vectorsQ (v : ExecVectorEntry w e sig b i j a n ptr total t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecVectors w e sig b i j a n l f ∧ Frame ExecQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨cost,_,plan⟩ := v.toExecStackState.copyPlanS cut hb v.call (by decide)
    (execVectorBuffer v.bound)
  exact ⟨cost+7,plan.bind fun h => (v.backPlanQ h.1 h.2 hb).weaken fun q =>
    ⟨q.1,(execCopyQueue hb.1 h.2.result).trans q.2⟩⟩

theorem ExecStrings.vectorsPlanQ (v : ExecStrings w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecVectors w e sig b i j a n l f ∧ Frame ExecQueueBytes d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨argv,envp,h⟩ := v.toExecStackState.args
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (v.vectorEntryQ here.boot h.argc h.envc h.small)
    (S := fun l f => ExecVectors w e sig b i j a n l f ∧
      Frame ExecQueueBytes d.cpu.external f.cpu.external) fun entry => by
      obtain ⟨r,tail⟩ := entry.1.vectorsQ cut here.boot
      exact ⟨r,tail.weaken fun q => ⟨q.1,entry.2.trans q.2⟩⟩
  exact ⟨execVectorCost argv.length envp.length + 8 + m,by omega,plan⟩

theorem ExecMapped.stackPlanQ (v : ExecMapped w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d (fun l f =>
      ExecVectors w e sig b i j a n l f ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
          d.cpu.external f.cpu.external) := by
  obtain ⟨cost,pos,strings⟩ := v.stringsPlanQ cut
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable strings
    (S := fun l f => ExecVectors w e sig b i j a n l f ∧
      Frame ExecQueueBytes d.cpu.external f.cpu.external) fun entry => by
      obtain ⟨r,_,tail⟩ := entry.1.vectorsPlanQ cut
      exact ⟨r,tail.weaken fun q => ⟨q.1,entry.2.trans q.2⟩⟩
  exact ⟨cost+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
