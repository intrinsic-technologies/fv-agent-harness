import Kernel.Proofs.FamilyExecCommitMapLoop
import Kernel.Proofs.FamilyExecCommitExited
import Kernel.Proofs.RoleLoaderExecInodePhysMap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs StackPages exec_stack)
open Kernel.Proofs.Direct.SlotModel.Selected (inodeLoadCostAfterValidation)
open Kernel.Proofs.Direct.SlotModel.SysTransition (costCarry)
open Assembly.Slice (StrongTick ExitedStop SlotTameK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

structure ExecMapped (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  pc : (view f).pc = 0x201768
  regs : StackRegs i 0x123fe40 (view f)
  pages : StackPages i 256 f.cpu.external
  info : memLoad f.cpu.external 0x123fe58 64 = 0x123fea8
  header : Frame ExecHeader a.cpu.external f.cpu.external
  reply : Frame ExecReplyBytes a.cpu.external f.cpu.external
  saved : ∃ rs m, ExecSaved rs m f.cpu.external
  src : ExecLoadData f.cpu.external n
  words : ∃ x, ImageCommitStart i x ∧ Direct.UserCopy.Words 0x123fe68 0x201c36 x f.cpu.external

theorem ExecLoaded.mapped (v : ExecLoaded w e sig b k i j a n t d)
    (done : ExecMapDone w e sig b i j a d.cpu.external l f) :
    ExecMapped w e sig b i j a n l f := by
  have fr : Frame ExecCommitBytes d.cpu.external f.cpu.external :=
    done.frame.mono fun _ h => .inr (.inr (.inl h))
  obtain ⟨rs,m,saved⟩ := v.saved
  obtain ⟨_,u,_,ret⟩ := v.result.actual
  exact ⟨done.toExecMapState.toExecKernelVisit,done.pc,done.regs,done.pages,done.saved,
    v.header.trans (done.frame.mono fun _ h => .inl h),
    v.replyFrame.trans (done.frame.mono fun _ h => .inr (.inr (.inr (.inl h)))),
    ⟨rs,m,saved.keep fr⟩,v.src.frame fr
      (sizes_of_table (done.frame.mono fun _ h => .inr (.inl h))),
    view u,ret.start,ret.words.frame exec_stack.saved
      (done.frame.mono fun _ h => .inr (.inr (.inr (.inr h))))⟩

def ExecPhysElf (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => SlotTameK i HighCert.physKeep w e sig k c d o ∧
  BootPair.ModelReplay w e sig k c ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i

theorem ExecPhysElf.tame (h : ExecPhysElf i w e sig k c d o) :
    ExecElfTick i w e sig k c d o := by
  refine ⟨⟨⟨h.1.1.1,⟨h.1.1.2.1.1,?_⟩,h.1.1.2.2⟩,h.1.2⟩,h.2⟩
  intro q v mem kept
  exact h.1.1.2.1.2 q v mem (kept.imp_left fun hp => .inl (.inl hp))

theorem ExecLoadVisit.physicalInode (v : ExecLoadVisit w e sig b k i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecPhysElf i w e sig) (inodeLoadCostAfterValidation i (view d) n 0x123fec0 0x123fea8)
      t d (ExecLoaded w e sig b k i j a n) := by
  have path := v.selected.inodeLoadPhys (k := t) (sig := sig) hb.2.1 v.resources.dma
    v.caller v.readSource v.src.ino v.src.kind v.src.size
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    path ⟨v.toExecKernelVisit.available cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.retain cur.1,chk.1.1.root.trans cur.2⟩)
  apply carried.history.weaken
  rintro l f ⟨span,lo,result,mem,root⟩
  have tame := span.map (Q := ExecElfTick i w e sig) fun _ _ _ _ _ h => ExecPhysElf.tame h
  exact ExecInodeReturn.loaded ⟨⟨t,d,v,tame,lo,result⟩,mem,root⟩ hb

def ExecMappedTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  ExecLoadTick w e sig b i k c d o ∨ ExecPhysElf i w e sig k c d o ∨
    ExecMapTick w e sig b i k c d o ∨ ∃ f, ExecExitTick w e sig b f i k c d o

theorem ExecMappedTick.strong (h : ExecMappedTick w e sig b i k c d o) :
    StrongTick w e sig b k c d o := by
  rcases h with s | s | s | ⟨_,s⟩
  · exact ExecLoadTick.strong s
  · exact s.tame.strong b
  · exact ExecMapTick.strong s
  · exact ExecExitTick.strong s

def ExecMappedPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n l : Nat) (f : PlatformState) : Prop :=
  ExecMapped w e sig b i j a n l f ∨ ExitedStop w e sig b k i l f

theorem ExecBranchVisit.mapOrExit (v : ExecBranchVisit w e sig b k i j a n l f)
    (cut : CommitEntry w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecMappedTick w e sig b i) cost l f
      (ExecMappedPost w e sig b k i j a n) := by
  obtain ⟨t,d,load,route⟩ := v.route
  rcases route with ⟨_,first,call,base⟩ | ⟨_,_,exit⟩
  · have plan := (load.mapStart first).mapPlan cut hb call base
    refine ⟨execMapCost,(plan.map (Q := ExecMappedTick w e sig b i)
      fun _ _ _ _ _ hit => .inr (.inr (.inl hit))).weaken ?_⟩
    exact fun done => .inl (load.mapped done)
  · obtain ⟨cost,_,plan⟩ := (v.failed exit).exitedPlan cut words
    refine ⟨cost,(plan.map (Q := ExecMappedTick w e sig b i)
      fun _ _ _ _ _ hit => .inr (.inr (.inr ⟨f,hit⟩))).weaken ?_⟩
    exact fun done => .inr done

theorem CommitEntry.mappedPlan (cut : CommitEntry w e sig b k i ip j a) (other : i ≠ 0)
    (src : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2)
    (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecMappedTick w e sig b i) cost j a
      (ExecMappedPost w e sig b k i j a n) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have entry := (cut.loadPlan other src ordinary).map (Q := ExecMappedTick w e sig b i)
    fun _ _ _ _ _ s => .inl s
  obtain ⟨u,loaded⟩ := RunGuardCold.Cost.bindVariable entry
    (S := ExecLoaded w e sig b k i j a n)
    (fun v => ⟨_,(v.physicalInode cut here.boot).map fun _ _ _ _ _ s => .inr (.inl s)⟩)
  obtain ⟨p,branch⟩ := RunGuardCold.Cost.bindVariable loaded
    (S := ExecBranchVisit w e sig b k i j a n) fun v => by
      obtain ⟨cost,plan⟩ := v.dispatch here.boot
      exact ⟨cost,plan.map fun _ _ _ _ _ s => .inr (.inr (.inl (.inl s)))⟩
  obtain ⟨q,plan⟩ := RunGuardCold.Cost.bindVariable branch
    (S := ExecMappedPost w e sig b k i j a n) fun v => v.mapOrExit cut words here.boot
  exact ⟨execImageCost i (view a) + 131115 + u + p + q,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
