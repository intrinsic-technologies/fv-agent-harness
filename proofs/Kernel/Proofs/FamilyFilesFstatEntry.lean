import Kernel.Proofs.FamilyFilesFstatSites
import Kernel.Proofs.FamilyFilesFstatCopy
import Kernel.Proofs.FamilyFilesGetdentsKind

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr ofilePointer)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def fstatStack (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[15])
    0x123ff00 rs[14]) 0x123fef8 rs[3]

theorem fstatSaves (rs : Direct.ProcessRun.Regs) (m : Ram)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) : FstatSaved rs (fstatStack rs m) := by
  unfold fstatStack
  refine ⟨word64_at _ _ _,?_,?_⟩
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),word64_at]
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
      read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),ret]

theorem fstatSpills (rs : Direct.ProcessRun.Regs) (m : Ram) :
    Frame (fun q => ¬ Scratch q) m (fstatStack rs m) := by
  unfold fstatStack
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _)
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

theorem fstatGuard (n : BitVec 16) (valid : Fcntl.Valid n) :
    condHolds 3 (cmpSpec (BitVec.setWidth 16 (leaSpec 32
      (BitVec.setWidth 64 n + 0xffffffffffffff7f))) 65408) = true := by
  rw [condHolds_3,lea_word,Bool.eq_false_iff.mpr (fun h => (KernelObjects.FdPipe.lookup_guard n).mp h valid)]
  rfl

structure FstatFound (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (x : View) : Prop where
  pc : x.pc = 0x202c4f
  sp : x.regs[4] = 0x123fed0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = rs[2]
  proc : x.regs[7] = rs[7]
  file : x.regs[14] = ofilePointer n
  ram : x.ram = fstatStack rs m

theorem fstatFound (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (small : rs[6].toNat < 32) (valid : Fcntl.Valid (Fcntl.file m i rs[6])) :
    Framed.Proof 21 ⟨0x202c00,rs,fl,m⟩ (FstatFound rs m (Fcntl.file m i rs[6])) := by
  have safe := slot_inputs i rs[6] small
  rw [slot_term] at valid ⊢
  slot_avoid_step (stamp _ _ ip202c00 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c01 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202c04 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c06 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c08 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c09 rfl sameMx rfl) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip202c0d rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202c10 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202c17 rfl sameMx rfl) with [sp]
  refine AvoidCert.jcc (stamp _ _ ip202c1b rfl sameMx rfl) 0x202c31 0x202c1d
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    have hc : condHolds 7 (cmpSpec rs[6] 31) = true := by
      simpa [StatusFlags.ofRFLAGS_store] using h
    rw [Direct.PrepParams.cmp_ja] at hc
    simp at hc
    omega
  slot_avoid_step (stamp _ _ ip202c1d rfl sameMx rfl) with [sp,proc,Direct.FsRecovery.Form16.halfword]
  · exact safe
  simp (disch := first | decide | assumption) only [slot_past']
  slot_avoid_step (stamp _ _ ip202c25 rfl sameMx rfl) with [sp,Direct.PrepMap.lea32]
  slot_avoid_step (stamp _ _ ip202c2b rfl sameMx rfl) with [sp,Direct.FsRun.FamilyFiles.cmp16Imm]
  refine AvoidCert.jcc (stamp _ _ ip202c2f rfl sameMx rfl) 0x202c39 0x202c31
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse h =>
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact absurd (fstatGuard _ valid) h
  slot_avoid_step (stamp _ _ ip202c39 rfl sameMx rfl) with [sp,Direct.RandomRun.dec32]
  slot_avoid_step (stamp _ _ ip202c3b rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202c3f rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202c47 rfl sameMx rfl) with [sp,PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_avoid_step (stamp _ _ ip202c49 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202c4b rfl sameMx rfl) with [sp,Direct.Form.test8,Direct.Form.legacyByte,byte_one]
  refine AvoidCert.jcc (stamp _ _ ip202c4d rfl sameMx rfl) 0x202cac 0x202c4f
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,by simp,by simp,?_,rfl⟩
  · simp [X86Proofs.setWidth_mergeGPR8] <;> rfl
  · simp [dec_fst,ptr_eq _ valid.1]

structure FstatFill (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (x : View) : Prop where
  fill : SlotModel.Fill.Caller 0x123fec0 0x202c62 0x123fed8 32 x
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = rs[2]
  proc : x.regs[15] = rs[7]
  file : x.regs[14] = ofilePointer n
  frame : Frame copy32Keep (fstatStack rs m) x.ram

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {x y z : View}

theorem FstatFound.call (a : FstatFound rs m n x) : Framed.Proof 5 x (FstatFill rs m n) := by
  have bp := a.bp
  have sp := a.sp
  apply AvoidCert.atPc a.pc
  slot_avoid_step (stamp _ _ ip202c4f rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip202c52 rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip202c56 rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip202c5b rfl sameMx rfl) with [bp,sp]
  refine AvoidCert.call (stamp _ _ ip202c5d rfl sameMx rfl) 0x206ef0 0x202c62
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp,by simp,by simp [bump],?_,?_,fun _ => by decide,by decide,word64_at _ _ _⟩,
    by simpa using a.bp,by simpa using a.bx,by simpa using a.proc,by simpa using a.file,?_⟩
  · intro _
    slot_guard []
  · slot_guard []
  · rw [a.ram]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    change 0x123fec8 ≤ p.toNat at lo
    change p.toNat < 0x123fed0 at hi
    exact hp.2 ⟨by omega,by omega⟩

theorem FstatFill.transfer (a : FstatFill rs m n x) (mt : Matches x y) :
    FstatFill rs m n y := by
  have c := a.fill
  refine ⟨⟨mt.pc.trans c.pc,by rw [mt.regs,c.sp],by rw [mt.regs,c.arg],by rw [mt.regs,c.len],
    c.area,c.stack,c.disjoint,c.target,?_⟩,by rw [mt.regs,a.bp],by rw [mt.regs,a.bx],
    by rw [mt.regs,a.proc],by rw [mt.regs,a.file],a.frame.trans (mt.mem.mono fun _ hp => hp.1)⟩
  exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
    fun _ => Workspace.input)).trans c.fetch

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
