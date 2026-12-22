import Kernel.Proofs.ProcessFilesListCheck
import Kernel.Proofs.ProcessFilesListStart
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.ListLeaf [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLoop.testLimit
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.listLookup
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLookup.listStart

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView.Files (Candidate Inode generation nameAt dirent Entries)
open SlotModel (KernelHandler KernelState)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def Names (m : Ram) (dir : Inode) : Prop :=
  ∀ {pos u}, Candidate m dir pos u → ∃ name, nameAt m u name

def Accumulated (m : Ram) (dir : Inode) (start cap pos left : Nat) (bytes : List UInt8) : Prop :=
  ∀ {tail last}, Entries m dir pos left tail last →
    Entries m dir start cap (bytes ++ tail) last

def Packed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : BitVec 16) (l : Nat) (h : PlatformState)
    (m : Ram) (dir : Inode) (start cap : Nat) : Resume.Post :=
  fun t c => SegEnd w e sig b l h t c ∧ DentsBase (view h).regs (view h).ram n (view c).ram ∧
    (view c).pc = 0x20459d ∧ ∃ j, j ≤ 56 ∧ DentsCount j (view c) ∧
      ∃ bytes, bytes.length = 72 * j ∧ Staged (view c).ram bytes ∧
        Entries m dir start cap bytes (view c).regs[12].toNat

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {k j l cost start cap : Nat} {n : BitVec 16}
  {slot : Fin 16} {m : Ram} {bytes : List UInt8} {dir : Inode}

theorem enter (fd : DentsInput w e slot h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x2043b0) (kc : KernelState h) :
    Plan w e sig b 51 l h fun t c =>
      SegEnd w e sig b l h t c ∧
      ListStart (view h).regs (view h).ram (fstatNumber h slot) (view c) := by
  have start : SlotModel.SysTransition.Driver.Framed.FilePC.Proof 51 (view h)
      (ListStart (view h).regs (view h).ram (fstatNumber h slot)) := by
    apply Direct.LoaderBoundary.AvoidCert.atPc pc
    apply Direct.LoaderBoundary.AvoidCert.bind (k := 11)
      (Kernel.Proofs.ListLeaf.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.listLookup
        (view h).regs (view h).flags (view h).ram slot
        fd.entry.proc fd.entry.sp fd.entry.ret fd.entry.cap fd.small fd.valid fd.dir fd.space)
    exact fun _ found =>
      Kernel.Proofs.ListLeaf.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLookup.listStart
        found.1 found.2 fd.valid
  refine Resume.PlanCost.weaken (follow (b := b) (k := l) handler fd.ctx.ready.toReady kc start) ?_
  rintro _ _ ⟨seg,_,post,mt⟩
  exact ⟨seg,post.transfer mt fd.valid⟩

theorem check (loop : DentsLoop (view h).regs (view h).ram n j (view a))
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (kc : KernelState a) :
    Plan w e sig b 2 k a fun t c =>
      SegEnd w e sig b k a t c ∧ Frame Inputs (view a).ram (view c).ram ∧
      DentsCount j (view c) ∧ (view c).regs[12] = (view a).regs[12] ∧
      (view c).regs[14] = (view a).regs[14] ∧
      (((view c).pc = 0x20459d ∧ (memLoad (view a).ram 0x123fec8 64).toNat ≤ j) ∨
        ((view c).pc = 0x20446b ∧ j < (memLoad (view a).ram 0x123fec8 64).toNat)) := by
  refine Resume.PlanCost.weaken (follow (b := b) (k := k) handler rd kc
    (Kernel.Proofs.ListLeaf.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLoop.testLimit
      loop)) ?_
  rintro _ _ ⟨seg,_,⟨count,ram,pos,dir,test⟩,mt⟩
  refine ⟨seg,ram ▸ mt.mem,count.transfer mt,?_,?_,?_⟩
  · rw [mt.regs,pos]
  · rw [mt.regs,dir]
  · rw [mt.pc]; exact test

theorem batch {k j : Nat} {a : PlatformState} {bytes : List UInt8}
    (search : Search) (emit : Emit) (names : Names m dir)
    (fd : DentsInput w e slot h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (metadata : Frame FsRun.Metadata m (view h).ram)
    (seg : SegEnd w e sig b l h k a)
    (loop : DentsLoop (view h).regs (view h).ram n j (view a))
    (capacity : (memLoad (view a).ram 0x123fec8 64).toNat = cap)
    (directory : (view a).regs[14].toNat = dir.val)
    (length : bytes.length = 72*j) (staged : Staged (view a).ram bytes)
    (prior : Accumulated m dir start cap (view a).regs[12].toNat (cap-j) bytes) :
    ∃ len, Plan w e sig b len k a (Packed w e sig b n l h m dir start cap) := by
  have total := loop.base.limit
  have bounded := loop.bounded
  have space : bytes.length ≤ 4096 := by omega
  apply continueWith (check (b := b) (k := k) (h := h) loop handler seg.ready seg.kernel)
  rintro u c ⟨front,mem,count,pos,di,step⟩
  have before := seg.trans front
  have base := loop.base.after (mem.mono fun _ hp => hp.1)
  have data := staged.frame space mem
  rcases step with ⟨stop,full⟩ | ⟨scan,room⟩
  · refine ⟨0,Resume.PlanCost.here ⟨before,base,stop,j,bounded,count,bytes,length,data,?_⟩⟩
    rw [pos]
    have allGone : cap-j = 0 := by omega
    rw [allGone] at prior
    simpa only [List.append_nil] using prior (.full _)
  have small : j < 56 := by omega
  have current := metadata.trans ((tables base.frame).mono fun _ hp => .inl hp)
  have dirC : (view c).regs[14].toNat = dir.val := by rw [di,directory]
  obtain ⟨_,find⟩ := search (b := b) (k := u) (dir := dir) handler front.ready front.kernel
    count scan small current dirC
  apply continueWith find
  rintro v d ⟨middle,keep,ct,di',pos',pick⟩
  have seen := before.trans middle
  have base' := base.after (keep.mono fun _ hp => hp.1)
  have staged' := data.frame space keep
  rcases pick with ⟨stop,none⟩ | ⟨pc,q,idx,candidate,best⟩
  · refine ⟨0,Resume.PlanCost.here ⟨seen,base',stop,j,bounded,ct,bytes,length,staged',?_⟩⟩
    rw [pos',pos]
    rw [pos] at none
    simpa only [List.append_nil] using prior (.done none)
  obtain ⟨name,named⟩ := names candidate
  have md := metadata.trans ((tables base'.frame).mono fun _ hp => .inl hp)
  obtain ⟨_,write⟩ := emit handler fd hm seen base' ct pc small idx md named staged' length
  apply continueWith write
  rintro t g ⟨body,more,dx,cursor,limit,out⟩
  have cap' : (memLoad (view g).ram 0x123fec8 64).toNat = cap := by
    rw [limit,keep.load (n := 64) (a := 0x123fec8) (by direct_bounds),
      mem.load (n := 64) (a := 0x123fec8) (by direct_bounds),capacity]
  have d' : (view g).regs[14].toNat = dir.val := by rw [dx,di',dirC]
  have length' : (bytes ++ dirent m q name).length = 72*(j+1) := by
    rw [List.length_append,length,length_dirent named]
    omega
  have prior' : Accumulated m dir start cap (view g).regs[12].toNat (cap-(j+1))
      (bytes ++ dirent m q name) := by
    rw [cursor]
    intro tail last rest
    rw [List.append_assoc]
    apply prior
    rw [show cap-j = cap-(j+1)+1 by omega]
    rw [pos] at candidate best
    exact .more candidate best named rest
  exact batch (j := j+1) (k := t) (a := g) (bytes := bytes ++ dirent m q name)
    search emit names fd handler hm metadata (seen.trans body) more cap' d' length' out prior'
termination_by 56 - j
decreasing_by omega

end Kernel.Proofs.Direct.ProcessFiles.Listing
