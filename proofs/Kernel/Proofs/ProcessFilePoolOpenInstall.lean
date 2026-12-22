import Kernel.Proofs.ProcessFilePoolOpenOfile

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Pool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Direct.FsRecovery.Fork (slot_addr flag_addr)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool (Masked Cell narrow fdWrite fdWrite0)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen LeafCert widenStore)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (widen_kept)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {p : Fin 16} {d : Fin 32} {j : Fin 128} {x : View} {r : Regs}

theorem run (pc : x.pc = 0x203eac) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Transport.proc lm p) (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) :
    LeafCert (Masked (Cell p d)) 8 x (Post x p d j) := by
  have slot := FsRecovery.Fork.slot p d
  have word : memLoad x.ram 0x123fed8#64 64 = BitVec.ofNat 64 d.val := fd
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip203eac rfl unchanged rfl) with [idx]
  jstep (markOther _ _ ip203eae rfl unchanged rfl) with [bp,word]
  · slot_guard [bp]
  jstep (markOther _ _ ip203eb2 rfl unchanged rfl) with [Fcntl.store16X,proc,word,slot_addr]
  · simpa using slot.sub 0 2 (by decide)
  · exact fdWrite0 p d (by decide)
  jstep (markOther _ _ ip203ebb rfl unchanged rfl) with
    [Direct.FsRecovery.Inode.shr32,Direct.FsRecovery.Inode.shr_value]
  jstep (markOther _ _ ip203ebe rfl unchanged rfl) with
    [andBL,Direct.PrepParams.byteAlu,Direct.UserMap.and_value]
  jstep (markOther _ _ ip203ec1 rfl unchanged rfl) with
    [proc,flag_addr,Direct.PrepParams.low_byte,Direct.UserMap.and_value]
  · exact slot.sub 2 1 (by decide)
  · exact fdWrite p d 2 (by decide)
  jstep (markOther _ _ ip203ec9 rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip203ecc rfl unchanged rfl) 0x203efe (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [bump]
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [update,inc_number,flag_value] <;> rfl

theorem complete (pc : x.pc = 0x203eac) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) (saved : Saved r x.ram) :
    LeafCert (Masked (Cell p d)) 16 x (Complete r x p d j) := by
  refine AvoidCert.bind (n := 8) (k := 8) (run pc bp proc idx fd) ?_
  intro y h
  have rsp := (h.keep 4 (by decide) (by decide)).trans sp
  apply ((Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore h.pc rsp
    (h.saved saved)).mono narrow).weaken
  intro z u
  exact ⟨u.pc,u.sp,u.ax.trans h.ax,u.bx,u.bp,u.r12,u.r13,u.r14,u.r15,u.ram.trans h.ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Pool

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Pool
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool (Masked Row narrow)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (widen_kept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i k words : Nat} {rs : Regs} {p : Fin 16} {d : Fin 32}

theorem run (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    LeafCert (Masked (Row (choice x))) (13 + Ofile.cost (stack x)) x (Post x i) := by
  refine AvoidCert.bind ((Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Mode.prepare
    hi pc sp bp ino).mono narrow) ?_
  intro y h
  have ret : memLoad y.ram 0x123fec8 64 = 0x203e75 := by rw [h.ram,back]
  have steps := Ofile.Pool.run hi h.pc h.sp h.kind h.obj ret
  rw [h.ram] at steps
  exact steps.weaken fun _ result => ⟨y,h,result⟩

theorem allocate (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    LeafCert (Masked (Row (choice x))) (cost x) x (After x i (choice x)) := by
  unfold cost
  refine AvoidCert.bind (run hi pc sp bp ino) ?_
  rintro z ⟨y,h,g⟩
  exact (Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Mode.follow h g).mono narrow

theorem existingError (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (old : x.regs[13].setWidth 32 = 0) (before : Saved rs x.ram) (full : choice x = none) :
    LeafCert (Masked (Row none)) (cost x + 10) x (Exhausted rs x i) := by
  have start := allocate hi pc sp bp ino
  rw [full] at start
  refine AvoidCert.bind start ?_
  intro y h
  have next : y.pc = 0x203ece := h.pc
  have state : y.regs[13].setWidth 32 = 0 := by rw [h.created,old]
  exact ((Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Route.exhausted next h.sp
    state (h.saved hi before)).mono narrow).weaken fun _ ret => ⟨y,h,ret⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Pool
