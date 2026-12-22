import Kernel.Proofs.FsSyscallOpenFill
import Kernel.Proofs.FamilyPathsMkdirHeader

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}

theorem loadCounterAt (site : OtherSite pc (Direct.Form.load64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (nx : pc+7 = next) (ip : x.pc = pc)
    (cont : PhysicalJournal.Cert n
      ⟨next,x.put 0 (Paths.nextInode x.ram),x.flags,x.ram⟩ Q) :
    PhysicalJournal.Cert (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  change PhysicalJournal.Cert n ⟨x.pc+7,x.put 0
    (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
  rw [ip,rip,nx]
  exact cont

theorem storeCounterAt (site : OtherSite pc (SlotModel.Form.store64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (nx : pc+7 = next) (ip : x.pc = pc)
    (cont : PhysicalJournal.Cert n
      ⟨next,x.regs,x.flags,memStore x.ram 0x4292e0 x.regs[0]⟩ Q) :
    PhysicalJournal.Cert (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  · change Avoids (Widen Registry.PC.Journal.kept)
      (Write.store (x.pc+7+d.signExtend 64) x.regs[0]).journal
    rw [ip,rip]
    exact Paths.inodeStore (by decide) (by decide)
  change PhysicalJournal.Cert n ⟨x.pc+7,x.regs,x.flags,
    memStore x.ram (x.pc+7+d.signExtend 64) x.regs[0]⟩ Q
  rw [ip,rip,nx]
  exact cont

def openIdRam (r : Ram) (i : Nat) : Ram :=
  let first := memStore r (inodeAddr i) (Paths.nextInode r)
  let counted := memStore first 0x4292e0#64 (Paths.nextInode r + 1#64)
  let mode := memStore counted (inodeAddr i + 16#64) (memLoad first 0x123fe90#64 32)
  let owner := memStore mode (inodeAddr i + 20#64) (memLoad mode 0x123fe8c#64 32)
  memStore owner (inodeAddr i + 24#64) (memLoad owner 0x123fe94#64 32)

def openHeadRam (r : Ram) (i : Nat) : Ram :=
  memStore (openIdRam r i) (inodeAddr i + 28) 1#32

structure OpenWriting (m : Ram) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fe80
  bp : x.regs[5] = 0x123fec0
  bx : x.regs[3] = BitVec.ofNat 64 (8296*i)
  name : x.regs[12] = 0x629400
  idx : x.regs[14] = bump i
  field : x.regs[15] = Resolve.nameField i
  id : x.regs[13] = 0
  ram : x.ram = m

theorem OpenCleared.identify (h : OpenCleared m i x) (hi : i < 256) :
    PhysicalJournal.Cert 11 x (fun y => y.pc = 0x203c01 ∧ OpenWriting (openIdRam x.ram i) i y) := by
  have area := Paths.inodeArea hi
  have limits := inodeAddr_bounds hi
  refine loadCounterAt (markOther _ _ FsRun.OpenAlloc.ip203bce rfl unchanged rfl)
    (by decide +kernel) rfl h.pc ?_
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bd5 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bd9 rfl unchanged rfl) with [h.saved]
  · simpa using area.sub 0 8 (by decide)
  · exact Paths.inodeStore limits.1 (by omega)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bdc rfl unchanged rfl) with [Direct.Form.inc64]
  refine storeCounterAt (markOther _ _ FsRun.OpenAlloc.ip203bdf rfl unchanged rfl)
    (by decide +kernel) rfl rfl ?_
  jstep (markOther _ _ FsRun.OpenAlloc.ip203be6 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203be9 rfl unchanged rfl) with
    [h.bx,Open.Mode.modeEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 16 4 (by decide)
  · exact Paths.inodeWrite (off := 16) hi (by decide)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bef rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bf2 rfl unchanged rfl) with
    [h.bx,Resolve.uidEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 20 4 (by decide)
  · exact Paths.inodeWrite (off := 20) hi (by decide)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bf8 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bfb rfl unchanged rfl) with
    [h.bx,Resolve.parentEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 24 4 (by decide)
  · exact Paths.inodeWrite (off := 24) hi (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.bx]
  · simp [h.name]
  · simp [h.idx]
  · simp [h.field]
  · simp [h.id]
  · simp only [openIdRam,Paths.nextInode]

theorem OpenWriting.linkOne (h : OpenWriting m i x) (pc : x.pc = 0x203c01) (hi : i < 256) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = 0x203c10 ∧ y.regs[0] = 0 ∧ OpenWriting (memStore m (inodeAddr i + 28) 1#32) i y) := by
  have ea : x.regs[3] + 0x222afc#64 = inodeAddr i + 28#64 := by rw [h.bx,Paths.linkEa]
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ FsRun.OpenAlloc.ip203c01 rfl unchanged rfl) rfl ?_
    (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.regs[3] + 0x222afc#64) 4
    rw [ea]
    exact (Paths.inodeArea hi).sub 28 4 (by decide)
  · change Avoids (Widen Journal.kept) (Write.store (x.regs[3] + 0x222afc#64) 1#32).journal
    rw [ea]
    exact Paths.inodeWrite (off := 28) (v := 1#32) hi (by decide)
  change PhysicalJournal.Cert 2
    ⟨0x203c0b,x.regs,x.flags,memStore x.ram (x.regs[3] + 0x222afc#64) 1#32⟩ _
  rw [ea,h.ram]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c0b rfl unchanged rfl) with []
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c0d rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem OpenCleared.header (h : OpenCleared m i x) (hi : i < 256) :
    PhysicalJournal.Cert 14 x (fun y =>
      y.pc = 0x203c10 ∧ y.regs[0] = 0 ∧ OpenWriting (openHeadRam x.ram i) i y) :=
  AvoidCert.bind (n := 11) (k := 3) (h.identify hi) fun _ next => next.2.linkOne next.1 hi

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
