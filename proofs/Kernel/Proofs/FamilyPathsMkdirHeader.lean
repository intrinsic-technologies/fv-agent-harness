import Kernel.Proofs.FamilyPathsMkdirIdentify

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i : Nat}

def ownerRam (m : Ram) (i : Nat) : Ram :=
  let uid := memLoad m 0x123fee4 32
  let a := memStore m (inodeAddr i + 20) uid
  let dir := memLoad a 0x123fec8 64
  memStore a (inodeAddr i + 24) (dir.setWidth 32)

def headerRam (m : Ram) (i : Nat) : Ram :=
  memStore (ownerRam m i) (inodeAddr i + 28) 1#32

theorem MkdirWriting.owner (h : MkdirWriting m i x) (pc : x.pc = 0x20472c) (hi : i < 256) :
    PhysicalJournal.Cert 4 x (fun y => y.pc = 0x20473f ∧ MkdirWriting (ownerRam m i) i y) := by
  have area := inodeArea hi
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20472c rfl unchanged rfl) with [h.bp,h.ram]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip20472f rfl unchanged rfl) with [h.bx,Resolve.uidEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 20 4 (by decide)
  · exact inodeWrite (off := 20) hi (by decide)
  jstep (markOther _ _ ip204735 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip204739 rfl unchanged rfl) with [h.bx,Resolve.parentEa]
  · exact area.sub 24 4 (by decide)
  · exact inodeWrite (off := 24) hi (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem MkdirWriting.linkOne (h : MkdirWriting m i x) (pc : x.pc = 0x20473f) (hi : i < 256) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = 0x204750 ∧ y.regs[0] = 0 ∧ MkdirWriting (memStore m (inodeAddr i + 28) 1#32) i y) := by
  have ea : x.regs[3] + 0x222afc#64 = inodeAddr i + 28#64 := by rw [h.bx,linkEa]
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ ip20473f rfl unchanged rfl) rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.regs[3] + 0x222afc#64) 4
    rw [ea]
    exact (inodeArea hi).sub 28 4 (by decide)
  · change Avoids (Widen Journal.kept) (Write.store (x.regs[3] + 0x222afc#64) 1#32).journal
    rw [ea]
    exact inodeWrite (off := 28) (v := 1#32) hi (by decide)
  change PhysicalJournal.Cert 2
    ⟨0x204749,x.regs,x.flags,memStore x.ram (x.regs[3] + 0x222afc#64) 1#32⟩ _
  rw [ea,h.ram]
  jstep (markOther _ _ ip204749 rfl unchanged rfl) with []
  jstep (markOther _ _ ip20474b rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem MkdirWriting.header (h : MkdirWriting m i x) (pc : x.pc = 0x20472c) (hi : i < 256) :
    PhysicalJournal.Cert 7 x (fun y =>
      y.pc = 0x204750 ∧ y.regs[0] = 0 ∧ MkdirWriting (headerRam m i) i y) :=
  (h.owner pc hi).bind (m := 3) fun _ next => next.2.linkOne next.1 hi

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
