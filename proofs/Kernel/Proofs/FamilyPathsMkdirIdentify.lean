import Kernel.Proofs.FamilyPathsMkdirCounter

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

theorem inodeArea (hi : i < 256) : Inside Workspace (inodeAddr i) 8296 := by
  have := inodeAddr_bounds hi
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem inodeWrite {off n : Nat} {v : BitVec n} (hi : i < 256) (endAt : off+n/8 ≤ 8296) :
    Avoids (Widen Journal.kept) (Write.store (inodeAddr i + BitVec.ofNat 64 off) v).journal := by
  have := inodeAddr_bounds hi
  have ea := fieldAddr_toNat hi (c := off) (by omega)
  exact inodeStore (by omega) (by omega)

def identifiedRam (m : Ram) (i : Nat) : Ram :=
  let first := memStore m (inodeAddr i) (nextInode m)
  let mode := memLoad first 0x123fed0 64
  let counted := memStore first 0x4292e0 (nextInode m + 1)
  memStore counted (inodeAddr i + 16) (mode.setWidth 32)

structure MkdirWriting (m : Ram) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = BitVec.ofNat 64 (8296*i)
  name : x.regs[12] = Resolve.nameField i
  idx : x.regs[13] = bump i
  id : x.regs[15] = 0
  ram : x.ram = m

theorem MkdirCleared.identify (h : MkdirCleared m i x) (hi : i < 256) :
    PhysicalJournal.Cert 6 x (fun y =>
      y.pc = 0x20472c ∧ MkdirWriting (identifiedRam x.ram i) i y) := by
  have area := inodeArea hi
  have limits := inodeAddr_bounds hi
  refine loadCounter (markOther _ _ ip20470d rfl unchanged rfl) (by decide +kernel) rfl h.pc ?_
  jstep (markOther _ _ ip204714 rfl unchanged rfl) with [h.inode]
  · simpa using area.sub 0 8 (by decide)
  · exact inodeStore limits.1 (by omega)
  jstep (markOther _ _ ip204717 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip20471b rfl unchanged rfl) with []
  refine storeCounter (markOther _ _ ip20471e rfl unchanged rfl) (by decide +kernel) rfl rfl ?_
  jstep (markOther _ _ ip204725 rfl unchanged rfl) with [h.bx,Open.Mode.modeEa]
  · exact area.sub 16 4 (by decide)
  · exact inodeWrite (off := 16) hi (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
