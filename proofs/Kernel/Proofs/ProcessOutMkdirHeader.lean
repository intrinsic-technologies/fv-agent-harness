import Kernel.Proofs.ProcessFilesMkdir

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.MkdirOutside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat)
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

variable {m : Ram} {x : View} {i : Nat}

open Kernel.Proofs.Direct.FsRun.Paths (OtherRecords)

def Field (i off : Nat) (p : Addr) : Prop :=
  OtherRecords i p ∨ Window ((inodeAddr i).toNat + off) 4 p

def Kept (i off : Nat) (p : Addr) : Prop :=
  Widen Journal.kept p ∨ Field i off p

abbrev Code (i off : Nat) := Avoid.OtherCert (Kept i off)

private theorem protect {off n : Nat} {a : Addr} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (up : a.toNat + n/8 ≤ 0x4292e8)
    (away : ∀ p, Window a.toNat (n/8) p → ¬ Field i off p) :
    Avoids (Kept i off) (Write.store a v).journal := by
  have old := inodeStore (v := v) lo up
  have extra : Avoids (Field i off) (Write.store a v).journal :=
    .store old.1 away (by omega)
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (extra.2 p b mem)⟩

theorem fieldStore {off d n : Nat} {a : Addr} {v : BitVec n} (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + d) (up : d+n/8 ≤ 8296)
    (away : d+n/8 ≤ off ∨ off+4 ≤ d) :
    Avoids (Kept i off) (Write.store a v).journal := by
  have := inodeAddr_bounds hi
  refine protect (by omega) (by omega) ?_
  intro p hit
  unfold Window at hit
  rintro (other|field)
  · exact other.2.1 ⟨by omega,by omega⟩
  · unfold Window at field
    omega

private theorem fieldWrite {off d n : Nat} {v : BitVec n} (hi : i < 256)
    (up : d+n/8 ≤ 8296) (away : d+n/8 ≤ off ∨ off+4 ≤ d) :
    Avoids (Kept i off) (Write.store (inodeAddr i + BitVec.ofNat 64 d) v).journal :=
  fieldStore hi (fieldAddr_toNat hi (c := d) (by omega)) up away

private theorem counterWrite {v : BitVec 64} (hi : i < 256) :
    Avoids (Kept i 28) (Write.store 0x4292e0 v).journal := by
  have := inodeAddr_bounds hi
  refine protect (by decide) (by decide) ?_
  intro p hit
  change Window 0x4292e0 8 p at hit
  rintro (other|field)
  · exact other.2.2 hit
  · unfold Window at hit field
    omega

variable {n : Nat} {Q : View → Prop} {pc : Addr} {d : BitVec 32}

private theorem readCounter (site : OtherSite pc (Direct.Form.load64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (next : pc+7 = 0x204714) (ip : x.pc = pc)
    (cont : Code i 28 n
      ⟨0x204714,x.put 0 (nextInode x.ram),x.flags,x.ram⟩ Q) :
    Code i 28 (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  change Code i 28 n ⟨x.pc+7,x.put 0
    (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
  rw [ip,rip,next]
  exact cont

private theorem writeCounter (hi : i < 256) (site : OtherSite pc (SlotModel.Form.store64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (next : pc+7 = 0x204725) (ip : x.pc = pc)
    (cont : Code i 28 n
      ⟨0x204725,x.regs,x.flags,memStore x.ram 0x4292e0 x.regs[0]⟩ Q) :
    Code i 28 (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  · change Avoids (Kept i 28)
      (Write.store (x.pc+7+d.signExtend 64) x.regs[0]).journal
    rw [ip,rip]
    exact counterWrite hi
  change Code i 28 n ⟨x.pc+7,x.regs,x.flags,
    memStore x.ram (x.pc+7+d.signExtend 64) x.regs[0]⟩ Q
  rw [ip,rip,next]
  exact cont

theorem identify (h : MkdirCleared m i x) (hi : i < 256) :
    Code i 28 6 x (fun y =>
      y.pc = 0x20472c ∧ MkdirWriting (identifiedRam x.ram i) i y) := by
  have area := inodeArea hi
  refine readCounter (markOther _ _ ip20470d rfl unchanged rfl) (by decide +kernel) rfl h.pc ?_
  jstep (markOther _ _ ip204714 rfl unchanged rfl) with [h.inode]
  · simpa using area.sub 0 8 (by decide)
  · exact fieldStore (d := 0) hi rfl (by decide) (by decide)
  jstep (markOther _ _ ip204717 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip20471b rfl unchanged rfl) with []
  refine writeCounter hi (markOther _ _ ip20471e rfl unchanged rfl) (by decide +kernel) rfl rfl ?_
  jstep (markOther _ _ ip204725 rfl unchanged rfl) with [h.bx,Open.Mode.modeEa]
  · exact area.sub 16 4 (by decide)
  · exact fieldWrite (d := 16) hi (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem owner (h : MkdirWriting m i x) (pc : x.pc = 0x20472c) (hi : i < 256) :
    Code i 28 4 x (fun y => y.pc = 0x20473f ∧ MkdirWriting (ownerRam m i) i y) := by
  have area := inodeArea hi
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20472c rfl unchanged rfl) with [h.bp,h.ram]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip20472f rfl unchanged rfl) with [h.bx,Resolve.uidEa,KernelObjects.Ramfs.zext32_low]
  · exact area.sub 20 4 (by decide)
  · exact fieldWrite (d := 20) hi (by decide) (by decide)
  jstep (markOther _ _ ip204735 rfl unchanged rfl) with [h.bp]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip204739 rfl unchanged rfl) with [h.bx,Resolve.parentEa]
  · exact area.sub 24 4 (by decide)
  · exact fieldWrite (d := 24) hi (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem linkOne (h : MkdirWriting m i x) (pc : x.pc = 0x20473f) (hi : i < 256) :
    Code i 24 3 x (fun y =>
      y.pc = 0x204750 ∧ y.regs[0] = 0 ∧ MkdirWriting (memStore m (inodeAddr i + 28) 1#32) i y) := by
  have ea : x.regs[3] + 0x222afc#64 = inodeAddr i + 28#64 := by rw [h.bx,linkEa]
  apply AvoidCert.atPc pc
  refine AvoidCert.issue (markOther _ _ ip20473f rfl unchanged rfl) rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.regs[3] + 0x222afc#64) 4
    rw [ea]
    exact (inodeArea hi).sub 28 4 (by decide)
  · change Avoids (Kept i 24) (Write.store (x.regs[3] + 0x222afc#64) 1#32).journal
    rw [ea]
    exact fieldWrite (d := 28) (v := 1#32) hi (by decide) (by decide)
  change Code i 24 2
    ⟨0x204749,x.regs,x.flags,memStore x.ram (x.regs[3] + 0x222afc#64) 1#32⟩ _
  rw [ea,h.ram]
  jstep (markOther _ _ ip204749 rfl unchanged rfl) with []
  jstep (markOther _ _ ip20474b rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

theorem prepare (h : MkdirCleared m i x) (hi : i < 256) :
    Code i 28 (6+4) x (fun y =>
      y.pc = 0x20473f ∧ MkdirWriting (ownerRam (identifiedRam x.ram i) i) i y) :=
  (identify h hi).bind (k := 4) fun _ step => owner step.2 step.1 hi

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.MkdirOutside
