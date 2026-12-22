import Kernel.Proofs.ProcessOutRemoveBytesKeep

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.FsRecovery.Inode (scanCost)
open Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback (unlinked)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.ProcessOutside
open Direct.ProcessOutside.PutJournal (EditCert editing)
open Direct.ProcessOutside.Remove (Covers Link LinkCert DetachCert ReleaseCert Scope forLink forPut forEdit)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert)
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Exit
  renaming success → successRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected
  renaming empty → emptyRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
  renaming locate → locateRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.Located
  renaming refs → refsRead
open Kernel.Proofs.OutRemoveRead.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink.Located
  renaming beginScan → beginRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat} {w : InitialWorld}

def PayloadEdit (rs : Regs) (m : Ram) (x : View) : Prop :=
  ∃ P cost, Scope P ∧ OtherCert P cost x (fun z => PathResultF rs m z ∧ Covers P z.ram)

theorem Selected.clearPayload (h : Selected .unlink i rs m j x) (pc : x.pc = 0x204a03) (hi : j < 256) :
    LinkCert j 1 x (fun y => y.pc = 0x204a0d ∧ Selected .unlink i rs (unlinked m j) j y) := by
  have ea : x.regs[Kind.unlink.offsetReg] + 0x222afc#64 = inodeAddr j + 28#64 := by
    rw [h.offset,linkEa]
  have area : Inside Workspace (x.regs[Kind.unlink.offsetReg] + 0x222afc#64) 4 := by
    rw [ea]
    exact (inodeArea hi).sub 28 4 (by decide)
  have safe : Avoids (Link j)
      (Write.store (x.regs[Kind.unlink.offsetReg] + 0x222afc#64) 0#32).journal := by
    rw [ea]
    exact ProcessOutside.Remove.linkStore hi
  have mem : memStore x.ram (x.regs[Kind.unlink.offsetReg] + 0x222afc#64) 0#32 = unlinked m j := by
    rw [ea,h.ram]
    rfl
  refine AvoidCert.issue (markOther _ _ ip204a03 rfl unchanged rfl) pc area
    (fun _ => safe) fun _ => ?_
  apply AvoidCert.done
  refine ⟨?_,⟨h.sp,h.bp,h.bx,h.stride,mem⟩,h.index,h.offset⟩
  change x.pc + 10 = _
  rw [pc]
  rfl

theorem Selected.detachPayload (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x2048d1) (hi : j < 256) :
    DetachCert j 1 x (fun y => y.pc = 0x2048dc ∧ Selected .rmdir i rs (detached m j) j y) := by
  have ea : x.regs[Kind.rmdir.offsetReg] + 0x222af8#64 = inodeAddr j + 24#64 := by
    rw [h.offset,Resolve.parentEa]
  have area : Inside Workspace (x.regs[Kind.rmdir.offsetReg] + 0x222af8#64) 8 := by
    rw [ea]
    exact (inodeArea hi).sub 24 8 (by decide)
  have safe : Avoids (ProcessOutside.Remove.Detach j)
      (Write.store (x.regs[Kind.rmdir.offsetReg] + 0x222af8#64) 0#64).journal := by
    rw [ea]
    exact ProcessOutside.Remove.detachStore hi
  have mem : memStore x.ram (x.regs[Kind.rmdir.offsetReg] + 0x222af8#64) 0#64 = detached m j := by
    rw [ea,h.ram]
    rfl
  refine AvoidCert.issue (markOther _ _ ip2048d1 rfl unchanged rfl) pc area
    (fun _ => safe) fun _ => ?_
  apply AvoidCert.done
  refine ⟨?_,⟨h.sp,h.bp,h.bx,h.stride,mem⟩,h.index,h.offset⟩
  change x.pc + 11 = _
  rw [pc]
  rfl

theorem Selected.invokePayload (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x2048d1)
    (hi : j < 256) : DetachCert j (1+1) x (Put rs m j) := by
  refine (h.detachPayload pc hi).bind (k := 1) ?_
  rintro y ⟨rip,sel⟩
  have idx : y.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := sel.index
  have sp : y.sp - 8 = 0x123fef8#64 := by simp [View.sp,View.reg,sel.sp]
  refine AvoidCert.call (markOther _ _ ip2048dc rfl unchanged rfl) 0x2032e0 0x2048e1
    (by decide +kernel) rfl (by decide) rip ?_ ?_ ?_
  · rw [sp]
    slot_guard []
  · rw [sp]
    exact (PutJournal.above (a := 0x123fef8) (v := 0x2048e1#64) (by decide) (by decide)).mono
      fun _ hp => hp.imp_right And.left
  rw [sp]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  all_goals simp [View.put,sel.bp,idx,sel.stride,sel.ram,putRam]

theorem Put.runPayload (h : Put rs m j x) (put : InodePutIntact) (lo : 4 ≤ j) (hi : j < 256)
    (old : RuntimeTables w m) (exit : Exit rs m) :
    ReleaseCert m j (putCost m j + 6) x
      (fun z => PathResultF rs m z ∧ Covers (ProcessOutside.Remove.Release m j) z.ram) := by
  have room : Room 0x123fef8 := ⟨by decide,by decide⟩
  have start : Change j 0x123fef8 m x.ram := by
    rw [h.ram]
    exact (Change.detach m lo hi room).trans (Change.call _ j room 0x2048e1)
  have inv := (start.effect.tables old).boot.fs
  have ret : memLoad x.ram 0x123fef8 64 = 0x2048e1 := by
    rw [h.ram,putRam]
    exact word64_at _ _ _
  have code := put
    hi (by decide) inv room.stack (by decide) h.pc h.sp h.arg ret
  have cost : Direct.FsRecovery.Inode.cost x.ram 0x123fef8 x.regs[5] j = putCost m j := by
    rw [h.ram,h.bp]
    rfl
  rw [cost] at code
  refine AvoidCert.bind (code.mono (T := ProcessOutside.Remove.Release m j) ?_) (k := 6) ?_
  · intro p hp
    rw [h.ram]
    exact hp.2
  rintro y ⟨out,eq⟩
  have done := start.trans (Change.put lo hi room out.effects)
  have stride := (out.regs 15 (by decide) (by decide)).trans h.stride
  refine (forPut m (forLink j (successRead (done.exit hi exit) (q := .rmdir)
    out.pc out.sp stride rfl))).weaken ?_
  intro z ret
  refine ⟨ret.resultF (by decide) (done.effectF hi room),?_⟩
  rw [ret.ram,eq,h.ram,h.bp]
  exact ProcessOutside.Remove.afterPut hi m

theorem Selected.rmdirPayload (h : Selected .rmdir i rs m j x) (put : InodePutIntact)
    (pc : x.pc = 0x20487c) (lo : 4 ≤ j) (hi : j < 256)
    (old : RuntimeTables w m) (exit : Exit rs m) : PayloadEdit rs m x := by
  rcases emptyRead h pc exit with ⟨cost,fail⟩ | ⟨cost,ready⟩
  · refine ⟨PutJournal.kept,cost,ProcessOutside.Remove.readScope,fail.weaken ?_⟩
    exact fun _ ret => ⟨ret.resultF (by decide) (.inputs (.refl _)),ProcessOutside.Remove.full _⟩
  refine ⟨_,cost+(2+(putCost m j + 6)),ProcessOutside.Remove.releaseScope m j,
    (forPut m (forLink j ready)).bind (k := 2+(putCost m j + 6)) ?_⟩
  rintro y ⟨rip,sel⟩
  refine ((sel.invokePayload rip hi).mono (T := ProcessOutside.Remove.Release m j) (fun _ hp => hp.1)).bind (k := putCost m j + 6) ?_
  exact fun _ called => called.runPayload put lo hi old exit

open Unlink

theorem Unlink.Located.freePayload (h : Located rs m j x) (pc : x.pc = 0x204a2c) (lo : 4 ≤ j)
    (hi : j < 256) (inv : RamfsInv poolWords m) (exit : Exit rs m) :
    EditCert j (3 + (scanCost m j 2048 + (4+6))) x
      (fun z => PathResultF rs m z ∧ inoSize z.ram j = 0) := by
  refine (editing j (beginRead h pc)).bind (k := scanCost m j 2048 + (4+6)) ?_
  rintro y ⟨ip,mode,zero,loc⟩
  have init : Scan poolWords m j 0 y.ram y.ram := by
    rw [loc.ram]
    exact ⟨.init inv,fun _ _ _ => rfl,fun _ _ => by simp [Seen]⟩
  refine (scanLoopOutside hi (by decide) loc.base ip zero init 2048 (by decide)).bind (k := 4+6) ?_
  intro z hz
  have base := (hz.keep 2 (by decide) (by decide)).trans loc.base
  have ptr := (hz.keep 0 (by decide) (by decide)).trans loc.ptr
  have atMode := (hz.keep 6 (by decide) (by decide)).trans mode
  have sp := (hz.keep 4 (by decide) (by decide)).trans loc.sp
  have stride := (hz.keep 15 (by decide) (by decide)).trans loc.stride
  have freed := hz.scan.toFreed
  rw [loc.ram] at freed
  have effect := Change.free lo hi (s := 0x123fef8) ⟨by decide,by decide⟩ freed
  refine (Unlink.headerOutside hi hz.pc base ptr atMode).bind (k := 6) ?_
  rintro u ⟨rip,regs,ram⟩
  refine (editing j (successRead (effect.exit hi exit) (q := .unlink) rip (by rw [regs,sp])
    (by rw [regs,stride]) ram)).weaken ?_
  intro v ret
  refine ⟨ret.resultF (by decide) (effect.effectF hi ⟨by decide,by decide⟩),?_⟩
  rw [ret.ram]
  exact SlotModel.FsRecovery.Close.clearSlot_size _ hi

theorem Selected.unlinkPayload (h : Selected .unlink i rs m j x) (pc : x.pc = 0x204a03)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) :
    PayloadEdit rs m x := by
  let n := unlinked m j
  have effect := Change.clearLink m lo hi (s := 0x123fef8) ⟨by decide,by decide⟩
  have saved : Exit rs n := effect.exit hi exit
  have finish : ∀ y, Unlink.Located rs n j y → y.pc = 0x204a9d →
      LinkCert j 6 y (fun z => PathResultF rs m z ∧ Covers (Link j) z.ram) := by
    intro y loc rip
    refine (forLink j (successRead saved (q := .unlink) rip loc.sp loc.stride loc.ram)).weaken ?_
    exact fun _ ret => ⟨ret.resultF (by decide) (effect.effectF hi ⟨by decide,by decide⟩),
      ProcessOutside.Remove.linked hi _⟩
  have id : LinkCert j (1+5) x (fun y =>
      y.pc = (if inoId n j = 0 then 0x204a9d else 0x204a23) ∧ Unlink.Located rs n j y) := by
    refine (h.clearPayload pc hi).bind (k := 5) ?_
    rintro y ⟨rip,sel⟩
    exact forLink j (locateRead sel rip lo hi)
  by_cases empty : inoId n j = 0
  · refine ⟨Link j,6+6,ProcessOutside.Remove.linkScope j,id.bind (k := 6) ?_⟩
    rintro y ⟨rip,loc⟩
    exact finish y loc (rip.trans (ite_eq_left empty))
  have checked : LinkCert j (6+2) x (fun y =>
      y.pc = (if inoRefs n j = 0 then 0x204a2c else 0x204a9d) ∧ Unlink.Located rs n j y) := by
    refine id.bind (k := 2) ?_
    rintro y ⟨rip,loc⟩
    exact forLink j (refsRead loc (rip.trans (ite_eq_right empty)) hi)
  by_cases unused : inoRefs n j = 0
  · let cost := 3 + (scanCost n j 2048 + (4+6))
    refine ⟨PutJournal.edited j,8+cost,ProcessOutside.Remove.editScope j,
      (forEdit checked).bind (k := cost) ?_⟩
    rintro y ⟨rip,loc⟩
    have inv := (effect.effect.tables old).boot.fs
    refine (loc.freePayload (rip.trans (ite_eq_left unused)) lo hi inv saved).weaken ?_
    rintro _ ⟨ret,zero⟩
    exact ⟨ret.before (effect.effectF hi ⟨by decide,by decide⟩), ProcessOutside.Remove.released hi zero⟩
  · refine ⟨Link j,8+6,ProcessOutside.Remove.linkScope j,checked.bind (k := 6) ?_⟩
    rintro y ⟨rip,loc⟩
    exact finish y loc (rip.trans (ite_eq_right unused))

theorem Selected.editPayload (sel : Selected q i rs m j x) (put : InodePutIntact)
    (pc : x.pc = q.edit)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) :
    PayloadEdit rs m x := by
  cases q
  · exact sel.rmdirPayload put pc lo hi old exit
  · exact sel.unlinkPayload pc lo hi old exit

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
