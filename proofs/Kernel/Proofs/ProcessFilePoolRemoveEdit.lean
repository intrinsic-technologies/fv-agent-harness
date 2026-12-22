import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ProcessOutRemoveBytes
import Kernel.Proofs.ProcessFilePoolWalk

namespace Kernel.Proofs.Direct.ProcessOutside.Remove
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Registry.PC
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (Avoids)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRun.Paths.Remove (putRam)
open SlotModel.FsRecovery.Inode (output)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def LiveCovers (P : Addr → Prop) (m : Ram) : Prop :=
  ∀ u : Files.Inode, (u = 0 ∨ Files.generation m u ≠ 0) → ∀ p, Payload u p → P p

variable {m : Ram} {i : Nat}

theorem liveFull (m : Ram) : LiveCovers PutJournal.kept m :=
  fun _ _ _ hp => .inr hp.table

theorem liveLinked (hi : i < 256) (m : Ram) : LiveCovers (Link i) m :=
  fun _ _ _ hp => hp.link hi

theorem liveReleased (lo : 4 ≤ i) (hi : i < 256) (clear : inoId m i = 0) :
    LiveCovers (PutJournal.edited i) m := by
  intro u live p hp
  have ne : i ≠ u.val := by
    intro eq
    rcases live with root | nz
    · rw [root] at eq
      change i = 0 at eq
      omega
    rw [ProcessFiles.generation_read,← eq] at nz
    exact nz clear
  have apart := inodeAddr_apart hi u.isLt ne
  have slot := hp.slot
  exact .inr ⟨hp.table,.inl (by unfold Window at slot ⊢; omega)⟩

theorem liveAfterPut (hi : i < 256) (m : Ram) :
    LiveCovers (Release m i) (output (putRam m i) 0x123fef8 0x123ff10 i) := by
  intro u live p hp
  refine ⟨hp.detach hi,PutKeptIntact.surviving (m := putRam m i) hi u.isLt
    (s := 0x123fef8) (bp := 0x123ff10) ⟨by decide,by decide⟩ ?_ p hp.slot⟩
  rcases live with root | nz
  · exact .inl (congrArg Fin.val root)
  rw [ProcessFiles.generation_read] at nz
  exact .inr (.inl nz)

end Kernel.Proofs.Direct.ProcessOutside.Remove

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
open Direct.ProcessOutside.Remove (LiveCovers Link LinkCert ReleaseCert Scope forLink forPut forEdit)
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

def LiveEdit (rs : Regs) (m : Ram) (x : View) : Prop :=
  ∃ P cost, Scope P ∧ OtherCert P cost x (fun z => PathResultF rs m z ∧ LiveCovers P z.ram)

open Unlink

theorem Unlink.Located.freeLive (h : Located rs m j x) (pc : x.pc = 0x204a2c) (lo : 4 ≤ j)
    (hi : j < 256) (inv : RamfsInv poolWords m) (exit : Exit rs m) :
    EditCert j (3 + (scanCost m j 2048 + (4+6))) x
      (fun z => PathResultF rs m z ∧ inoId z.ram j = 0) := by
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
  exact ProcessFiles.clearGeneration hi _

theorem Selected.unlinkLive (h : Selected .unlink i rs m j x) (pc : x.pc = 0x204a03)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) :
    LiveEdit rs m x := by
  let n := unlinked m j
  have effect := Change.clearLink m lo hi (s := 0x123fef8) ⟨by decide,by decide⟩
  have saved : Exit rs n := effect.exit hi exit
  have finish : ∀ y, Unlink.Located rs n j y → y.pc = 0x204a9d →
      LinkCert j 6 y (fun z => PathResultF rs m z ∧ LiveCovers (Link j) z.ram) := by
    intro y loc rip
    refine (forLink j (successRead saved (q := .unlink) rip loc.sp loc.stride loc.ram)).weaken ?_
    exact fun _ ret => ⟨ret.resultF (by decide) (effect.effectF hi ⟨by decide,by decide⟩),
      ProcessOutside.Remove.liveLinked hi _⟩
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
    refine (loc.freeLive (rip.trans (ite_eq_left unused)) lo hi inv saved).weaken ?_
    rintro _ ⟨ret,zero⟩
    exact ⟨ret.before (effect.effectF hi ⟨by decide,by decide⟩), ProcessOutside.Remove.liveReleased lo hi zero⟩
  · refine ⟨Link j,8+6,ProcessOutside.Remove.linkScope j,checked.bind (k := 6) ?_⟩
    rintro y ⟨rip,loc⟩
    exact finish y loc (rip.trans (ite_eq_right unused))

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

copy_replay Kernel.Proofs.FilePoolRemove [
  Kernel.Proofs.Direct.ProcessOutside.Remove.Covers =>
    Kernel.Proofs.Direct.ProcessOutside.Remove.LiveCovers,
  Kernel.Proofs.Direct.ProcessOutside.Remove.afterPut =>
    Kernel.Proofs.Direct.ProcessOutside.Remove.liveAfterPut,
  Kernel.Proofs.Direct.ProcessOutside.Remove.full =>
    Kernel.Proofs.Direct.ProcessOutside.Remove.liveFull,
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.PayloadEdit =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.LiveEdit,
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.unlinkPayload =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.unlinkLive
] in Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.editPayload
