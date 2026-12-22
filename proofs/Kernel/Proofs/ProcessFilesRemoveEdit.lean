import Kernel.Proofs.FamilyPathsUnlinkFilterEdit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.FsRecovery.Inode (scanCost header_frame)
open Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback (unlinked)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {j : Nat} {x : View} {m : Ram} {rs : Regs} {w : InitialWorld}

open Unlink

def Cleared (m : Ram) (j : Nat) (n : Ram) : Prop :=
  ∃ z, Freed poolWords j 2048 m z ∧ ReleasedBits poolWords m (clearSlot z j) j ∧
    inoRefs m j = 0 ∧ n = clearSlot z j

def Edited (rs : Regs) (m : Ram) (j : Nat) (x : View) : Prop :=
  PathResultF rs m x ∧ x.regs[0] = 0 ∧
    (x.ram = unlinked m j ∨ Cleared (unlinked m j) j x.ram)

theorem Unlink.Located.freeExact (h : Located rs m j x) (pc : x.pc = 0x204a2c) (lo : 4 ≤ j)
    (hi : j < 256) (inv : RamfsInv poolWords m) (exit : Exit rs m) (unused : inoRefs m j = 0) :
    PhysicalJournal.Cert (3 + (scanCost m j 2048 + (4+6))) x
      (fun y => PathResultF rs m y ∧ y.regs[0] = 0 ∧ Cleared m j y.ram) := by
  refine (h.beginScan pc).bind (m := scanCost m j 2048 + (4+6)) ?_
  rintro y ⟨ip,mode,zero,loc⟩
  have init : Scan poolWords m j 0 y.ram y.ram := by
    rw [loc.ram]
    exact ⟨.init inv,fun _ _ _ => rfl,fun _ _ => by simp [Seen]⟩
  refine (scanLoop hi (by decide) loc.base ip zero init 2048 (by decide)).bind (m := 4+6) ?_
  intro z hz
  have base := (hz.keep 2 (by decide) (by decide)).trans loc.base
  have ptr := (hz.keep 0 (by decide) (by decide)).trans loc.ptr
  have atMode := (hz.keep 6 (by decide) (by decide)).trans mode
  have sp := (hz.keep 4 (by decide) (by decide)).trans loc.sp
  have stride := (hz.keep 15 (by decide) (by decide)).trans loc.stride
  have freed := hz.scan.toFreed
  rw [loc.ram] at freed
  have bits := hz.scan.finish (by decide) hi (header_frame hi z.ram)
  have effect := Change.free lo hi (s := 0x123fef8) ⟨by decide,by decide⟩ freed
  refine (Unlink.header hi hz.pc base ptr atMode).bind (m := 6) ?_
  rintro u ⟨rip,regs,ram⟩
  refine ((effect.exit hi exit).success (q := .unlink) rip (by rw [regs,sp])
    (by rw [regs,stride]) ram).weaken ?_
  exact fun _ ret => ⟨ret.resultF (by decide) (effect.effectF hi ⟨by decide,by decide⟩),
    ret.value,_,freed,bits,unused,ret.ram⟩

theorem Selected.unlinkExact (h : Selected .unlink i rs m j x) (pc : x.pc = 0x204a03)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) :
    ∃ cost, PhysicalJournal.Cert cost x (Edited rs m j) := by
  let n := unlinked m j
  have effect := Change.clearLink m lo hi (s := 0x123fef8) ⟨by decide,by decide⟩
  have saved : Exit rs n := effect.exit hi exit
  have finish : ∀ y, Unlink.Located rs n j y → y.pc = 0x204a9d →
      PhysicalJournal.Cert 6 y (Edited rs m j) := by
    intro y loc rip
    refine (saved.success (q := .unlink) rip loc.sp loc.stride loc.ram).weaken ?_
    exact fun _ ret => ⟨ret.resultF (by decide) (effect.effectF hi ⟨by decide,by decide⟩),
      ret.value,.inl ret.ram⟩
  have id : PhysicalJournal.Cert (1+5) x (fun y =>
      y.pc = (if inoId n j = 0 then 0x204a9d else 0x204a23) ∧ Unlink.Located rs n j y) := by
    refine (h.clear pc hi).bind (m := 5) ?_
    rintro y ⟨rip,sel⟩
    exact Unlink.locate sel rip lo hi
  by_cases empty : inoId n j = 0
  · refine ⟨6+6,id.bind (m := 6) ?_⟩
    rintro y ⟨rip,loc⟩
    exact finish y loc (rip.trans (ite_eq_left empty))
  have checked : PhysicalJournal.Cert (6+2) x (fun y =>
      y.pc = (if inoRefs n j = 0 then 0x204a2c else 0x204a9d) ∧ Unlink.Located rs n j y) := by
    refine id.bind (m := 2) ?_
    rintro y ⟨rip,loc⟩
    exact loc.refs (rip.trans (ite_eq_right empty)) hi
  by_cases unused : inoRefs n j = 0
  · let cost := 3 + (scanCost n j 2048 + (4+6))
    refine ⟨8+cost,checked.bind (m := cost) ?_⟩
    rintro y ⟨rip,loc⟩
    have inv := (effect.effect.tables old).boot.fs
    refine (loc.freeExact (rip.trans (ite_eq_left unused)) lo hi inv saved unused).weaken ?_
    exact fun _ ret => ⟨ret.1.before (effect.effectF hi ⟨by decide,by decide⟩),
      ret.2.1,.inr ret.2.2⟩
  · refine ⟨8+6,checked.bind (m := 6) ?_⟩
    rintro y ⟨rip,loc⟩
    exact finish y loc (rip.trans (ite_eq_right unused))

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
