import Kernel.Proofs.FsSyscallOpenTailKept

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
registry_journal SlotModel.FsRun.Open.Mode.follow
registry_journal SlotModel.FsRun.Open.Route.exhausted
registry_journal SlotModel.FsRun.Open.restore
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
leaf_journal SlotModel.FsRun.Open.Mode.follow
leaf_journal SlotModel.FsRun.Open.Route.exhausted
leaf_journal SlotModel.FsRun.Open.restore
end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Direct.FsRecovery.Fork (slot_addr flag_addr)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen LeafCert widenStore)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (widen_kept)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {p : Fin 16} {d : Fin 32} {j : Fin 128} {x : View} {r : Regs}

theorem fdWrite (p : Fin 16) (d : Fin 32) {n : Nat} {v : BitVec n} (off : Nat)
    (fit : off + n/8 ≤ 4) :
    Avoids (Widen ReleaseAll) (Write.store (fdAddr lm p d + BitVec.ofNat 64 off) v).journal := by
  have base := FsRecovery.descriptor_nat p d
  have := p.isLt
  have := d.isLt
  have ea : (fdAddr lm p d + BitVec.ofNat 64 off).toNat =
      0x20d210 + 912*p.val + 776 + 4*d.val + off := by
    rw [BitVec.toNat_add,base,BitVec.toNat_ofNat]
    omega
  apply widenStore (FsRecovery.Close.avoid_fdArea p (by omega) (by omega)) (by omega)
  intro q hq hit
  unfold Window at hq
  rcases hit with (u | ⟨k,h⟩) | pid | (c | dd) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : p.val = k.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at c
    omega
  · unfold Window at dd
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem fdWrite0 (p : Fin 16) (d : Fin 32) {n : Nat} {v : BitVec n} (fit : n/8 ≤ 4) :
    Avoids (Widen ReleaseAll) (Write.store (fdAddr lm p d) v).journal := by
  have base := FsRecovery.descriptor_nat p d
  have := p.isLt
  have := d.isLt
  apply widenStore (FsRecovery.Close.avoid_fdArea p (by omega) (by omega)) (by omega)
  intro q hq hit
  unfold Window at hq
  rcases hit with (u | ⟨k,h⟩) | pid | (c | dd) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : p.val = k.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at c
    omega
  · unfold Window at dd
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem run (pc : x.pc = 0x203eac) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Transport.proc lm p) (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) :
    LeafCert ReleaseAll 8 x (Post x p d j) := by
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
    LeafCert ReleaseAll 16 x (Complete r x p d j) := by
  refine AvoidCert.bind (n := 8) (k := 8) (run pc bp proc idx fd) ?_
  intro y h
  have rsp := (h.keep 4 (by decide) (by decide)).trans sp
  apply ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore h.pc rsp
    (h.saved saved)).mono widen_kept).weaken
  intro z u
  exact ⟨u.pc,u.sp,u.ax.trans h.ax,u.bx,u.bp,u.r12,u.r13,u.r14,u.r15,u.ram.trans h.ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Route.Lift
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv SecretInv inodeAddr_bounds)
open Direct.FsRecovery.Inode (saved_frame)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (widen_kept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i words : Nat} {r : Regs} {p : Fin 16} {d : Fin 32} {j : Fin 128}

theorem complete (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e7a) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) (saved : Saved r x.ram) :
    LeafCert ReleaseAll (cost x.ram i x.regs[3] x.regs[13] + 16) x (Success r x words i p d j) := by
  refine AvoidCert.bind ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Route.run
    hi hw inv pc sp base ino).mono widen_kept) ?_
  intro y h
  have finish := Publish.Lift.complete h.pc h.sp (h.bp.trans bp) (h.proc.trans proc)
    (j := j) (d := d) (h.file.trans idx) ((h.fd hi).trans fd) (h.saved hi saved)
  exact finish.weaken fun _ result => ⟨y,h,result⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Route.Lift

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
open Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen (widen_kept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i k words : Nat} {rs : Regs} {p : Fin 16} {d : Fin 32}

theorem run (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    LeafCert ReleaseAll (13 + Ofile.cost (stack x)) x (Post x i) := by
  refine AvoidCert.bind ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Mode.prepare
    hi pc sp bp ino).mono widen_kept) ?_
  intro y h
  have ret : memLoad y.ram 0x123fec8 64 = 0x203e75 := by rw [h.ram,back]
  have steps := Ofile.Lift.run hi h.pc h.sp h.kind h.obj ret
  rw [h.ram] at steps
  exact steps.weaken fun _ result => ⟨y,h,result⟩

theorem allocate (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i) :
    LeafCert ReleaseAll (cost x) x (After x i (choice x)) := by
  unfold cost
  refine AvoidCert.bind (run hi pc sp bp ino) ?_
  rintro z ⟨y,h,g⟩
  exact (Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Mode.follow h g).mono widen_kept

theorem success (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Saved rs x.ram)
    (selected : choice x = some k) :
    LeafCert ReleaseAll (successCost x i k) x (Success rs x words i p d k) := by
  have start := allocate hi pc sp bp ino
  rw [selected] at start
  unfold successCost
  refine AvoidCert.bind start ?_
  intro y h
  have hk : k < 128 := by
    obtain ⟨_,_,e⟩ := h.effect
    exact (e.selected k rfl).1
  have next : y.pc = 0x203e7a := h.pc
  have file : y.regs[0] = bump k := h.ax
  have steps := Route.Lift.complete (j := ⟨k,hk⟩) (d := d) hi hw (h.inv hi inv) next h.sp
    (h.bp.trans bp) (h.proc.trans proc) h.base h.ino file ((h.fd hi).trans fd) (h.saved hi before)
  rw [h.ram,h.flags,h.created] at steps
  exact steps.weaken fun _ result => ⟨y,h,hk,result⟩

theorem existingError (hi : i < 256) (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (old : x.regs[13].setWidth 32 = 0) (before : Saved rs x.ram) (full : choice x = none) :
    LeafCert ReleaseAll (cost x + 10) x (Exhausted rs x i) := by
  have start := allocate hi pc sp bp ino
  rw [full] at start
  refine AvoidCert.bind start ?_
  intro y h
  have next : y.pc = 0x203ece := h.pc
  have state : y.regs[13].setWidth 32 = 0 := by rw [h.created,old]
  exact ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Route.exhausted next h.sp
    state (h.saved hi before)).mono widen_kept).weaken fun _ ret => ⟨y,h,ret⟩

theorem createdError (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) (before : Saved rs x.ram) (full : choice x = none) :
    LeafCert ReleaseAll (failureCost x i) x (Failed rs x words i) := by
  have start := allocate hi pc sp bp ino
  rw [full] at start
  unfold failureCost
  refine AvoidCert.bind start ?_
  intro y h
  have next : y.pc = 0x203ece := h.pc
  have state : y.regs[13].setWidth 32 ≠ 0 := by rw [h.created]; exact made
  have steps := (Registry.PC.ReapJournal.Checked.SlotModel.FsRun.Open.Rollback.run
    hi hw (h.inv hi inv) next h.sp h.base h.ino state).mono widen_kept
  rw [h.ram,h.bp] at steps
  refine AvoidCert.bind steps ?_
  intro u g
  exact ((Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore g.pc g.sp
    (g.saved hi (h.saved hi before))).mono widen_kept).weaken fun _ ret => ⟨y,u,h,g,ret⟩

theorem finish (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Saved rs x.ram) :
    LeafCert ReleaseAll (total x i) x (Outcome rs x words i p d) := by
  unfold total
  cases selected : choice x with
  | some k =>
    exact (success (d := d) hi hw inv pc sp bp proc ino fd before selected).weaken
      fun _ => .ok selected
  | none =>
    by_cases old : x.regs[13].setWidth 32 = 0
    · change LeafCert ReleaseAll (if x.regs[13].setWidth 32 = 0 then cost x + 10 else failureCost x i) x _
      rw [ite_eq_left old]
      exact (existingError hi pc sp bp ino old before selected).weaken fun _ => .full selected old
    · change LeafCert ReleaseAll (if x.regs[13].setWidth 32 = 0 then cost x + 10 else failureCost x i) x _
      rw [ite_eq_right old]
      exact (createdError hi hw inv pc sp bp ino old before selected).weaken
        fun _ => .undo selected old

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift
