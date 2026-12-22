import Kernel.Proofs.ProcessOutOpenDescriptor
import Kernel.Proofs.ProcessOutOpenTruncate

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit (Release widen)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i words k : Nat} {r rs : Regs} {p : Fin 16} {d : Fin 32} {j : Fin 128}

namespace Cut.Outside
theorem run (lo : 3 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e9e) (sp : x.regs[4] = 0x123fed0)
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.TruncJournal.Cert (cost x.ram i) x (Back x words i) := by
  unfold cost
  apply (Kernel.Proofs.Direct.ProcessOutside.OpenVisit.TruncJournal.Checked.SlotModel.FsRun.Open.Cut.call pc sp ino).bind
  intro y h
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact inv.frame_high (pushed_frame _ _) ret_high
  have ret : memLoad y.ram 0x123fec8 64 = 0x203ea9 := by rw [h.ram,pushed_ret]
  have steps := Truncate.Outside.run lo hi hw inv' h.pc h.sp h.arg ret
  rw [h.ram] at steps
  exact steps.bind fun _ => Kernel.Proofs.Direct.ProcessOutside.OpenVisit.TruncJournal.Checked.SlotModel.FsRun.Open.Cut.back h

end Cut.Outside

namespace Route.Outside
theorem run (low : Mode.bits x.ram i ≠ 0x4000 → 3 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e7a) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.TruncJournal.Cert (cost x.ram i x.regs[3] x.regs[13]) x (Ready x words i) := by
  unfold cost
  apply (Kernel.Proofs.Direct.ProcessOutside.OpenVisit.TruncJournal.Checked.SlotModel.FsRun.Open.Route.choose hi pc base).bind
  rintro y ⟨next,keep,ram⟩
  have sp' := (keep 4 (by decide) (by decide)).trans sp
  have ax := keep 0 (by decide) (by decide)
  have bp := keep 5 (by decide) (by decide)
  have proc := keep 14 (by decide) (by decide)
  have flags := keep 3 (by decide) (by decide)
  by_cases cut : Need x.ram i x.regs[3] x.regs[13]
  · rw [ite_eq_left cut] at next ⊢
    have arg : y.regs[15].setWidth 32 = BitVec.ofNat 32 i := by
      rw [keep 15 (by decide) (by decide),ino]
    have inv' : RamfsInv words y.ram := by rw [ram]; exact inv
    have steps := Cut.Outside.run (low cut.2.2) hi hw inv' next sp' arg
    rw [ram] at steps
    apply steps.weaken
    intro z h
    refine ⟨h.pc,h.sp,h.file.trans ax,h.bp.trans bp,h.proc.trans proc,h.flags.trans flags,?_⟩
    rw [ite_eq_left cut,← ram,← bp]
    exact h.effects
  · rw [ite_eq_right cut] at next ⊢
    exact .done ⟨next,sp',ax,bp,proc,flags,by rw [ite_eq_right cut]; exact ram⟩

theorem complete (low : Mode.bits x.ram i ≠ 0x4000 → 3 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e7a) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) (saved : Saved r x.ram) :
    LeafCert Release (cost x.ram i x.regs[3] x.regs[13] + 16) x (Success r x words i p d j) := by
  refine AvoidCert.bind ((Outside.run low hi hw inv pc sp base ino).mono widen) ?_
  intro y h
  have finish := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift.complete h.pc h.sp (h.bp.trans bp) (h.proc.trans proc)
    (j := j) (d := d) (h.file.trans idx) ((h.fd hi).trans fd) (h.saved hi saved)
  exact finish.weaken fun _ result => ⟨y,h,result⟩

end Route.Outside

namespace Mode.Outside
theorem success (low : bits x.ram i ≠ 0x4000 → 3 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Saved rs x.ram)
    (selected : choice x = some k) :
    LeafCert Release (successCost x i k) x (Success rs x words i p d k) := by
  have start := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.allocate hi pc sp bp ino
  rw [selected] at start
  unfold successCost
  refine AvoidCert.bind start ?_
  intro y h
  have hk : k < 128 := by
    obtain ⟨_,_,e⟩ := h.effect
    exact (e.selected k rfl).1
  have next : y.pc = 0x203e7a := h.pc
  have file : y.regs[0] = bump k := h.ax
  have lowY : bits y.ram i ≠ 0x4000 → 3 ≤ i := by
    rw [SysOpen.afterBits hi hk h]
    exact low
  have steps := Route.Outside.complete (j := ⟨k,hk⟩) (d := d) lowY hi hw (h.inv hi inv) next h.sp
    (h.bp.trans bp) (h.proc.trans proc) h.base h.ino file ((h.fd hi).trans fd) (h.saved hi before)
  rw [h.ram,h.flags,h.created] at steps
  exact steps.weaken fun _ result => ⟨y,h,hk,result⟩

end Mode.Outside
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
