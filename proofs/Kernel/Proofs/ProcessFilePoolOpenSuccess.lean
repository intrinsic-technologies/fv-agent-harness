import Kernel.Proofs.ProcessFilePoolOpenChosen

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open NetRun.DenialVisit (Widen)
set_option autoImplicit false

theorem shrink {A B : Addr → Prop} (sub : ∀ q, A q → B q)
    (q : Addr) (h : Widen (Masked B) q) : Widen (Masked A) q := by
  rcases h with (old | ⟨row,ne⟩) | pass
  · exact .inl (.inl old)
  · exact .inl (.inr ⟨row,fun hit => ne (sub q hit)⟩)
  exact .inr pass

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool (Masked Chosen narrow shrink)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i words k : Nat} {r rs : Regs} {p : Fin 16} {d : Fin 32} {j : Fin 128}

namespace Route.Pool
theorem complete (low : Mode.bits x.ram i ≠ 0x4000 → 3 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e7a) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) (saved : Saved r x.ram) :
    LeafCert (Masked (Chosen p d j.val)) (cost x.ram i x.regs[3] x.regs[13] + 16) x (Success r x words i p d j) := by
  refine AvoidCert.bind ((Outside.run low hi hw inv pc sp base ino).mono narrow) ?_
  intro y h
  have finish := Publish.Pool.complete h.pc h.sp (h.bp.trans bp) (h.proc.trans proc)
    (j := j) (d := d) (h.file.trans idx) ((h.fd hi).trans fd) (h.saved hi saved)
  exact (finish.mono (shrink (B := Chosen p d j.val) (fun _ h => Or.inr h))).weaken fun _ result => ⟨y,h,result⟩

end Route.Pool

namespace Mode.Pool
theorem success (low : bits x.ram i ≠ 0x4000 → 3 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0)
    (bp : x.regs[5] = 0x123ff10) (proc : x.regs[14] = Transport.proc lm p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Saved rs x.ram)
    (selected : choice x = some k) :
    LeafCert (Masked (Chosen p d k)) (successCost x i k) x (Success rs x words i p d k) := by
  have start := Mode.Pool.allocate hi pc sp bp ino
  rw [selected] at start
  unfold successCost
  refine AvoidCert.bind (start.mono (shrink (B := Chosen p d k) (fun _ h => Or.inl h))) ?_
  intro y h
  have hk : k < 128 := by
    obtain ⟨_,_,e⟩ := h.effect
    exact (e.selected k rfl).1
  have next : y.pc = 0x203e7a := h.pc
  have file : y.regs[0] = bump k := h.ax
  have lowY : bits y.ram i ≠ 0x4000 → 3 ≤ i := by
    rw [SysOpen.afterBits hi hk h]
    exact low
  have steps := Route.Pool.complete (j := ⟨k,hk⟩) (d := d) lowY hi hw (h.inv hi inv) next h.sp
    (h.bp.trans bp) (h.proc.trans proc) h.base h.ino file ((h.fd hi).trans fd) (h.saved hi before)
  rw [h.ram,h.flags,h.created] at steps
  exact steps.weaken fun _ result => ⟨y,h,hk,result⟩

end Mode.Pool
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
