import Kernel.Proofs.FamilyVmMmapPageStart

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (brkArea)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea)
open Kernel.Spec.PageTable (hugeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def rebase (u : View) (m : Ram) : View := ⟨u.pc,u.regs,u.flags,m⟩

theorem missEntry {s : Fin 16} {u z : View} (g : FixInv s u z.ram) (pc : z.pc = 0x20b8f0)
    (sp : z.regs[4] = 0x123fec0) (bp : z.regs[5] = 0x123ff10) (len : z.regs[13] = u.regs[2])
    (addr : z.regs[14] = u.regs[6]) (fixed : z.regs[12].setWidth 32 = fixedOf u.regs[8]) :
    MmapHugeAt (rebase u z.ram) z :=
  ⟨pc,sp,bp,addr,len,fixed,Frame.refl _,g.words.bx,g.words.r12,g.words.r13,g.words.r14,g.words.r15,
    g.words.bp,g.words.ret,g.words.proc⟩

theorem freeFacts0 {s : Fin 16} {n : Addr} (fit : ¬ (bump (hugeBytes s)).toNat < n.toNat) (nz : n ≠ 0) :
    Direct.UserAlloc.hugeUp n ≠ 0 ∧ 1 ≤ Direct.UserImage.hugePages s ∧
      ¬ (bump (hugeBytes s) + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat := by
  obtain ⟨hbn,hB,hp⟩ := hugeBytesNat s
  rw [hbn] at fit
  have hn : n.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have al := Direct.UserAlloc.huge_aligned s
  have edge : (bump (hugeBytes s) + 0x200000000#64).toNat = 0x200000000 + hugeBytes s :=
    Direct.UserAlloc.Unmap.edge_nat s
  refine ⟨?_,by omega,by rw [edge]; show ¬ (0x200000000 + hugeBytes s ≤ 0x200000000); omega⟩
  have e := Direct.UserAlloc.hugeUp_nat n (by omega)
  intro h0
  have z : (Direct.UserAlloc.hugeUp n).toNat = 0 := by rw [h0]; rfl
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc.Vm (fixedOf HugeBack test32Zero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.hugeShortKept {hb : Addr} (h : HugeBack u hb y) (nf : fixedOf u.regs[8] = 0)
    (short : hb.toNat < u.regs[2].toNat) :
    Journal.Cert 7 y (fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = 0xfffffffffffffff4 ∧
      z.ram = y.ram) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b903 rfl Mx.unchanged) with [h.ax,h.bx,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b907 rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b90a rfl Mx.unchanged)
    0x20b9a4 0x20b910 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have hf := h.fixed
  refine AvoidCert.atPc (pc := 0x20b9a4)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using nf) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a4 rfl Mx.unchanged) with [h.ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9a7 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b9ae rfl Mx.unchanged) with [h.ax,h.len,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b9b1 rfl Mx.unchanged)
    0x20ba75 0x20b9b7 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba75) (by rw [cmp,decide_eq_true short]; rfl) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [h.sp]
  · simp

end Kernel.Proofs.Registry.PC.Journal
