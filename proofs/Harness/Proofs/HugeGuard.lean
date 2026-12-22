import Harness.Proofs.HugeCapacity

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k : Nat} {sp ret root : Word} {slot : Fin 16}

namespace VmClock

variable {v : Word}

theorem hugeBaseGuard (o : Ordinary r) (h : Here r k root 0x207880) :
    Walk r k (k+4) root (if (R r k 6).toNat < hugeVaBase then 0x207923 else 0x20788f) noWrite ∧
      R r (k+4) 0 = 0 ∧ ∀ j, j ≠ 0 → j ≠ 1 → R r (k+4) j = R r k j := by
  have a : Put r k root 0x207882 0 0 := put h.bank
    (Channel.xor32SelfStep o h.dest 0xc0 rfl rfl bytes207880)
  have b : Put r (k+1) root 0x207885 1 (R r (k+1) 6) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xf1 (by decide) rfl bytes207882)
  obtain ⟨shift,nz⟩ := Trap.shr64Imm8Step o b.atEnd.dest 0x48 0xe9 33
    (by decide) rfl rfl bytes207885
  have c : Put r (k+2) root 0x207889 1 (R r (k+2) 1 >>> 33) := put b.atEnd.bank shift
  have z : cc (stage r (k+3)) 4 = decide ((R r k 6).toNat < hugeVaBase) := by
    have he : cc (stage r (k+3)) 5 = !((R r (k+2) 1 >>> 33) == 0) := nz (by decide)
    rw [b.val,a.other 6 (by decide),cc,condHolds_5] at he
    have eq := congrArg Bool.not he
    simp only [Bool.not_not] at eq
    rw [cc,condHolds_4,eq,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,hugeBaseTest]
  have d : Keep r (k+3) root (if (R r k 6).toNat < hugeVaBase then 0x207923 else 0x20788f) := by
    have u := keep c.atEnd.bank (cond32 o c.atEnd.dest 4 0x94 _ z bytes207889 (by decide))
    by_cases small : (R r k 6).toNat < hugeVaBase <;>
      simp only [small,decide_true,decide_false,↓reduceIte,Bool.false_eq_true] at u ⊢ <;> exact u
  refine ⟨⟨d.atEnd,((a.trail.trans b.trail).trans c.trail).trans d.trail⟩,?_,fun j ax cx => ?_⟩
  · rw [d.regs,c.other 0 (by decide),b.other 0 (by decide),a.val]
  · rw [d.regs,c.other j cx,b.other j cx,a.other j ax]

theorem hugeLoadSize (o : Ordinary r) (h : Here r k root 0x20788f)
    (di : R r k 7 = proc slot) (si : R r k 6 = v) (lo : hugeVaBase ≤ v.toNat)
    (data : HugeData slot (M r k)) :
    Walk r k (k+11) root 0x2078ce noWrite ∧ R r (k+11) 0 = 0 ∧ R r (k+11) 1 = idx slot ∧
    R r (k+11) 2 = num (c6iMetalLayout.slotSize slot) ∧ R r (k+11) 6 = num (hugeIndex v) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 7 → R r (k+11) j = R r k j := by
  have a : Put r k root 0x207894 0 0x20d210 := put h.bank
    (Channel.mov32Imm32Step o h.dest 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 bytes20788f)
  have b : Put r (k+1) root 0x207897 7 (R r (k+1) 7 - R r (k+1) 0) :=
    put a.atEnd.bank (subBase o a.atEnd.dest bytes207894)
  have c : Put r (k+2) root 0x20789b 7 (R r (k+2) 7 >>> 4) :=
    put b.atEnd.bank (Trap.shr64Imm8Step o b.atEnd.dest 0x48 0xef 4 (by decide) rfl rfl bytes207897).1
  have d : Put r (k+3) root 0x2078a1 1
      ((BitVec.ofInt 32 (((R r (k+3) 7).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64) :=
    put c.atEnd.bank (hugeSlotProduct o c.atEnd.dest 0xcf rfl bytes20789b)
  have index : R r (k+4) 1 = idx slot := by
    rw [d.val,c.val,b.val,a.val,a.other 7 (by decide),di]
    exact hugeSlot32 slot
  have e : Put r (k+4) root 0x2078ab 0 0xfffffffe00000000 :=
    put d.atEnd.bank (Dispatch.mov64Imm64Step o d.atEnd.dest 0x48 0xb8 (by decide)
      (by unfold MovImmOpcode; decide) 0xfffffffe00000000 bytes2078a1)
  have f : Put r (k+5) root 0x2078ae 6 (R r (k+5) 6 + R r (k+5) 0) :=
    put e.atEnd.bank (hugeAdd o e.atEnd.dest 0x48 0xc6 (by decide) rfl bytes2078ab)
  have g : Put r (k+6) root 0x2078b2 6 (R r (k+6) 6 >>> 21) :=
    put f.atEnd.bank (Trap.shr64Imm8Step o f.atEnd.dest 0x48 0xee 21 (by decide) rfl rfl bytes2078ae).1
  have iv : R r (k+7) 6 = num (hugeIndex v) := by
    rw [g.val,f.val,e.val,e.other 6 (by decide),d.other 6 (by decide),c.other 6 (by decide),
      b.other 6 (by decide),a.other 6 (by decide),si]
    exact hugeDisplacement lo
  have cx : R r (k+7) 1 = idx slot := by
    rw [g.other 1 (by decide),f.other 1 (by decide),e.other 1 (by decide),index]
  have hd := (((((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail).trans
    f.trail).trans g.trail
  have tab := data.preserve (mem' := M r (k+7)) (fun x hx => hd.below x (by omega))
  have i : Put r (k+7) root 0x2078ba 2 (num (c6iMetalLayout.slotSize slot)) := by
    rw [←tab.slotSize]
    exact put g.atEnd.bank (Dispatch.load64Step o g.atEnd.dest 0x48 (by decide) 2
      (.abs (some 1) 3 0x20d0a0) (by decide) rfl rfl bytes2078b2
      (by change (R r (k+7) 1 <<< 3) + 0x20d0a0 = _; rw [cx]; rfl) tab.sizeRead)
  have j : Put r (k+8) root 0x2078bc 0 0 :=
    put i.atEnd.bank (Channel.xor32SelfStep o i.atEnd.dest 0xc0 rfl rfl bytes2078ba)
  obtain ⟨cmp,flags'⟩ := Channel.cmp64Imm32Step o j.atEnd.dest 0x48 0xfa 0x4000001
    (by decide) rfl rfl bytes2078bc
  have m : Keep r (k+9) root 0x2078c3 := keep j.atEnd.bank cmp
  have z : cc (stage r (k+10)) 3 = true := by
    change flags (stage r (k+10)) = cmpSpec (R r (k+9) 2) (0x4000001 : Word) at flags'
    rw [cc,flags',j.other 2 (by decide),i.val,hugeSizeBranch]
  have n : Keep r (k+10) root 0x2078ce :=
    keep m.atEnd.bank (cond8 o m.atEnd.dest 3 9 true z bytes2078c3 (by decide))
  refine ⟨⟨n.atEnd,(((hd.trans i.trail).trans j.trail).trans m.trail).trans n.trail⟩,
    ?_,?_,?_,?_,fun x ax bx dx sx rx => ?_⟩
  · rw [n.regs,m.regs,j.val]
  · rw [n.regs,m.regs,j.other 1 (by decide),i.other 1 (by decide),cx]
  · rw [n.regs,m.regs,j.other 2 (by decide),i.val]
  · rw [n.regs,m.regs,j.other 6 (by decide),i.other 6 (by decide),iv]
  · rw [n.regs,m.regs,j.other x ax,i.other x dx,g.other x sx,f.other x sx,e.other x ax,
      d.other x bx,c.other x rx,b.other x rx,a.other x ax]

theorem hugeCompare (o : Ordinary r) (h : Here r k root 0x2078ce)
    (size : R r k 2 = num (c6iMetalLayout.slotSize slot)) (si : R r k 6 = num (hugeIndex v)) :
    Walk r k (k+7) root (if hugeIndex v < Hybrid.hugePages slot then 0x2078ee else 0x207923) noWrite ∧
    ∀ j, j ≠ 2 → j ≠ 7 → R r (k+7) j = R r k j := by
  have a : Put r k root 0x2078d5 2 (R r k 2 + 0xfffffffffc000000) :=
    put h.bank (hugeAddImm o h.dest 0x48 0xc2 0xfc000000 (by decide) rfl rfl bytes2078ce)
  have b : Put r (k+1) root 0x2078d9 2 (R r (k+1) 2 >>> 21) :=
    put a.atEnd.bank (Trap.shr64Imm8Step o a.atEnd.dest 0x48 0xea 21 (by decide) rfl rfl bytes2078d5).1
  have pages : R r (k+2) 2 = availablePages (num (c6iMetalLayout.slotSize slot)) := by
    rw [b.val,a.val,size]
    rfl
  obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o b.atEnd.dest 0x48 0xfa 0x4000
    (by decide) rfl rfl bytes2078d9
  have c : Keep r (k+2) root 0x2078e0 := keep b.atEnd.bank cmp
  obtain ⟨mov,stable⟩ := hugeMov32 o c.atEnd.dest 0xbf (by unfold MovImmOpcode; decide) 0x4000 bytes2078e0
  have d : Put r (k+3) root 0x2078e5 7 0x4000 := put c.atEnd.bank mov
  have e : Put r (k+4) root 0x2078e9 7
      (if cc (stage r (k+4)) 2 then R r (k+4) 2 else R r (k+4) 7) :=
    put d.atEnd.bank (hugeCmov o d.atEnd.dest 2 0x48 0xfa (by decide) rfl bytes2078e5)
  have picked : R r (k+5) 7 = num (Hybrid.hugePages slot) := by
    change flags (stage r (k+4)) = flags (stage r (k+3)) at stable
    change flags (stage r (k+3)) = cmpSpec (R r (k+2) 2) (0x4000 : Word) at hf
    rw [e.val,cc,stable,hf,d.val,d.other 2 (by decide),c.regs,pages]
    exact hugeMin slot
  obtain ⟨last,flags'⟩ := Channel.cmp64RRStep o e.atEnd.dest 0x48 0xfe (by decide) rfl bytes2078e9
  have f : Keep r (k+5) root 0x2078ec := keep e.atEnd.bank last
  have z : cc (stage r (k+6)) 3 = !decide (hugeIndex v < Hybrid.hugePages slot) := by
    change flags (stage r (k+6)) = cmpSpec (R r (k+5) 6) (R r (k+5) 7) at flags'
    rw [cc,flags',picked,e.other 6 (by decide),d.other 6 (by decide),c.regs,
      b.other 6 (by decide),a.other 6 (by decide),si]
    change (!decide ((BitVec.ofNat 64 (hugeIndex v)).toNat <
      (BitVec.ofNat 64 (Hybrid.hugePages slot)).toNat)) = _
    simp only [hugeBelow]
  have g : Keep r (k+6) root (if hugeIndex v < Hybrid.hugePages slot then 0x2078ee else 0x207923) := by
    have u := keep f.atEnd.bank (cond8 o f.atEnd.dest 3 0x35 _ z bytes2078ec (by decide))
    by_cases ok : hugeIndex v < Hybrid.hugePages slot <;>
      simp only [ok,decide_true,decide_false,Bool.not_true,Bool.not_false,↓reduceIte,
        Bool.false_eq_true] at u ⊢ <;> exact u
  have tr := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  refine ⟨⟨g.atEnd,((tr.trans e.trail).trans f.trail).trans g.trail⟩,fun j dx di => ?_⟩
  rw [g.regs,f.regs,e.other j di,d.other j di,c.regs,b.other j dx,a.other j dx]

end VmClock
end JobChannel.HTTPS.Agent.Low
