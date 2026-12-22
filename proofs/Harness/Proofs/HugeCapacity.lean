import Harness.Proofs.HugeData
import Harness.Proofs.HugeOps
import Harness.Proofs.VmArch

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

theorem hugeSizeBranch (s : Fin 16) :
    condHolds 3 (cmpSpec (num (c6iMetalLayout.slotSize s)) (0x4000001 : Word)) = true := by
  change (!decide ((BitVec.ofNat 64 (c6iMetalLayout.slotSize s)).toNat < 0x4000001)) = true
  rw [decide_eq_false (Nat.not_lt_of_ge (hugeSize s).1)]
  rfl

theorem hugeMin (s : Fin 16) :
    let n := availablePages (num (c6iMetalLayout.slotSize s))
    (if condHolds 2 (cmpSpec n (0x4000 : Word)) then n else 0x4000) = num (Hybrid.hugePages s) := by
  dsimp only
  change (if decide (_ < (0x4000 : Nat)) = true then _ else _) = _
  simp only [decide_eq_true_eq]
  exact (hugeSize s).2.1

theorem hugeBytesTail (o : Ordinary r) (h : Here r k root 0x20784e)
    (size : R r k 1 = num (c6iMetalLayout.slotSize slot)) :
    Walk r k (k+8) root 0x20787a noWrite ∧
    R r (k+8) 0 = num (hugeBytes slot) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → R r (k+8) j = R r k j := by
  obtain ⟨test,hf⟩ := Channel.cmp64Imm32Step o h.dest 0x48 0xf9 0x4000001 (by decide) rfl rfl bytes20784e
  have a : Keep r k root 0x207855 := keep h.bank test
  have flag : cc (stage r (k+1)) 3 = true := by
    change flags _ = cmpSpec (R r k 1) (0x4000001 : Word) at hf
    rw [cc,hf,size,hugeSizeBranch]
  have b : Keep r (k+1) root 0x20785b := keep a.atEnd.bank
    (cond8 o a.atEnd.dest 3 4 true flag bytes207855 (by decide))
  have c : Put r (k+2) root 0x207862 1 (R r (k+2) 1 + 0xfffffffffc000000) :=
    put b.atEnd.bank (hugeAddImm o b.atEnd.dest 0x48 0xc1 0xfc000000 (by decide) rfl rfl bytes20785b)
  have d : Put r (k+3) root 0x207866 1 (R r (k+3) 1 >>> 21) :=
    put c.atEnd.bank (Trap.shr64Imm8Step o c.atEnd.dest 0x48 0xe9 21 (by decide) rfl rfl bytes207862).1
  have pages : R r (k+4) 1 = availablePages (num (c6iMetalLayout.slotSize slot)) := by
    rw [d.val,c.val,b.regs,a.regs,size]
    rfl
  obtain ⟨cmp,cmpFlags⟩ := Channel.cmp64Imm32Step o d.atEnd.dest 0x48 0xf9 0x4000
    (by decide) rfl rfl bytes207866
  have e : Keep r (k+4) root 0x20786d := keep d.atEnd.bank cmp
  obtain ⟨mov,stable⟩ := hugeMov32 o e.atEnd.dest 0xb8 (by unfold MovImmOpcode; decide) 0x4000 bytes20786d
  have f : Put r (k+5) root 0x207872 0 0x4000 := put e.atEnd.bank mov
  have g : Put r (k+6) root 0x207876 0
      (if cc (stage r (k+6)) 2 then R r (k+6) 1 else R r (k+6) 0) :=
    put f.atEnd.bank (hugeCmov o f.atEnd.dest 2 0x48 0xc1 (by decide) rfl bytes207872)
  have picked : R r (k+7) 0 = num (Hybrid.hugePages slot) := by
    change flags (stage r (k+6)) = flags (stage r (k+5)) at stable
    change flags (stage r (k+5)) = cmpSpec (R r (k+4) 1) (0x4000 : Word) at cmpFlags
    rw [g.val,cc,stable,cmpFlags,f.val,f.other 1 (by decide),e.regs,pages]
    exact hugeMin slot
  have i : Put r (k+7) root 0x20787a 0 (R r (k+7) 0 <<< 21) :=
    put g.atEnd.bank (hugeShl o g.atEnd.dest 0x48 0xe0 21 (by decide) rfl rfl bytes207876)
  have first := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have last := ((e.trail.trans f.trail).trans g.trail).trans i.trail
  refine ⟨⟨i.atEnd,first.trans last⟩,?_,fun j ax cx => ?_⟩
  · rw [i.val,picked]
    exact (hugeSize slot).2.2
  · rw [i.other j ax,g.other j ax,f.other j ax,e.regs,d.other j cx,c.other j cx,b.regs,a.regs]

end VmClock

open VmClock

theorem user_huge_bytes (o : Ordinary r) (h : Here r k root 0x207830)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 8)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (data : HugeData slot (M r k)) :
    Returned r k (k+17) root ret sp (num (hugeBytes slot)) (area (down sp 8) 8) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 7 → R r (k+17) j = R r k j := by
  have u : Pushed r k root 0x207831 (down sp 8) (R r k 5) :=
    push o h.dest (congrArg (· - 8) ptr) (room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes207830
  have a := pushed h.bank u
  have b : Put r (k+1) root 0x207834 5 (R r (k+1) 4) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xe5 (by decide) rfl bytes207831)
  obtain ⟨c,_,index,saved⟩ := extractSlot o b.atEnd
    (slot := slot) (by rw [b.other 7 (by decide),a.other 7 (by decide),di])
    bytes207834 bytes207839 bytes20783c bytes207840
  have head := a.trail.after (b.trail.trans c.trail)
  have table := data.preserve (mem' := M r (k+6)) (by
    intro x hx
    apply head.byte x (.inl (by omega))
    unfold area
    rw [room.downNat 8 (by decide)]
    have := room.lo
    omega)
  have d : Put r (k+6) root 0x20784e 1 (num (c6iMetalLayout.slotSize slot)) := by
    rw [←table.slotSize]
    exact put c.atEnd.bank (Dispatch.load64Step o c.atEnd.dest 0x48 (by decide) 1
      (.abs (some 0) 3 0x20d0a0) (by decide) rfl rfl bytes207846
      (by change (R r (k+6) 0 <<< 3) + 0x20d0a0 = _; rw [index]; rfl) table.sizeRead)
  obtain ⟨tail,result,keep⟩ := hugeBytesTail o d.atEnd (slot := slot) d.val
  have rest := ((b.trail.trans c.trail).trans d.trail).trans tail.trail
  have rsp : R r (k+15) 4 = down sp 8 := by
    rw [keep 4 (by decide) (by decide),d.other 4 (by decide),saved 4 (by decide) (by decide),
      b.other 4 (by decide),a.ptr]
  have e : Popped r (k+15) root 0x20787b (down sp 8) 5 (R r k 5) :=
    pop o tail.atEnd.dest rsp (a.top.move rest.below) 0x5d
      (by unfold PopOpcode; decide) (by decide) bytes20787a
  have w := sameWalk tail.atEnd.bank e.toNext
  have path := a.trail.after (rest.trans w.trail)
  have stk : Contains (M r (k+16)) sp ret := top.above (Nat.le_refl _) (by
    intro x ge hi
    apply path.byte x (.inl hi)
    unfold area
    rw [room.downNat 8 (by decide)]
    have := room.lo
    omega)
  have t := returning o w.atEnd (e.ptr.trans (BitVec.sub_add_cancel sp 8)) stk low bytes20787b
  refine ⟨⟨⟨t.atEnd,path.after t.trail⟩,t.val,(t.other 0 (by decide)).trans
    ((e.regs 0 (by decide) (by decide)).trans result)⟩,?_⟩
  intro j ax cx ps di'
  by_cases bp : j = 5
  · subst j
    exact (t.other 5 (by decide)).trans e.val
  exact (t.other j ps).trans ((e.regs j bp ps).trans ((keep j ax cx).trans
    ((d.other j cx).trans ((saved j ax di').trans ((b.other j bp).trans (a.other j ps))))))

end JobChannel.HTTPS.Agent.Low
