import Harness.Proofs.ChannelOps
import Harness.Proofs.DoSyscall

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Dispatch
open Transfer
open Pipes (Over Static Above Area Region Window Frames Waits)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret tfPtr rv : Word} {slot : Fin 16}

def kBlock : Word := 0x4000000000000000

def dispatchSaved (r : KernelRun) (k : Nat) (ret : Word) : List Word :=
  [reg (stage r k) 0, reg (stage r k) 3, reg (stage r k) 14, reg (stage r k) 15,
   reg (stage r k) 5, ret]

private theorem stateAddr_of_r15 (slot : Fin 16) :
    num (slot.val * 0x390) + 0x20d4c0 = stateAddr slot := by
  revert slot; decide

private theorem tfRax_of_r15 (slot : Fin 16) :
    num (slot.val * 0x390) + 0x20d480 = tfWord slot 14 := by
  revert slot; decide

private theorem u32_slot_num (slot : Fin 16) :
    num (slot.val.toUInt32).toNat = num slot.val := by
  revert slot; decide

private theorem mul_procStride (slot : Fin 16) :
    BitVec.ofInt 64 ((num slot.val).toInt * ((0x00000390 : BitVec 32).signExtend 64).toInt) =
    num (slot.val * 0x390) := by
  revert slot; decide

private theorem add_procBase (slot : Fin 16) :
    num (slot.val * 0x390) + 0x20d210 = Roles.procAddr slot := by
  revert slot; decide

theorem flowCell {P : Word → Prop} (fl : Flow r k l P) (c : Cell (r.state k).cpu.external a) :
    Cell (r.state l).cpu.external a := by
  have hhi := c.hi
  refine ⟨c.lo, hhi, fun j hj => ?_⟩
  have ba := Pipes.small_add (a := a) (i := j) (by omega)
  exact fl.live _ (.inl (by omega)) (c.live j hj)

theorem flowSpace {P : Word → Prop} {depth : Nat} (fl : Flow r k l P)
    (s : Space (r.state k).cpu.external sp depth) :
    Space (r.state l).cpu.external sp depth :=
  s.move fun _ c => flowCell fl c

theorem spaceOfWords {depth : Nat}
    (h0 : Cell mem (sp - 40)) (h1 : Cell mem (sp - 32)) (h2 : Cell mem (sp - 24))
    (h3 : Cell mem (sp - 16)) (h4 : Cell mem (sp - 8))
    (below : Space mem (sp - 40) depth) :
    Space mem sp (depth + 5) := by
  have e1 : sp - 8 - 8 = sp - 16 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have e2 : sp - 16 - 8 = sp - 24 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have e3 : sp - 24 - 8 = sp - 32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have e4 : sp - 32 - 8 = sp - 40 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  refine ⟨h4, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [e1]
  · rwa [e1, e2]
  · rwa [e1, e2, e3]
  · rwa [e1, e2, e3, e4]
  · rwa [e1, e2, e3, e4]

private theorem enterPushed {depth : Nat} (h : Pushed r k root q a ret)
    (room : Space (r.state (k+1)).cpu.external a depth) (low : ret.toNat < 2^32) :
    Entering r (k+1) root q ret depth := by
  have top : Contains (r.state (k+1)).cpu.external a ret := ⟨h.keep h.entry,h.top⟩
  exact ⟨h.dest,Stack.start (by rw [h.ptr]; exact room) (by rw [h.ptr]; exact top),low⟩

set_option maxHeartbeats 2400000 in
private theorem dispatchToSave {depth : Nat} (o : Ordinary r)
    (a : Entering r k root 0x200c70 ret (depth + 7))
    (rdi : reg (stage r k) 7 = tfPtr)
    (curSlot : Backed (r.state k).cpu.external curSlotAddr 4 ∧
      ramReadU32 (r.state k).cpu.external curSlotAddr = slot.val.toUInt32) :
    let sp := reg (stage r k) 4
    let m := k + 16
    Pushed r (k+15) root 0x2020b0 (sp - 48) 0x200ca6 ∧
    Stack r m (depth + 1) (0x200ca6 :: dispatchSaved r k ret) ∧
    Flow r k m (TfMask sp slot) ∧
    reg (stage r m) 7 = Roles.procAddr slot ∧
    reg (stage r m) 6 = tfPtr ∧
    reg (stage r m) 3 = tfPtr ∧
    reg (stage r m) 14 = Roles.procAddr slot ∧
    reg (stage r m) 15 = num (slot.val * 0x390) := by
  let sp := reg (stage r k) 4
  have spLo : 0x1200000 ≤ sp.toNat := a.stack.words.first.lo
  have hSub (c : Nat) (hc : c ≤ 48) (hge : c ≤ sp.toNat) :
      (sp - BitVec.ofNat 64 c).toNat = sp.toNat - c := by
    have hcVal : (BitVec.ofNat 64 c).toNat = c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcVal]; exact hge), hcVal]
  have pushBound {m0 : Ram} (c : Nat) (hc : c ≤ 48) (hcell : Cell m0 (sp - BitVec.ofNat 64 c)) (hlo : 8 ≤ c) :
      (sp - BitVec.ofNat 64 c).toNat + 8 ≤ sp.toNat := by
    have := hcell.lo; have := hcell.hi
    have hsub := hSub c hc (by omega)
    omega
  have p1 : Pushed r k root 0x200c71 (sp - 8) (reg (stage r k) 5) :=
    push o a.dest rfl a.stack.free.fst 0x55 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st1 := a.stack.push p1
  have p2 : Changed r (k+1) root 0x200c74 5 (reg (stage r (k+1)) 4) :=
    Channel.mov64RRStep o p1.dest 0x48 0xe5 (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
  have st2 := st1.still p2.still (p2.other 4 (by decide))
  have sp2 : reg (stage r (k+2)) 4 = sp - 8 := (p2.other 4 (by decide)).trans p1.ptr
  have p3 : Pushed r (k+2) root 0x200c76 (reg (stage r (k+2)) 4 - 8) (reg (stage r (k+2)) 15) :=
    pushHi o p2.dest rfl st2.free.fst 0x57 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st3 := st2.push p3
  have p4 : Pushed r (k+3) root 0x200c78 (reg (stage r (k+3)) 4 - 8) (reg (stage r (k+3)) 14) :=
    pushHi o p3.dest rfl st3.free.fst 0x56 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st4 := st3.push p4
  have p5 : Pushed r (k+4) root 0x200c79 (reg (stage r (k+4)) 4 - 8) (reg (stage r (k+4)) 3) :=
    push o p4.dest rfl st4.free.fst 0x53 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st5 := st4.push p5
  have p6 : Pushed r (k+5) root 0x200c7a (reg (stage r (k+5)) 4 - 8) (reg (stage r (k+5)) 0) :=
    push o p5.dest rfl st5.free.fst 0x50 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st6 := st5.push p6
  have sp6 : reg (stage r (k+6)) 4 = sp - 40 := by
    rw [p6.ptr, p5.ptr, p4.ptr, p3.ptr, sp2]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have r15_2 : reg (stage r (k+2)) 15 = reg (stage r k) 15 :=
    (p2.other 15 (by decide)).trans (p1.regs 15 (by decide))
  have r14_3 : reg (stage r (k+3)) 14 = reg (stage r k) 14 :=
    (p3.regs 14 (by decide)).trans ((p2.other 14 (by decide)).trans (p1.regs 14 (by decide)))
  have r3_4 : reg (stage r (k+4)) 3 = reg (stage r k) 3 :=
    (p4.regs 3 (by decide)).trans ((p3.regs 3 (by decide)).trans
      ((p2.other 3 (by decide)).trans (p1.regs 3 (by decide))))
  have r0_5 : reg (stage r (k+5)) 0 = reg (stage r k) 0 :=
    (p5.regs 0 (by decide)).trans ((p4.regs 0 (by decide)).trans ((p3.regs 0 (by decide)).trans
      ((p2.other 0 (by decide)).trans (p1.regs 0 (by decide)))))
  have rdi6 : reg (stage r (k+6)) 7 = tfPtr := by
    rw [p6.regs 7 (by decide), p5.regs 7 (by decide), p4.regs 7 (by decide),
      p3.regs 7 (by decide), p2.other 7 (by decide), p1.regs 7 (by decide), rdi]
  have ov6 : Over r k (k+6) :=
    ((((p1.over.trans (.plain p2.still)).trans p3.over).trans p4.over).trans p5.over).trans p6.over
  have fl6 : Flow r k (k+6) (StackPart sp) := by
    have b1 : (sp - 8).toNat + 8 ≤ sp.toNat := pushBound 8 (by decide) a.stack.free.fst (by decide)
    have sp3e : reg (stage r (k+2)) 4 - 8 = sp - 16 := by
      rw [sp2]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
    have sp4e : reg (stage r (k+3)) 4 - 8 = sp - 24 := by
      rw [p3.ptr, sp3e]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
    have sp5e : reg (stage r (k+4)) 4 - 8 = sp - 32 := by
      rw [p4.ptr, sp4e]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
    have sp6e : reg (stage r (k+5)) 4 - 8 = sp - 40 := by
      rw [p5.ptr, sp5e]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
    have b3 : (reg (stage r (k+2)) 4 - 8).toNat + 8 ≤ sp.toNat := by
      rw [sp3e]; exact pushBound 16 (by decide) (sp3e ▸ st2.free.fst) (by decide)
    have b4 : (reg (stage r (k+3)) 4 - 8).toNat + 8 ≤ sp.toNat := by
      rw [sp4e]; exact pushBound 24 (by decide) (sp4e ▸ st3.free.fst) (by decide)
    have b5 : (reg (stage r (k+4)) 4 - 8).toNat + 8 ≤ sp.toNat := by
      rw [sp5e]; exact pushBound 32 (by decide) (sp5e ▸ st4.free.fst) (by decide)
    have b6 : (reg (stage r (k+5)) 4 - 8).toNat + 8 ≤ sp.toNat := by
      rw [sp6e]; exact pushBound 40 (by decide) (sp6e ▸ st5.free.fst) (by decide)
    exact ((((Flow.push p1 b1).trans (.plain p2.still)).trans (Flow.push p3 b3)).trans
      (Flow.push p4 b4)).trans ((Flow.push p5 b5).trans (Flow.push p6 b6))
  have hcurVal : curSlotAddr.toNat = 0x20d1f0 := by decide
  have curRd6 : Backed (r.state (k+6)).cpu.external curSlotAddr 4 := by
    refine ⟨curSlot.1.lo, curSlot.1.hi, fun j hj => ?_⟩
    have addr := Pipes.small_add (a := curSlotAddr) (i := j) (by omega)
    rw [ov6.frame _ (by omega)]
    exact curSlot.1.live j hj
  have curVal6 : ramReadU32 (r.state (k+6)).cpu.external curSlotAddr = slot.val.toUInt32 := by
    refine (Pipes.word_congr fun j hj => ?_).trans curSlot.2
    have addr := Pipes.small_add (a := curSlotAddr) (i := j) (by omega)
    exact congrArg (fun o : Option UInt8 => o.getD 0) (ov6.frame _ (by omega))
  have p7 := load32LowStep o p6.dest 0 (.rip 0x0000c570) (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change (0x200c7a : Word) + num 6 + (0x0000c570 : BitVec 32).signExtend 64 = curSlotAddr; decide) curRd6
  have hr0Load : gprNumber 0 0 0 = 0 := by decide
  have rax7 : reg (stage r (k+7)) 0 = num slot.val := by
    rw [←hr0Load, p7.val, curVal6]
    exact u32_slot_num slot
  have p8 : Changed r (k+7) root 0x200c85 1 0xffffffff :=
    Channel.mov32Imm32Step o p7.dest 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨p9, fl9⟩ := Loop.compare o p8.dest 0xc8 rfl (by constructor; decide; decide; kernel_rfl)
  have hrm0 : gprNumber 0 0 (modrmRm 0xc8) = 0 := by decide
  have hrg1 : gprNumber 0 0 (modrmReg 0xc8) = 1 := by decide
  have hNe9 : cc (stage r (k+9)) 4 = false := by
    rw [cc, fl9, hrm0, hrg1, condHolds_4, cmpSpec_ZF, p8.other 0 (by decide), rax7, p8.val]
    have hslot := slot.isLt
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [num_small (by omega)] at this
    change slot.val = 0xffffffff at this
    omega
  have p10 := cond8 o p9.dest 4 0x6f false hNe9 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h10 : Reached r (k+10) root 0x200c8a := Trap.rebase p10.dest (by decide)
  have p11 : Changed r (k+10) root 0x200c8d 3 (reg (stage r (k+10)) 7) :=
    Channel.mov64RRStep o h10 0x48 0xfb (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
  have p12 : Changed r (k+11) root 0x200c94 15
      (BitVec.ofInt 64 ((reg (stage r (k+11)) 0).toInt * ((0x00000390 : BitVec 32).signExtend 64).toInt)) :=
    Channel.imul64Imm32Step o p11.dest 0x4c 0xf8 (by decide) rfl 0x390
      (by constructor; decide; decide; kernel_rfl)
  have p13 : Changed r (k+12) root 0x200c9b 14 (reg (stage r (k+12)) 15 + 0x20d210) :=
    Channel.lea64Step o p12.dest 0x4d (by decide) 6 (.base 15 (.d32 0x20d210)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  have p14 : Changed r (k+13) root 0x200c9e 7 (reg (stage r (k+13)) 14) :=
    Channel.mov64RRStep o p13.dest 0x4c 0xf7 (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
  have p15 : Changed r (k+14) root 0x200ca1 6 (reg (stage r (k+14)) 3) :=
    Channel.mov64RRStep o p14.dest 0x48 0xde (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
  have midStill : Still r (k+6) (k+15) :=
    (((p7.still.trans p8.still).trans (p9.still.trans p10.still)).trans
      ((p11.still.trans p12.still).trans p13.still)).trans (p14.still.trans p15.still)
  have sp15 : reg (stage r (k+15)) 4 = sp - 40 := by
    rw [p15.other 4 (by decide), p14.other 4 (by decide), p13.other 4 (by decide),
      p12.other 4 (by decide), p11.other 4 (by decide), p10.regs 4, p9.regs 4,
      p8.other 4 (by decide), p7.other 4 (by decide), sp6]
  have st15 := st6.still midStill (by rw [sp15, sp6])
  have h48 : sp - 40 - 8 = sp - 48 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have p16 : Pushed r (k+15) root 0x2020b0 (sp - 48) 0x200ca6 := by
    have c := call o p15.dest (by rw [sp15, h48]) (by rw [←h48, ←sp15]; exact st15.free.fst)
      0x0000140a (by constructor; decide; decide; kernel_rfl) (by decide)
    exact (by decide : branchTarget 0x200ca1 5 ((0x0000140a : BitVec 32).signExtend 64) = 0x2020b0) ▸ c
  have fl16 : Flow r k (k+16) (TfMask sp slot) :=
    ((fl6.trans (.plain midStill)).trans (Flow.push p16 (by
      have hc : Cell (r.state (k+15)).cpu.external (sp - 48) := by
        rw [←h48, ←sp15]; exact st15.free.fst
      exact pushBound 48 (by decide) hc (by decide)))).allow fun _ => Or.inl
  have r15_12 : reg (stage r (k+12)) 15 = num (slot.val * 0x390) := by
    rw [p12.val, p11.other 0 (by decide), p10.regs 0, p9.regs 0, p8.other 0 (by decide), rax7]
    exact mul_procStride slot
  have r14_13 : reg (stage r (k+13)) 14 = Roles.procAddr slot := by
    rw [p13.val, r15_12]
    exact add_procBase slot
  have rbx_11 : reg (stage r (k+11)) 3 = tfPtr := by
    rw [p11.val, p10.regs 7, p9.regs 7, p8.other 7 (by decide), p7.other 7 (by decide), rdi6]
  have rbx16 : reg (stage r (k+16)) 3 = tfPtr := by
    rw [p16.regs 3 (by decide), p15.other 3 (by decide), p14.other 3 (by decide),
      p13.other 3 (by decide), p12.other 3 (by decide), rbx_11]
  have r14_16 : reg (stage r (k+16)) 14 = Roles.procAddr slot := by
    rw [p16.regs 14 (by decide), p15.other 14 (by decide), p14.other 14 (by decide), r14_13]
  have r15_16 : reg (stage r (k+16)) 15 = num (slot.val * 0x390) := by
    rw [p16.regs 15 (by decide), p15.other 15 (by decide), p14.other 15 (by decide),
      p13.other 15 (by decide), r15_12]
  have rdi16 : reg (stage r (k+16)) 7 = Roles.procAddr slot := by
    rw [p16.regs 7 (by decide), p15.other 7 (by decide), p14.val, r14_13]
  have rsi16 : reg (stage r (k+16)) 6 = tfPtr := by
    rw [p16.regs 6 (by decide), p15.val, p14.other 3 (by decide), p13.other 3 (by decide),
      p12.other 3 (by decide), rbx_11]
  have st16 : Stack r (k+16) (depth + 1) (0x200ca6 :: dispatchSaved r k ret) := by
    have sp15' : reg (stage r (k+15)) 4 - 8 = sp - 48 := by rw [sp15, h48]
    have p16' : Pushed r (k+15) root 0x2020b0 (reg (stage r (k+15)) 4 - 8) 0x200ca6 := by
      rw [sp15']; exact p16
    have pushed := st15.push p16'
    have hSaved : [reg (stage r (k+5)) 0, reg (stage r (k+4)) 3, reg (stage r (k+3)) 14,
        reg (stage r (k+2)) 15, reg (stage r k) 5, ret] = dispatchSaved r k ret := by
      simp only [dispatchSaved, r0_5, r3_4, r14_3, r15_2]
    rwa [hSaved] at pushed
  exact ⟨p16, st16, fl16, rdi16, rsi16, rbx16, r14_16, r15_16⟩

private theorem dispatchCallTarget {depth : Nat} (o : Ordinary r)
    (pc : Reached r l root 0x200ca6)
    (ptr : reg (stage r l) 4 = sp - 40)
    (rbx : reg (stage r l) 3 = tfPtr)
    (r14 : reg (stage r l) 14 = Roles.procAddr slot)
    (r15 : reg (stage r l) 15 = num (slot.val * 0x390))
    (saved : Words (r.state l).cpu.external (sp - 40) (dispatchSaved r k ret))
    (cell : Cell (r.state l).cpu.external (sp - 48))
    (space : Space (r.state l).cpu.external (sp - 48) (depth + 1))
    (flow : Flow r k l (TfMask sp slot))
    (copied : ∀ i < 22, memLoad (r.state l).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64)
    (spLo : 0x1200000 ≤ sp.toNat) :
    let m := l + 2
    Entering r m root 0x200a20 0x200cae (depth + 1) ∧
    reg (stage r m) 4 = sp - 48 ∧
    reg (stage r m) 7 = Roles.procAddr slot ∧
    reg (stage r m) 3 = tfPtr ∧
    reg (stage r m) 14 = Roles.procAddr slot ∧
    reg (stage r m) 15 = num (slot.val * 0x390) ∧
    Words (r.state m).cpu.external (sp - 40) (dispatchSaved r k ret) ∧
    Flow r k m (TfMask sp slot) ∧
    (∀ i < 22, memLoad (r.state m).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64) := by
  have h48 : sp - 40 - 8 = sp - 48 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have h48s : (sp - 48).toNat = sp.toNat - 48 := BitVec.toNat_sub_of_le (by change 48 ≤ sp.toNat; omega)
  have h40s : (sp - 40).toNat = sp.toNat - 40 := BitVec.toNat_sub_of_le (by change 40 ≤ sp.toNat; omega)
  have p18 : Changed r l root 0x200ca9 7 (reg (stage r l) 14) :=
    Channel.mov64RRStep o pc 0x4c 0xf7 (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
  have sp1 : reg (stage r (l+1)) 4 = sp - 40 := (p18.other 4 (by decide)).trans ptr
  have cell1 : Cell (r.state (l+1)).cpu.external (sp - 48) :=
    cell.transport p18.still.frame
  have p19 : Pushed r (l+1) root 0x200a20 (sp - 48) 0x200cae := by
    have c := call o p18.dest (by rw [sp1, h48]) cell1
      0xfffffd72 (by constructor; decide; decide; kernel_rfl) (by decide)
    exact (by decide : branchTarget 0x200ca9 5 ((0xfffffd72 : BitVec 32).signExtend 64) = 0x200a20) ▸ c
  have full : Flow r k (l+2) (TfMask sp slot) :=
    (flow.trans (.plain p18.still)).trans ((Flow.push (z := sp) p19 (by omega)).allow fun _ => Or.inl)
  have words : Words (r.state (l+2)).cpu.external (sp - 40) (dispatchSaved r k ret) := by
    have tail : Flow r l (l+2) (StackPart (sp - 40)) :=
      (Flow.plain p18.still).trans (Flow.push (z := sp - 40) p19 (by omega))
    exact saved.above (fun y ylo yhi => tail.frame y (.inl yhi) (fun hs => by have := hs.2; omega))
  have room : Space (r.state (l+2)).cpu.external (sp - 48) (depth + 1) :=
    (space.move fun _ c => c.transport p18.still.frame).move fun _ c => p19.keep c
  refine ⟨enterPushed p19 room (by decide), p19.ptr, ?_, ?_, ?_, ?_, words, full, ?_⟩
  · rw [p19.regs 7 (by decide), p18.val, r14]
  · rw [p19.regs 3 (by decide), p18.other 3 (by decide), rbx]
  · rw [p19.regs 14 (by decide), p18.other 14 (by decide), r14]
  · rw [p19.regs 15 (by decide), p18.other 15 (by decide), r15]
  · intro i hi
    have wb := tfWord_val slot hi; have fb := tfBase_val slot; have sl := slot.isLt
    have tailEq : memLoad (r.state (l+2)).cpu.external (tfWord slot i) 64 =
        memLoad (r.state l).cpu.external (tfWord slot i) 64 := by
      have ovTail : Over r l (l+2) := (Over.plain p18.still).trans p19.over
      apply memLoad_congr; intro j hj
      have ba := Pipes.small_add (a := tfWord slot i) (i := j) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [ovTail.frame _ (by omega)]
    exact tailEq.trans (copied i hi)

set_option maxHeartbeats 2400000 in
theorem dispatchToTrampoline {depth : Nat} (o : Ordinary r)
    (a : Entering r k root 0x200c70 ret (depth + 7))
    (rdi : reg (stage r k) 7 = tfPtr)
    (curSlot : Backed (r.state k).cpu.external curSlotAddr 4 ∧
      ramReadU32 (r.state k).cpu.external curSlotAddr = slot.val.toUInt32)
    (src : TfBacked (r.state k).cpu.external tfPtr)
    (dst : ProcTfWritable (r.state k).cpu.external slot)
    (disj : (reg (stage r k) 4).toNat ≤ tfPtr.toNat) :
    let sp := reg (stage r k) 4
    let m := k + 134
    Entering r m root 0x200a20 0x200cae (depth + 1) ∧
    reg (stage r m) 4 = sp - 48 ∧
    reg (stage r m) 7 = Roles.procAddr slot ∧
    reg (stage r m) 3 = tfPtr ∧
    reg (stage r m) 14 = Roles.procAddr slot ∧
    reg (stage r m) 15 = num (slot.val * 0x390) ∧
    Words (r.state m).cpu.external (sp - 40) (dispatchSaved r k ret) ∧
    Flow r k m (TfMask sp slot) ∧
    (∀ i < 22, memLoad (r.state m).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64) := by
  let sp := reg (stage r k) 4
  obtain ⟨p16, st16, fl16, rdi16, rsi16, rbx16, r14_16, r15_16⟩ :=
    dispatchToSave o a rdi curSlot
  have h48 : sp - 40 - 8 = sp - 48 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have h48add : sp - 48 + 8 = sp - 40 := by rw [←h48, BitVec.sub_add_cancel]
  have spLo : 0x1200000 ≤ sp.toNat := a.stack.words.first.lo
  have h48s : (sp - 48).toNat = sp.toNat - 48 := BitVec.toNat_sub_of_le (by change 48 ≤ sp.toNat; omega)
  have sp48Le : (sp - 48).toNat ≤ sp.toNat := by omega
  have ent16 : Entering r (k+16) root 0x2020b0 0x200ca6 1 :=
    ⟨p16.dest, ⟨st16.free.limit (by omega), st16.words.first, True.intro⟩, by decide⟩
  have fl16D : Flow r k (k+16) (DispatchMask sp slot) := fl16.allow fun _ => TfMask.toDispatch
  have result := procSaveTf o ent16 rdi16 rsi16
    (src.grow fl16D disj) (dst.grow fl16D) (by rw [p16.ptr]; exact Nat.le_trans sp48Le disj)
  dsimp only at result
  rw [show k+16+116 = k+132 from rfl] at result
  obtain ⟨back132, flSaveRaw, copied132⟩ := result
  have flSave : Flow r (k+16) (k+132) (TfMask sp slot) := by
    refine flSaveRaw.allow ?_
    rintro y (hs | hp)
    · rw [p16.ptr] at hs
      exact .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 sp48Le⟩
    · exact .inr hp
  have fl132 : Flow r k (k+132) (TfMask sp slot) := fl16.trans flSave
  have sp132 : reg (stage r (k+132)) 4 = sp - 40 := by
    have := back132.ptr; rw [p16.ptr, h48add] at this; exact this
  have rbx132 : reg (stage r (k+132)) 3 = tfPtr :=
    (back132.keep 3 (by decide) (by decide)).trans rbx16
  have r14_132 : reg (stage r (k+132)) 14 = Roles.procAddr slot :=
    (back132.keep 14 (by decide) (by decide)).trans r14_16
  have r15_132 : reg (stage r (k+132)) 15 = num (slot.val * 0x390) :=
    (back132.keep 15 (by decide) (by decide)).trans r15_16
  have saved132 : Words (r.state (k+132)).cpu.external (sp - 40) (dispatchSaved r k ret) := by
    have w16 : Words (r.state (k+16)).cpu.external (sp - 40) (dispatchSaved r k ret) := by
      have := st16.words.rest; rwa [p16.ptr, h48add] at this
    have ab := back132.stack
    rw [p16.ptr, h48add] at ab
    exact w16.above ab
  have cell48_132 : Cell (r.state (k+132)).cpu.external (sp - 48) := by
    have c16 : Cell (r.state (k+16)).cpu.external (sp - 48) := by
      have := st16.words.first.toCell; rwa [p16.ptr] at this
    exact flowCell flSave c16
  have space48_132 : Space (r.state (k+132)).cpu.external (sp - 48) (depth + 1) := by
    have f16 : Space (r.state (k+16)).cpu.external (sp - 48) (depth + 1) := by
      have := st16.free; rwa [p16.ptr] at this
    exact flowSpace flSave f16
  exact dispatchCallTarget (l := k+132) (sp := sp) (depth := depth) o back132.dest sp132 rbx132 r14_132 r15_132 saved132 cell48_132
    space48_132 fl132 (fun i hi => (copied132 i hi).trans (src.wordEq fl16D disj hi)) spLo

theorem dispatchTarget (o : Ordinary r) (h : Reached r k root 0x200a20) :
    Retained r k root 0x208280 :=
  jump32 o h 0x785b (by constructor; decide; decide; kernel_rfl) (by decide)

theorem dispatchEnter {depth : Nat} (o : Ordinary r)
    (a : Entering r k root 0x200c70 ret (depth + 7))
    (rdi : reg (stage r k) 7 = tfPtr)
    (curSlot : Backed (r.state k).cpu.external curSlotAddr 4 ∧
      ramReadU32 (r.state k).cpu.external curSlotAddr = slot.val.toUInt32)
    (src : TfBacked (r.state k).cpu.external tfPtr)
    (dst : ProcTfWritable (r.state k).cpu.external slot)
    (disj : (reg (stage r k) 4).toNat ≤ tfPtr.toNat) :
    let sp := reg (stage r k) 4
    let m := k + 135
    Entering r m root 0x208280 0x200cae (depth + 1) ∧
    reg (stage r m) 4 = sp - 48 ∧
    reg (stage r m) 7 = Roles.procAddr slot ∧
    reg (stage r m) 3 = tfPtr ∧
    reg (stage r m) 14 = Roles.procAddr slot ∧
    reg (stage r m) 15 = num (slot.val * 0x390) ∧
    Words (r.state m).cpu.external (sp - 40) (dispatchSaved r k ret) ∧
    Flow r k m (TfMask sp slot) ∧
    (∀ i < 22, memLoad (r.state m).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64) := by
  obtain ⟨entry,ptr,arg,bx,r14,r15,saved,flow,copied⟩ :=
    dispatchToTrampoline o a rdi curSlot src dst disj
  have j := dispatchTarget o entry.dest
  refine ⟨⟨j.dest,entry.stack.still j.still (j.regs 4),entry.low⟩,
    (j.regs 4).trans ptr,(j.regs 7).trans arg,(j.regs 3).trans bx,
    (j.regs 14).trans r14,(j.regs 15).trans r15,saved.above (.plain j.still.frame),
    flow.trans (.plain j.still),?_⟩
  intro i hi
  refine Eq.trans ?_ (copied i hi)
  apply memLoad_congr
  intro y hy
  have wb := tfWord_val slot hi
  have fb := tfBase_val slot
  have sl := slot.isLt
  have ba := Pipes.small_add (a := tfWord slot i) (i := y) (by omega)
  simp only [memByte,PhysicalMemory.read]
  rw [j.still.frame _ (by omega)]

theorem dispatchEpilogue {depth : Nat} {v0 v3 v14 v15 v5 : Word} (o : Ordinary r)
    (h : Reached r k root 0x200ce7)
    (rbx : reg (stage r k) 3 = tfPtr)
    (rsp : reg (stage r k) 4 = sp - 40)
    (saved : Words (r.state k).cpu.external (sp - 40) [v0, v3, v14, v15, v5, ret])
    (space : Space (r.state k).cpu.external (sp - 40) depth)
    (lowRet : ret.toNat < 2^32) :
    Entering r (k+7) root 0x201f30 ret (depth + 5) ∧
    Still r k (k+7) ∧
    reg (stage r (k+7)) 7 = tfPtr ∧
    reg (stage r (k+7)) 4 = sp ∧
    reg (stage r (k+7)) 3 = v3 ∧
    reg (stage r (k+7)) 14 = v14 ∧
    reg (stage r (k+7)) 15 = v15 ∧
    reg (stage r (k+7)) 5 = v5 ∧
    (∀ j, j ≠ 7 → j ≠ 4 → j ≠ 3 → j ≠ 14 → j ≠ 15 → j ≠ 5 →
      reg (stage r (k+7)) j = reg (stage r k) j) := by
  have h40 : sp - 40 + 8 = sp - 32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have h32 : sp - 32 + 8 = sp - 24 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have h24 : sp - 24 + 8 = sp - 16 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have h16 : sp - 16 + 8 = sp - 8 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have add8_0 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t1, step1, e1⟩ := plain h 0x200cea
    (mov_r64_r64_effect_step 0x200ce7 0x48 0xdf (by decide) rfl)
    (mov_r64_r64_effect_exact 0x200ce7 0x48 0xdf (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p1 : Changed r k root 0x200cea 7 (reg (stage r k) 3) :=
    Fetched.change step1 o e1.writes (fun j ne =>
      e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7, .rip]; simp; exact ne) rfl)
  letI := binding r (k+1)
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t2, step2, e2⟩ := plain p1.dest 0x200cee
    (add_r64_imm8_effect_step 0x200cea 0x48 0xc4 8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x200cea 0x48 0xc4 8 (by decide) rfl rfl)
    p1.dest.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p2 : Changed r (k+1) root 0x200cee 4 (reg (stage r (k+1)) 4 + 8) :=
    Fetched.change step2 o e2.writes (fun j ne =>
      e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4, .flags, .rip]; simp; exact ne) rfl)
  have sp2 : reg (stage r (k+2)) 4 = sp - 32 := by
    rw [p2.val, p1.other 4 (by decide), rsp]; exact h40
  have w2 : Words (r.state (k+2)).cpu.external (sp - 32) [v3, v14, v15, v5, ret] := by
    have w1 := saved.above (.plain p1.below)
    have := w1.shift p2.below
    rwa [h40] at this
  have p3 := pop o p2.dest sp2 w2.first 0x5b (by unfold PopOpcode; decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have sp3 : reg (stage r (k+3)) 4 = sp - 24 := p3.ptr.trans h32
  have w3 : Words (r.state (k+3)).cpu.external (sp - 24) [v14, v15, v5, ret] := by
    have := w2.shift p3.below; rwa [h32] at this
  have p4 := popHi o p3.dest sp3 w3.first 0x5e (by unfold PopOpcode; decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have sp4 : reg (stage r (k+4)) 4 = sp - 16 := p4.ptr.trans h24
  have w4 : Words (r.state (k+4)).cpu.external (sp - 16) [v15, v5, ret] := by
    have := w3.shift p4.below; rwa [h24] at this
  have p5 := popHi o p4.dest sp4 w4.first 0x5f (by unfold PopOpcode; decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have sp5 : reg (stage r (k+5)) 4 = sp - 8 := p5.ptr.trans h16
  have w5 : Words (r.state (k+5)).cpu.external (sp - 8) [v5, ret] := by
    have := w4.shift p5.below; rwa [h16] at this
  have p6 := pop o p5.dest sp5 w5.first 0x5d (by unfold PopOpcode; decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have sp6 : reg (stage r (k+6)) 4 = sp := p6.ptr.trans add8_0
  have w6 : Words (r.state (k+6)).cpu.external sp [ret] := by
    have := w5.shift p6.below; rwa [add8_0] at this
  have p7Raw := jump32 o p6.dest 0x00001237 (by constructor; decide; decide; kernel_rfl) (by decide)
  have p7 : Retained r (k+6) root 0x201f30 :=
    (by decide : branchTarget 0x200cf4 5 ((0x00001237 : BitVec 32).signExtend 64) = 0x201f30) ▸ p7Raw
  have allStill : Still r k (k+7) :=
    (((p1.still.trans p2.still).trans (p3.still.trans p4.still)).trans (p5.still.trans p6.still)).trans p7.still
  have sp7 : reg (stage r (k+7)) 4 = sp := (p7.regs 4).trans sp6
  have hr3 : gprNumber 0 0 (opcodeReg 0x5b) = 3 := by decide
  have hr14 : gprNumber 0 1 (opcodeReg 0x5e) = 14 := by decide
  have hr15 : gprNumber 0 1 (opcodeReg 0x5f) = 15 := by decide
  have hr5 : gprNumber 0 0 (opcodeReg 0x5d) = 5 := by decide
  have c0 : Cell (r.state (k+7)).cpu.external (sp - 40) := saved.first.toCell.transport allStill.frame
  have c1 : Cell (r.state (k+7)).cpu.external (sp - 32) := by
    have := saved.rest.first.toCell.transport allStill.frame; rwa [h40] at this
  have c2 : Cell (r.state (k+7)).cpu.external (sp - 24) := by
    have := saved.rest.rest.first.toCell.transport allStill.frame
    rwa [h40, h32] at this
  have c3 : Cell (r.state (k+7)).cpu.external (sp - 16) := by
    have := saved.rest.rest.rest.first.toCell.transport allStill.frame
    rwa [h40, h32, h24] at this
  have c4 : Cell (r.state (k+7)).cpu.external (sp - 8) := by
    have := saved.rest.rest.rest.rest.first.toCell.transport allStill.frame
    rwa [h40, h32, h24, h16] at this
  have space7 : Space (r.state (k+7)).cpu.external sp (depth + 5) :=
    spaceOfWords c0 c1 c2 c3 c4 (space.move fun _ c => c.transport allStill.frame)
  have w7 : Words (r.state (k+7)).cpu.external sp [ret] := w6.above (.plain p7.below)
  refine ⟨⟨p7.dest, ⟨by rw [sp7]; exact space7, by rw [sp7]; exact w7⟩, lowRet⟩, allStill,
    ?_, sp7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p7.regs 7, p6.regs 7 (by decide) (by decide), p5.regs 7 (by decide) (by decide),
      p4.regs 7 (by decide) (by decide), p3.regs 7 (by decide) (by decide),
      p2.other 7 (by decide), p1.val, rbx]
  · rw [p7.regs 3, p6.regs 3 (by decide) (by decide), p5.regs 3 (by decide) (by decide),
      p4.regs 3 (by decide) (by decide)]; exact hr3 ▸ p3.val
  · rw [p7.regs 14, p6.regs 14 (by decide) (by decide), p5.regs 14 (by decide) (by decide)]
    exact hr14 ▸ p4.val
  · rw [p7.regs 15, p6.regs 15 (by decide) (by decide)]
    exact hr15 ▸ p5.val
  · rw [p7.regs 5]; exact hr5 ▸ p6.val
  · intro j n7 n4 n3 n14 n15 n5
    rw [p7.regs j, p6.regs j (by rw [hr5]; exact n5) n4,
      p5.regs j (by rw [hr15]; exact n15) n4, p4.regs j (by rw [hr14]; exact n14) n4,
      p3.regs j (by rw [hr3]; exact n3) n4, p2.other j n4, p1.other j n7]

theorem dispatchExitNormal {depth : Nat} {v0 v3 v14 v15 v5 : Word} (o : Ordinary r)
    (h : Reached r k root 0x200cae)
    (r15 : reg (stage r k) 15 = num (slot.val * 0x390))
    (rbx : reg (stage r k) 3 = tfPtr)
    (rsp : reg (stage r k) 4 = sp - 40)
    (rax : reg (stage r k) 0 = rv)
    (hne : rv ≠ kBlock)
    (saved : Words (r.state k).cpu.external (sp - 40) [v0, v3, v14, v15, v5, ret])
    (space : Space (r.state k).cpu.external (sp - 40) depth)
    (lowRet : ret.toNat < 2^32)
    (stRun : Backed (r.state k).cpu.external (stateAddr slot) 4 ∧
      memLoad (r.state k).cpu.external (stateAddr slot) 32 = 1)
    (raxWr : Writable (r.state k).cpu.external (tfWord slot 14) 8) :
    Entering r (k+14) root 0x201f30 ret (depth + 5) ∧
    Flow r k (k+14) (ProcWrite slot) ∧
    reg (stage r (k+14)) 7 = tfPtr ∧
    reg (stage r (k+14)) 4 = sp ∧
    reg (stage r (k+14)) 3 = v3 ∧
    reg (stage r (k+14)) 14 = v14 ∧
    reg (stage r (k+14)) 15 = v15 ∧
    reg (stage r (k+14)) 5 = v5 ∧
    memLoad (r.state (k+14)).cpu.external (tfWord slot 14) 64 = rv ∧
    memLoad (r.state (k+14)).cpu.external (stateAddr slot) 32 = 1 ∧
    (∀ i < 22, i ≠ 14 →
      memLoad (r.state (k+14)).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfWord slot i) 64) := by
  have sl := slot.isLt
  have fb := tfBase_val slot
  have sb := stateAddr_val slot
  have w14 := tfWord_val slot (i := 14) (by decide)
  obtain ⟨p1, fl1⟩ := cmpMem32Step o h 0x41 (by decide) (.base 15 (.d32 0x20d4c0))
    (by decide) (by decide) (by decide) 1 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r k) 15 + 0x20d4c0 = stateAddr slot; rw [r15]; exact stateAddr_of_r15 slot)
    stRun.1
  have c2 : cc (stage r (k+1)) 5 = false := by
    rw [cc, fl1, condHolds_5, cmpSpec_ZF, stRun.2]; decide
  have p2 := cond8 o p1.dest 5 0x2f false c2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h2 : Reached r (k+2) root 0x200cb8 := Trap.rebase p2.dest (by decide)
  have p3 := mov64Imm64Step o h2 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) kBlock
    (by constructor; decide; decide; kernel_rfl)
  have hrcx : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (opcodeReg 0xb9) = 1 := by decide
  have rcx3 : reg (stage r (k+3)) 1 = kBlock := hrcx ▸ p3.val
  have rax3 : reg (stage r (k+3)) 0 = rv := by
    rw [p3.other 0 (by rw [hrcx]; decide), p2.regs 0, p1.regs 0, rax]
  obtain ⟨p4, fl4⟩ := Loop.compare o p3.dest 0xc8 rfl (by constructor; decide; decide; kernel_rfl)
  have hrm0 : gprNumber 0 0 (modrmRm 0xc8) = 0 := by decide
  have hrg1 : gprNumber 0 0 (modrmReg 0xc8) = 1 := by decide
  have c5 : cc (stage r (k+4)) 5 = true := by
    rw [cc, fl4, hrm0, hrg1, condHolds_5, cmpSpec_ZF, rax3, rcx3]
    simp [beq_eq_false_iff_ne.mpr hne]
  have p5 := cond8 o p4.dest 5 0x0a true c5 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h5 : Reached r (k+5) root 0x200cd1 := Trap.rebase p5.dest (by decide)
  have preStill : Still r k (k+5) :=
    ((p1.still.trans p2.still).trans p3.still).trans (p4.still.trans p5.still)
  have r15_5 : reg (stage r (k+5)) 15 = num (slot.val * 0x390) := by
    rw [p5.regs 15, p4.regs 15, p3.other 15 (by rw [hrcx]; decide), p2.regs 15, p1.regs 15, r15]
  have rax5 : reg (stage r (k+5)) 0 = rv := by
    rw [p5.regs 0, p4.regs 0, rax3]
  have wr5 : Writable (r.state (k+5)).cpu.external (tfWord slot 14) 8 := by
    refine ⟨⟨raxWr.toBacked.lo, raxWr.toBacked.hi, fun j hj => ?_⟩, raxWr.safe⟩
    have ba := Pipes.small_add (a := tfWord slot 14) (i := j) (by omega)
    rw [preStill.frame _ (by omega)]
    exact raxWr.toBacked.live j hj
  obtain ⟨h6, reg6, fl6, after6⟩ := store64Step (P := ProcWrite slot) o h5 0x49 (by decide) 0
    (.base 15 (.d32 0x20d480)) (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+5)) 15 + 0x20d480 = tfWord slot 14; rw [r15_5]; exact tfRax_of_r15 slot)
    wr5 (by omega)
    (fun j hj => by
      have ba := Pipes.small_add (a := tfWord slot 14) (i := j) (by omega)
      exact ⟨by omega, by omega⟩)
  have h6' : Reached r (k+6) root 0x200cd8 := Trap.rebase h6 (by decide)
  have p7Raw := jump8 o h6' 0x0d (by constructor; decide; decide; kernel_rfl) (by decide)
  have p7 : Retained r (k+6) root 0x200ce7 :=
    (by decide : branchTarget 0x200cd8 2 ((0x0d : BitVec 8).signExtend 64) = 0x200ce7) ▸ p7Raw
  have fl7 : Flow r k (k+7) (ProcWrite slot) :=
    ((Flow.plain preStill).trans fl6).trans (.plain p7.still)
  have rbx7 : reg (stage r (k+7)) 3 = tfPtr := by
    rw [p7.regs 3, reg6 3, p5.regs 3, p4.regs 3, p3.other 3 (by rw [hrcx]; decide),
      p2.regs 3, p1.regs 3, rbx]
  have rsp7 : reg (stage r (k+7)) 4 = sp - 40 := by
    rw [p7.regs 4, reg6 4, p5.regs 4, p4.regs 4, p3.other 4 (by rw [hrcx]; decide),
      p2.regs 4, p1.regs 4, rsp]
  have ab7 : Above (r.state (k+7)).cpu.external (r.state k).cpu.external (sp - 40) := by
    intro y ylo yhi
    have s40lo : 0x1200000 ≤ (sp - 40).toNat := saved.first.lo
    exact fl7.frame y (.inl yhi) (fun hp => hp.offStack (by omega))
  obtain ⟨ent, epStill, rdiE, rspE, r3E, r14E, r15E, r5E, _⟩ :=
    dispatchEpilogue o p7.dest rbx7 rsp7 (saved.above ab7) (flowSpace fl7 space) lowRet
  have tailStill : Still r (k+6) (k+14) := p7.still.trans epStill
  have flAll : Flow r k (k+14) (ProcWrite slot) := fl7.trans (.plain epStill)
  have hr0Src : gprNumber 0 (rexR (UInt8.toBitVec 0x49)) 0 = 0 := by decide
  refine ⟨ent, flAll, rdiE, rspE, r3E, r14E, r15E, r5E, ?_, ?_, ?_⟩
  · have hms : memLoad (memStore (r.state (k+5)).cpu.external (tfWord slot 14) rv)
        (tfWord slot 14) 64 = rv := memLoad_memStore (n := 64) _ _ (by decide) (by decide) _
    rw [←hms]
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := tfWord slot 14) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [tailStill.frame _ (by omega), after6 _ (by omega), hr0Src, rax5]
  · refine (memLoad_congr fun b hb => ?_).trans stRun.2
    have ba := Pipes.small_add (a := stateAddr slot) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [tailStill.frame _ (by omega), after6 _ (by omega),
      memStore_getElem?_of_ne _ _ _ _ (by
        intro b2 hb2 eq
        have ba2 := Pipes.small_add (a := tfWord slot 14) (i := b2) (by omega)
        rw [eq] at ba2; omega),
      preStill.frame _ (by omega)]
  · intro i hi hne14
    have wi := tfWord_val slot hi
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := tfWord slot i) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [tailStill.frame _ (by omega), after6 _ (by omega),
      memStore_getElem?_of_ne _ _ _ _ (by
        intro b2 hb2 eq
        have ba2 := Pipes.small_add (a := tfWord slot 14) (i := b2) (by omega)
        rw [eq] at ba2; omega),
      preStill.frame _ (by omega)]

theorem dispatchExitParked {depth : Nat} {v0 v3 v14 v15 v5 : Word} (o : Ordinary r)
    (h : Reached r k root 0x200cae)
    (r15 : reg (stage r k) 15 = num (slot.val * 0x390))
    (rbx : reg (stage r k) 3 = tfPtr)
    (rsp : reg (stage r k) 4 = sp - 40)
    (rax : reg (stage r k) 0 = kBlock)
    (saved : Words (r.state k).cpu.external (sp - 40) [v0, v3, v14, v15, v5, ret])
    (space : Space (r.state k).cpu.external (sp - 40) depth)
    (lowRet : ret.toNat < 2^32)
    (stWr : Writable (r.state k).cpu.external (stateAddr slot) 4 ∧
      memLoad (r.state k).cpu.external (stateAddr slot) 32 = 1)
    (nrRd : Backed (r.state k).cpu.external (tfWord slot 14) 8 ∧
      memLoad (r.state k).cpu.external (tfWord slot 14) 64 ≠ 6) :
    Entering r (k+16) root 0x201f30 ret (depth + 5) ∧
    Flow r k (k+16) (ProcWrite slot) ∧
    reg (stage r (k+16)) 7 = tfPtr ∧
    reg (stage r (k+16)) 4 = sp ∧
    reg (stage r (k+16)) 3 = v3 ∧
    reg (stage r (k+16)) 14 = v14 ∧
    reg (stage r (k+16)) 15 = v15 ∧
    reg (stage r (k+16)) 5 = v5 ∧
    memLoad (r.state (k+16)).cpu.external (stateAddr slot) 32 = 2 ∧
    (∀ i < 22,
      memLoad (r.state (k+16)).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfWord slot i) 64) := by
  have sl := slot.isLt
  have fb := tfBase_val slot
  have sb := stateAddr_val slot
  have w14 := tfWord_val slot (i := 14) (by decide)
  obtain ⟨p1, fl1⟩ := cmpMem32Step o h 0x41 (by decide) (.base 15 (.d32 0x20d4c0))
    (by decide) (by decide) (by decide) 1 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r k) 15 + 0x20d4c0 = stateAddr slot; rw [r15]; exact stateAddr_of_r15 slot)
    stWr.1.toBacked
  have c2 : cc (stage r (k+1)) 5 = false := by
    rw [cc, fl1, condHolds_5, cmpSpec_ZF, stWr.2]; decide
  have p2 := cond8 o p1.dest 5 0x2f false c2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h2 : Reached r (k+2) root 0x200cb8 := Trap.rebase p2.dest (by decide)
  have p3 := mov64Imm64Step o h2 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) kBlock
    (by constructor; decide; decide; kernel_rfl)
  have hrcx : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (opcodeReg 0xb9) = 1 := by decide
  have rcx3 : reg (stage r (k+3)) 1 = kBlock := hrcx ▸ p3.val
  have rax3 : reg (stage r (k+3)) 0 = kBlock := by
    rw [p3.other 0 (by rw [hrcx]; decide), p2.regs 0, p1.regs 0, rax]
  obtain ⟨p4, fl4⟩ := Loop.compare o p3.dest 0xc8 rfl (by constructor; decide; decide; kernel_rfl)
  have hrm0 : gprNumber 0 0 (modrmRm 0xc8) = 0 := by decide
  have hrg1 : gprNumber 0 0 (modrmReg 0xc8) = 1 := by decide
  have c5 : cc (stage r (k+4)) 5 = false := by
    rw [cc, fl4, hrm0, hrg1, condHolds_5, cmpSpec_ZF, rax3, rcx3]; decide
  have p5 := cond8 o p4.dest 5 0x0a false c5 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h5 : Reached r (k+5) root 0x200cc7 := Trap.rebase p5.dest (by decide)
  have pre5Still : Still r k (k+5) :=
    ((p1.still.trans p2.still).trans p3.still).trans (p4.still.trans p5.still)
  have r15_5 : reg (stage r (k+5)) 15 = num (slot.val * 0x390) := by
    rw [p5.regs 15, p4.regs 15, p3.other 15 (by rw [hrcx]; decide), p2.regs 15, p1.regs 15, r15]
  have nrRd5 : Backed (r.state (k+5)).cpu.external (tfWord slot 14) 8 := by
    refine ⟨nrRd.1.lo, nrRd.1.hi, fun j hj => ?_⟩
    have ba := Pipes.small_add (a := tfWord slot 14) (i := j) (by omega)
    rw [pre5Still.frame _ (by omega)]
    exact nrRd.1.live j hj
  have nrVal5 : memLoad (r.state (k+5)).cpu.external (tfWord slot 14) 64 =
      memLoad (r.state k).cpu.external (tfWord slot 14) 64 := by
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := tfWord slot 14) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [pre5Still.frame _ (by omega)]
  obtain ⟨p6, fl6⟩ := cmpMem64Step o h5 0x49 (by decide) (.base 15 (.d32 0x20d480))
    (by decide) (by decide) (by decide) 6 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+5)) 15 + 0x20d480 = tfWord slot 14; rw [r15_5]; exact tfRax_of_r15 slot)
    nrRd5
  have c7 : cc (stage r (k+6)) 5 = true := by
    rw [cc, fl6, condHolds_5, cmpSpec_ZF, nrVal5,
      show (6 : BitVec 8).signExtend 64 = (6 : Word) by decide]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact nrRd.2
  have p7 := cond8 o p6.dest 5 0x09 true c7 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h7 : Reached r (k+7) root 0x200cda := Trap.rebase p7.dest (by decide)
  letI := binding r (k+7)
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t8, step8, e8⟩ := plain h7 0x200ce1
    (lea_r64_effect_step 0x200cda 0x49 (by decide) 0 (.base 15 (.d32 0x20d4c0)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x200cda 0x49 (by decide) 0 (.base 15 (.d32 0x20d4c0)) (by decide) rfl rfl)
    h7.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p8 : Changed r (k+7) root 0x200ce1 0 (reg (stage r (k+7)) 15 + 0x20d4c0) :=
    Fetched.change step8 o e8.writes (fun j ne =>
      e8.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .rip]; simp; exact ne) rfl)
  have pre8Still : Still r k (k+8) := pre5Still.trans ((p6.still.trans p7.still).trans p8.still)
  have rax8 : reg (stage r (k+8)) 0 = stateAddr slot := by
    rw [p8.val, p7.regs 15, p6.regs 15, r15_5]; exact stateAddr_of_r15 slot
  have stWr8 : Writable (r.state (k+8)).cpu.external (stateAddr slot) 4 := by
    refine ⟨⟨stWr.1.toBacked.lo, stWr.1.toBacked.hi, fun j hj => ?_⟩, stWr.1.safe⟩
    have ba := Pipes.small_add (a := stateAddr slot) (i := j) (by omega)
    rw [pre8Still.frame _ (by omega)]
    exact stWr.1.toBacked.live j hj
  obtain ⟨h9, reg9, fl9, after9⟩ := store32ImmStep (P := ProcWrite slot) o p8.dest
    (.base 0 .none) (by decide) (by decide) (by decide) 2
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+8)) 0 + 0 = stateAddr slot; rw [rax8]; exact BitVec.add_zero _)
    stWr8 (by omega)
    (fun j hj => by
      have ba := Pipes.small_add (a := stateAddr slot) (i := j) (by omega)
      exact ⟨by omega, by omega⟩)
  have h9' : Reached r (k+9) root 0x200ce7 := Trap.rebase h9 (by decide)
  have flTo9 : Flow r k (k+9) (ProcWrite slot) := (Flow.plain pre8Still).trans fl9
  have rbx9 : reg (stage r (k+9)) 3 = tfPtr := by
    rw [reg9 3, p8.other 3 (by decide), p7.regs 3, p6.regs 3, p5.regs 3, p4.regs 3,
      p3.other 3 (by rw [hrcx]; decide), p2.regs 3, p1.regs 3, rbx]
  have rsp9 : reg (stage r (k+9)) 4 = sp - 40 := by
    rw [reg9 4, p8.other 4 (by decide), p7.regs 4, p6.regs 4, p5.regs 4, p4.regs 4,
      p3.other 4 (by rw [hrcx]; decide), p2.regs 4, p1.regs 4, rsp]
  have ab9 : Above (r.state (k+9)).cpu.external (r.state k).cpu.external (sp - 40) := by
    intro y ylo yhi
    have s40lo : 0x1200000 ≤ (sp - 40).toNat := saved.first.lo
    exact flTo9.frame y (.inl yhi) (fun hp => hp.offStack (by omega))
  obtain ⟨ent, epStill, rdiE, rspE, r3E, r14E, r15E, r5E, _⟩ :=
    dispatchEpilogue o h9' rbx9 rsp9 (saved.above ab9) (flowSpace flTo9 space) lowRet
  have flAll : Flow r k (k+16) (ProcWrite slot) := flTo9.trans (.plain epStill)
  refine ⟨ent, flAll, rdiE, rspE, r3E, r14E, r15E, r5E, ?_, ?_⟩
  · have hms : memLoad (memStore (r.state (k+8)).cpu.external (stateAddr slot) (2 : BitVec 32))
        (stateAddr slot) 32 = 2 := memLoad_memStore (n := 32) _ _ (by decide) (by decide) _
    rw [←hms]
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := stateAddr slot) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [epStill.frame _ (by omega), after9 _ (by omega)]
  · intro i hi
    have wi := tfWord_val slot hi
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := tfWord slot i) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [epStill.frame _ (by omega), after9 _ (by omega),
      memStore_getElem?_of_ne _ _ _ _ (by
        intro b2 hb2 eq
        have ba2 := Pipes.small_add (a := stateAddr slot) (i := b2) (by omega)
        rw [eq] at ba2; omega),
      pre8Still.frame _ (by omega)]

end Dispatch
end JobChannel.HTTPS.Agent.Low
