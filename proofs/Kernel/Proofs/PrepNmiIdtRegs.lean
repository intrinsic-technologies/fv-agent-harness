import Kernel.Proofs.PrepNmiIdtChain
import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepMapExtra

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

theorem and32 (m : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 4) :
    PrepCert.Verified (PrepMemory.andImm32 m 0xffff) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm32_step s h m 0xffff hm hu hc lo

theorem or32 : PrepCert.Verified (PrepPci.orImm32 0xca 0x80000) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.or_r32_imm32_step s h 0xca 0x80000 rfl rfl hc lo

theorem add32 : PrepCert.Verified (PrepMap.add32Imm8 0xc1 1) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.add_r32_imm8_step s h 0xc1 1 rfl rfl hc lo

private theorem rex : RexWPrefix (0x48 : UInt8).toBitVec := by unfold RexWPrefix; decide
private theorem movabs : MovImmOpcode 0xbe := by unfold MovImmOpcode; decide

macro "idt_site " n:num use:term:max taken:term:max ok:term : term => `(
  PrepJoin.Early.Site.ofPrep ⟨$ok,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨$n,$use,$taken,rfl⟩,by prep_upper,by prep_df⟩
    (by intro x q; first | rfl | exact put_rsp x _ _ (by decide))
    (PrepJoin.Early.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)))

macro "idt_assign " pc:num target:num n:num use:term:max ok:term : tactic => `(tactic|
  (refine assign (pc := $pc) (target := $target) (idt_site $n $use (fun _ => false) $ok) (by unfold inText; decide) (fun _ => trivial) ?_
   intro regs flags m q
   rfl))

theorem clear_index : Assign 0x20026b 0x20026d 1
    (fun x => (((x.reg 1).setWidth 32) ^^^ ((x.reg 1).setWidth 32)).setWidth 64) := by
  idt_assign 0x20026b 0x20026d 2 (.bits 1) (PrepCert.Form.xor32_ok 0xc9 rfl)

theorem move_low : Assign 0x200275 0x200277 2
    (fun x => ((x.reg 0).setWidth 32).setWidth 64) := by
  idt_assign 0x200275 0x200277 2 .pure (PrepCert.Form.move32_ok 0xc2 rfl)

theorem mask_low : Assign 0x200277 0x20027d 2
    (fun x => ((x.reg 2).setWidth 32 &&& 0xffff).setWidth 64) := by
  idt_assign 0x200277 0x20027d 6 (.bits 1) (and32 0xe2 rfl rfl)

theorem add_segment : Assign 0x20027d 0x200283 2
    (fun x => ((x.reg 2).setWidth 32 ||| 0x80000).setWidth 64) := by
  idt_assign 0x20027d 0x200283 6 (.bits 1) or32

theorem copy_pointer : Assign 0x200283 0x200286 6 (fun x => x.reg 0) := by
  idt_assign 0x200283 0x200286 3 .pure (PrepCert.Form.move_ok 0x48 0xc6 rex rfl)

theorem get_middle : Assign 0x200286 0x20028a 6 (fun x => x.reg 6 >>> 16) := by
  idt_assign 0x200286 0x20028a 4 (.bits 2) (PrepCert.Form.shr64_ok 0x48 0xee 16 rex rfl rfl)

theorem mask_middle : Assign 0x20028a 0x200290 6
    (fun x => ((x.reg 6).setWidth 32 &&& 0xffff).setWidth 64) := by
  idt_assign 0x20028a 0x200290 6 (.bits 1) (and32 0xe6 rfl rfl)

theorem place_middle : Assign 0x200290 0x200294 6 (fun x => x.reg 6 <<< 48) := by
  idt_assign 0x200290 0x200294 4 (.bits 2) (PrepCert.Form.shl64_ok 0x48 0xe6 48 rex rfl rfl)

theorem add_middle : Assign 0x200294 0x200297 2 (fun x => x.reg 2 ||| x.reg 6) := by
  idt_assign 0x200294 0x200297 3 (.bits 1) (PrepCert.Form.or64_ok 0x48 0xf2 rex rfl)

theorem move_attributes : Assign 0x200297 0x2002a1 6 (fun _ => 0x8e0000000000) := by
  idt_assign 0x200297 0x2002a1 10 .pure (PrepCert.Form.imm64_ok 0x48 0xbe 0x8e0000000000 rex movabs)

theorem add_attributes : Assign 0x2002a1 0x2002a4 2 (fun x => x.reg 2 ||| x.reg 6) := by
  idt_assign 0x2002a1 0x2002a4 3 (.bits 1) (PrepCert.Form.or64_ok 0x48 0xf2 rex rfl)

theorem move_ist : Assign 0x2002a9 0x2002b3 6 (fun _ => 0x100000000) := by
  idt_assign 0x2002a9 0x2002b3 10 .pure (PrepCert.Form.imm64_ok 0x48 0xbe 0x100000000 rex movabs)

theorem add_ist : Assign 0x2002b3 0x2002b6 2 (fun x => x.reg 2 ||| x.reg 6) := by
  idt_assign 0x2002b3 0x2002b6 3 (.bits 1) (PrepCert.Form.or64_ok 0x48 0xf2 rex rfl)

theorem copy_index : Assign 0x2002b6 0x2002b9 6 (fun x => x.reg 1) := by
  idt_assign 0x2002b6 0x2002b9 3 .pure (PrepCert.Form.move_ok 0x48 0xce rex rfl)

theorem scale_index : Assign 0x2002b9 0x2002bd 6 (fun x => x.reg 6 <<< 4) := by
  idt_assign 0x2002b9 0x2002bd 4 (.bits 2) (PrepCert.Form.shl64_ok 0x48 0xe6 4 rex rfl rfl)

theorem get_high : Assign 0x2002c4 0x2002c8 0 (fun x => x.reg 0 >>> 32) := by
  idt_assign 0x2002c4 0x2002c8 4 (.bits 2) (PrepCert.Form.shr64_ok 0x48 0xe8 32 rex rfl rfl)

theorem inc_index : Assign 0x2002cf 0x2002d2 1
    (fun x => ((x.reg 1).setWidth 32 + 1).setWidth 64) := by
  idt_assign 0x2002cf 0x2002d2 3 (.bits 0) add32

theorem cmp_debug : PrepJoin.Early.Site 0x2002a4 (Form.cmp32 0xf9 1) := by
  exact idt_site 3 (.bits 0) (fun _ => false) (PrepCert.Form.cmp32_ok 0xf9 1 rfl rfl)

theorem skip_debug : PrepJoin.Early.Site 0x2002a7 (Form.jcc 5 0x0d) := by
  exact idt_site 2 .pure (fun f => condHolds 5 (StatusFlags.ofRFLAGS f)) (PrepCert.Form.jcc_ok 5 0x0d)

theorem cmp_end : PrepJoin.Early.Site 0x2002d2 (Form.cmp32 0xf9 32) := by
  exact idt_site 3 (.bits 0) (fun _ => false) (PrepCert.Form.cmp32_ok 0xf9 32 rfl rfl)

theorem jump_back : PrepJoin.Early.Site 0x2002d5 (Form.jcc 5 0x96) := by
  exact idt_site 2 .pure (fun f => condHolds 5 (StatusFlags.ofRFLAGS f)) (PrepCert.Form.jcc_ok 5 0x96)

end Kernel.Proofs.Direct.PrepNmi.Idt
