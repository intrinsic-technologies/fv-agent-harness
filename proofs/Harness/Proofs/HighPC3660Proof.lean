import Harness.Proofs.HighPC3660Forms
import Harness.Proofs.HighPC3660Spec

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3660
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem checked (p : Horizon r k t) (i b : Nat) (bs : List UInt8)
    (f : FormFamily) (rule : SlotTransportFor f) (cert : High.Supports f i bs)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (size : siteLength i = bs.length := by rfl)
    (gap : ∀ d : Fin (b - (i+1)), siteLength (i+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t i b :=
  High.covered p rule cert pin size gap

private theorem at3660 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3660 0x3665 :=
  checked p 0x3660 0x3665 [0x43, 0x89, 0x54, 0xba, 0x04]
    storeForm a.store (Cert.store (.mov_m32_r32 0x43 (by decide) 2 (.sib 10 (some 15) 2 (.d8 0x4)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3665 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3665 0x3669 :=
  checked p 0x3665 0x3669 [0x48, 0x8b, 0x55, 0xa0]
    movLoadForm a.loadWord (Cert.loadWord 0x48 (by decide) 2 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at3669 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3669 0x366b :=
  checked p 0x3669 0x366b [0x89, 0xc6]
    RegMove.form a.move (Cert.move (.mov_r32_r32 0xc6 (by decide)) rfl)

private theorem at366b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x366b 0x366d :=
  checked p 0x366b 0x366d [0x29, 0xd6]
    regAluForm a.arithmetic (Cert.arithmetic (.sub_r32_r32 0xd6 (by decide)) (by decide))

private theorem at366d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x366d 0x3672 :=
  checked p 0x366d 0x3672 [0x43, 0x89, 0x74, 0xba, 0x10]
    storeForm a.store (Cert.store (.mov_m32_r32 0x43 (by decide) 6 (.sib 10 (some 15) 2 (.d8 0x10)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3672 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3672 0x3675 :=
  checked p 0x3672 0x3675 [0x45, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r32_r32_rex 0x45 0xc0 (by decide) (by decide)) (by decide))

private theorem at3675 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3675 0x367b :=
  checked p 0x3675 0x367b [0x0f, 0x84, 0xda, 0x00, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0xda
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at367b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x367b 0x367e :=
  checked p 0x367b 0x367e [0x45, 0x89, 0xc0]
    RegMove.form a.move (Cert.move (.mov_r32_r32_rex 0x45 0xc0 (by decide) (by decide)) rfl)

private theorem at367e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x367e 0x3681 :=
  checked p 0x367e 0x3681 [0x4d, 0x89, 0xc7]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4d 0xc7 (by decide) (by decide)) rfl)

private theorem at3681 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3681 0x3684 :=
  checked p 0x3681 0x3684 [0x4c, 0x39, 0xc8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide))

private theorem from3660 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3660 0x3684 :=
  (((at3660 a p).join (at3665 a p)).join
      ((at3669 a p).join
        ((at366b a p).join (at366d a p)))).join
    (((at3672 a p).join (at3675 a p)).join
      ((at367b a p).join
        ((at367e a p).join (at3681 a p))))

private theorem at3684 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3684 0x3686 :=
  checked p 0x3684 0x3686 [0x73, 0x21]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 3 0x21
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3686 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3686 0x3689 :=
  checked p 0x3686 0x3689 [0x0f, 0xb6, 0x30]
    extendForm a.extend (Cert.extend 6 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl rfl)

private theorem at3689 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3689 0x3690 :=
  checked p 0x3689 0x3690 [0x48, 0x8d, 0x3d, 0x60, 0x5b, 0x02, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 7 (.rip 0x25b60) (by decide) (by decide) (by decide)) rfl)

private theorem at3690 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3690 0x3694 :=
  checked p 0x3690 0x3694 [0x80, 0x3c, 0x3e, 0x00]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m8_imm8 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3694 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3694 0x3696 :=
  checked p 0x3694 0x3696 [0x74, 0x11]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0x11
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3696 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3696 0x3699 :=
  checked p 0x3696 0x3699 [0x48, 0xff, 0xc0]
    regAluForm a.arithmetic (Cert.count (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) rfl)

private theorem at3699 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3699 0x369d :=
  checked p 0x3699 0x369d [0x48, 0x89, 0x45, 0xa8]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at369d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x369d 0x36a0 :=
  checked p 0x369d 0x36a0 [0x4c, 0x39, 0xc8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide))

private theorem at36a0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36a0 0x36a2 :=
  checked p 0x36a0 0x36a2 [0x75, 0xe4]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 5 0xe4
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at36a2 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36a2 0x36a7 :=
  checked p 0x36a2 0x36a7 [0xe9, 0xff, 0x08, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jmp32 0x8ff (by rw [ip]; decide)) rfl)

private theorem from3684 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3684 0x36a7 :=
  (((at3684 a p).join (at3686 a p)).join
      ((at3689 a p).join
        ((at3690 a p).join (at3694 a p)))).join
    (((at3696 a p).join (at3699 a p)).join
      ((at369d a p).join
        ((at36a0 a p).join (at36a2 a p))))

private theorem at36a7 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36a7 0x36aa :=
  checked p 0x36a7 0x36aa [0x4c, 0x39, 0xc8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide))

private theorem at36aa (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36aa 0x36b0 :=
  checked p 0x36aa 0x36b0 [0x0f, 0x84, 0xf6, 0x08, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0x8f6
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at36b0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36b0 0x36b3 :=
  checked p 0x36b0 0x36b3 [0x0f, 0xb6, 0x38]
    extendForm a.extend (Cert.extend 7 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl rfl)

private theorem at36b3 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36b3 0x36b6 :=
  checked p 0x36b3 0x36b6 [0x83, 0xff, 0x2c]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r32_imm8 0xff 0x2c (by decide) (by decide)) (by decide))

private theorem at36b6 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36b6 0x36bc :=
  checked p 0x36b6 0x36bc [0x0f, 0x84, 0x8d, 0x00, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0x8d
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at36bc (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36bc 0x36c4 :=
  checked p 0x36bc 0x36c4 [0x42, 0x8b, 0xb4, 0xbd, 0x1c, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Rex 0x42 (by decide) 6 (.sib 5 (some 15) 2 (.d32 0xfffffe1c)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at36c4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36c4 0x36c8 :=
  checked p 0x36c4 0x36c8 [0x48, 0x8d, 0x34, 0xb6]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 6 (.sib 6 (some 6) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at36c8 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36c8 0x36cb :=
  checked p 0x36c8 0x36cb [0x45, 0x31, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)) (by decide))

private theorem at36cb (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36cb 0x36d0 :=
  checked p 0x36cb 0x36d0 [0x41, 0x83, 0x3c, 0xb2, 0x01]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 10 (some 6) 2 .none) (by decide) (by decide) (by decide) 0x1)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at36d0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36d0 0x36d4 :=
  checked p 0x36d0 0x36d4 [0x41, 0x0f, 0x94, 0xc0]
    condForm a.cond (Cert.setZero)

private theorem from36a7 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36a7 0x36d4 :=
  (((at36a7 a p).join (at36aa a p)).join
      ((at36b0 a p).join
        ((at36b3 a p).join (at36b6 a p)))).join
    (((at36bc a p).join (at36c4 a p)).join
      ((at36c8 a p).join
        ((at36cb a p).join (at36d0 a p))))

private theorem at36d4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36d4 0x36d8 :=
  checked p 0x36d4 0x36d8 [0x41, 0xc1, 0xe0, 0x05]
    regLogicForm a.logic (Cert.shift)

private theorem at36d8 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36d8 0x36dc :=
  checked p 0x36d8 0x36dc [0x41, 0x83, 0xc8, 0x5d]
    regLogicForm a.logic (Cert.logic (fun _ => .or_r32_imm8_rex 0x41 0xc8 0x5d (by decide) (by decide) (by decide)) (by decide))

private theorem at36dc (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36dc 0x36df :=
  checked p 0x36dc 0x36df [0x41, 0x39, 0xf8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r32_r32_rex 0x41 0xf8 (by decide) (by decide)) (by decide))

private theorem at36df (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36df 0x36e5 :=
  checked p 0x36df 0x36e5 [0x0f, 0x85, 0xc1, 0x08, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x8c1
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at36e5 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36e5 0x36e8 :=
  checked p 0x36e5 0x36e8 [0x4d, 0x89, 0xf8]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4d 0xf8 (by decide) (by decide)) rfl)

private theorem at36e8 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36e8 0x36eb :=
  checked p 0x36e8 0x36eb [0x49, 0xff, 0xc8]
    regAluForm a.arithmetic (Cert.count (.dec_r64 0x49 0xc8 (by decide) (by decide) (by decide)) rfl)

private theorem at36eb (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36eb 0x36ee :=
  checked p 0x36eb 0x36ee [0x48, 0xff, 0xc0]
    regAluForm a.arithmetic (Cert.count (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) rfl)

private theorem at36ee (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36ee 0x36f2 :=
  checked p 0x36ee 0x36f2 [0x48, 0x89, 0x45, 0xa8]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at36f2 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36f2 0x36f6 :=
  checked p 0x36f2 0x36f6 [0x48, 0x8b, 0x7d, 0xc0]
    movLoadForm a.loadWord (Cert.loadWord 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at36f6 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36f6 0x36fb :=
  checked p 0x36f6 0x36fb [0x41, 0x89, 0x7c, 0xb2, 0x04]
    storeForm a.store (Cert.store (.mov_m32_r32 0x41 (by decide) 7 (.sib 10 (some 6) 2 (.d8 0x4)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem from36d4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36d4 0x36fb :=
  (((at36d4 a p).join (at36d8 a p)).join
      ((at36dc a p).join
        ((at36df a p).join (at36e5 a p)))).join
    (((at36e8 a p).join (at36eb a p)).join
      ((at36ee a p).join
        ((at36f2 a p).join (at36f6 a p))))

private theorem at36fb (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36fb 0x36fd :=
  checked p 0x36fb 0x36fd [0x89, 0xc7]
    RegMove.form a.move (Cert.move (.mov_r32_r32 0xc7 (by decide)) rfl)

private theorem at36fd (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36fd 0x36ff :=
  checked p 0x36fd 0x36ff [0x29, 0xd7]
    regAluForm a.arithmetic (Cert.arithmetic (.sub_r32_r32 0xd7 (by decide)) (by decide))

private theorem at36ff (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36ff 0x3704 :=
  checked p 0x36ff 0x3704 [0x41, 0x89, 0x7c, 0xb2, 0x10]
    storeForm a.store (Cert.store (.mov_m32_r32 0x41 (by decide) 7 (.sib 10 (some 6) 2 (.d8 0x10)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3704 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3704 0x3707 :=
  checked p 0x3704 0x3707 [0x4d, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x4d 0xc0 (by decide) (by decide)) (by decide))

private theorem at3707 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3707 0x370d :=
  checked p 0x3707 0x370d [0x0f, 0x85, 0x71, 0xff, 0xff, 0xff]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0xffffff71
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at370d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x370d 0x370f :=
  checked p 0x370d 0x370f [0xeb, 0x46]
    jumpForm a.jump (Cert.jump (fun _ ip => .jmp8 0x46 (by rw [ip]; decide)) rfl)

private theorem at370f (a : Rules) (p : Horizon r k t) : SiteRange r t 0x370f 0x3712 :=
  checked p 0x370f 0x3712 [0x44, 0x89, 0xc2]
    RegMove.form a.move (Cert.move (.mov_r32_r32_rex 0x44 0xc2 (by decide) (by decide)) rfl)

private theorem at3712 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3712 0x3715 :=
  checked p 0x3712 0x3715 [0x41, 0xff, 0xc0]
    regAluForm a.arithmetic (Cert.count (.inc_r32_rex 0x41 0xc0 (by decide) (by decide) (by decide)) rfl)

private theorem at3715 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3715 0x3719 :=
  checked p 0x3715 0x3719 [0x48, 0x8b, 0x75, 0xd0]
    movLoadForm a.loadWord (Cert.loadWord 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at3719 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3719 0x3720 :=
  checked p 0x3719 0x3720 [0x89, 0xb4, 0x95, 0x20, 0xfe, 0xff, 0xff]
    storeForm a.store (Cert.store (.mov_m32_r32_low 6 (.sib 5 (some 2) 2 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem from36fb (a : Rules) (p : Horizon r k t) : SiteRange r t 0x36fb 0x3720 :=
  (((at36fb a p).join (at36fd a p)).join
      ((at36ff a p).join
        ((at3704 a p).join (at3707 a p)))).join
    (((at370d a p).join (at370f a p)).join
      ((at3712 a p).join
        ((at3715 a p).join (at3719 a p))))

private theorem at3720 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3720 0x3724 :=
  checked p 0x3720 0x3724 [0x4c, 0x89, 0x45, 0xb8]
    movStoreForm a.storeWord (Cert.storeWord 0x4c (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at3724 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3724 0x3728 :=
  checked p 0x3724 0x3728 [0x41, 0x83, 0xf8, 0x40]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r32_imm8_rex 0x41 0xf8 0x40 (by decide) (by decide) (by decide)) (by decide))

private theorem at3728 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3728 0x372e :=
  checked p 0x3728 0x372e [0x0f, 0x84, 0x78, 0x08, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0x878
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at372e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x372e 0x3736 :=
  checked p 0x372e 0x3736 [0x48, 0x81, 0x7d, 0xd0, 0x00, 0x00, 0x01, 0x00]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m64_imm32 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x10000)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3736 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3736 0x373a :=
  checked p 0x3736 0x373a [0x48, 0x8b, 0x55, 0xc0]
    movLoadForm a.loadWord (Cert.loadWord 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at373a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x373a 0x373e :=
  checked p 0x373a 0x373e [0x48, 0x89, 0x55, 0xd0]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at373e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x373e 0x3744 :=
  checked p 0x373e 0x3744 [0x0f, 0x82, 0x5b, 0xfa, 0xff, 0xff]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 2 0xfffffa5b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3744 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3744 0x3749 :=
  checked p 0x3744 0x3749 [0xe9, 0x5d, 0x08, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jmp32 0x85d (by rw [ip]; decide)) rfl)

private theorem at3749 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3749 0x374c :=
  checked p 0x3749 0x374c [0x48, 0xff, 0xc0]
    regAluForm a.arithmetic (Cert.count (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) rfl)

private theorem at374c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x374c 0x3750 :=
  checked p 0x374c 0x3750 [0x48, 0x89, 0x45, 0xa8]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem from3720 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3720 0x3750 :=
  (((at3720 a p).join (at3724 a p)).join
      ((at3728 a p).join
        ((at372e a p).join (at3736 a p)))).join
    (((at373a a p).join (at373e a p)).join
      ((at3744 a p).join
        ((at3749 a p).join (at374c a p))))

private theorem at3750 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3750 0x3753 :=
  checked p 0x3750 0x3753 [0x4d, 0x89, 0xf8]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4d 0xf8 (by decide) (by decide)) rfl)

private theorem at3753 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3753 0x3755 :=
  checked p 0x3753 0x3755 [0xeb, 0xcb]
    jumpForm a.jump (Cert.jump (fun _ ip => .jmp8 0xcb (by rw [ip]; decide)) rfl)

private theorem at3755 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3755 0x3758 :=
  checked p 0x3755 0x3758 [0x4c, 0x39, 0xc8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide))

private theorem at3758 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3758 0x375a :=
  checked p 0x3758 0x375a [0x73, 0x1e]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 3 0x1e
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at375a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x375a 0x3761 :=
  checked p 0x375a 0x3761 [0x48, 0x8d, 0x35, 0x8f, 0x5a, 0x02, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 6 (.rip 0x25a8f) (by decide) (by decide) (by decide)) rfl)

private theorem at3761 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3761 0x3764 :=
  checked p 0x3761 0x3764 [0x0f, 0xb6, 0x10]
    extendForm a.extend (Cert.extend 2 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl rfl)

private theorem at3764 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3764 0x3768 :=
  checked p 0x3764 0x3768 [0x80, 0x3c, 0x32, 0x00]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m8_imm8 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3768 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3768 0x376a :=
  checked p 0x3768 0x376a [0x74, 0x0e]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0xe
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at376a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x376a 0x376d :=
  checked p 0x376a 0x376d [0x48, 0xff, 0xc0]
    regAluForm a.arithmetic (Cert.count (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) rfl)

private theorem at376d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x376d 0x3771 :=
  checked p 0x376d 0x3771 [0x48, 0x89, 0x45, 0xa8]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem from3750 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3750 0x3771 :=
  (((at3750 a p).join (at3753 a p)).join
      ((at3755 a p).join
        ((at3758 a p).join (at375a a p)))).join
    (((at3761 a p).join (at3764 a p)).join
      ((at3768 a p).join
        ((at376a a p).join (at376d a p))))

private theorem at3771 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3771 0x3774 :=
  checked p 0x3771 0x3774 [0x4c, 0x39, 0xc8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide))

private theorem at3774 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3774 0x3776 :=
  checked p 0x3774 0x3776 [0x75, 0xeb]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 5 0xeb
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3776 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3776 0x3778 :=
  checked p 0x3776 0x3778 [0xeb, 0x0c]
    jumpForm a.jump (Cert.jump (fun _ ip => .jmp8 0xc (by rw [ip]; decide)) rfl)

private theorem at3778 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3778 0x377b :=
  checked p 0x3778 0x377b [0x45, 0x31, 0xff]
    regLogicForm a.logic (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide))

private theorem at377b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x377b 0x377e :=
  checked p 0x377b 0x377e [0x4c, 0x39, 0xc8]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide))

private theorem at377e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x377e 0x3784 :=
  checked p 0x377e 0x3784 [0x0f, 0x85, 0x25, 0x08, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x825
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3784 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3784 0x3788 :=
  checked p 0x3784 0x3788 [0x48, 0x89, 0x4d, 0x88]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at3788 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3788 0x378c :=
  checked p 0x3788 0x378c [0x4c, 0x89, 0x5d, 0x98]
    movStoreForm a.storeWord (Cert.storeWord 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at378c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x378c 0x3793 :=
  checked p 0x378c 0x3793 [0x48, 0x8d, 0xb5, 0x20, 0xfe, 0xff, 0xff]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 6 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) rfl)

private theorem at3793 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3793 0x3798 :=
  checked p 0x3793 0x3798 [0xbf, 0x01, 0x00, 0x00, 0x00]
    RegMove.form a.move (Cert.move (.mov_r32_imm32 0xbf (by decide) 0x1) rfl)

private theorem from3771 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3771 0x3798 :=
  (((at3771 a p).join (at3774 a p)).join
      ((at3776 a p).join
        ((at3778 a p).join (at377b a p)))).join
    (((at377e a p).join (at3784 a p)).join
      ((at3788 a p).join
        ((at378c a p).join (at3793 a p))))

private theorem at3798 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3798 0x379b :=
  checked p 0x3798 0x379b [0x4d, 0x89, 0xd4]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4d 0xd4 (by decide) (by decide)) rfl)

private theorem at379b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x379b 0x37a0 :=
  checked p 0x379b 0x37a0 [0xe8, 0x5b, 0x0c, 0x00, 0x00]
    callForm a.call (Cert.call 0xc5b rfl (by decide) rfl rfl)

private theorem at37a0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37a0 0x37a2 :=
  checked p 0x37a0 0x37a2 [0xff, 0xc8]
    regAluForm a.arithmetic (Cert.count (.dec_r32 0xc8 (by decide) (by decide)) rfl)

private theorem at37a2 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37a2 0x37a7 :=
  checked p 0x37a2 0x37a7 [0x3d, 0xfe, 0x01, 0x00, 0x00]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_eax_imm32 0x1fe) (by decide))

private theorem at37a7 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37a7 0x37ad :=
  checked p 0x37a7 0x37ad [0x0f, 0x87, 0xf9, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 7 0x7f9
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at37ad (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37ad 0x37b0 :=
  checked p 0x37ad 0x37b0 [0x4c, 0x89, 0xe1]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide)) rfl)

private theorem at37b0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37b0 0x37b6 :=
  checked p 0x37b0 0x37b6 [0x8b, 0x85, 0x20, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at37b6 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37b6 0x37ba :=
  checked p 0x37b6 0x37ba [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at37ba (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37ba 0x37bf :=
  checked p 0x37ba 0x37bf [0x41, 0x83, 0x3c, 0x84, 0x03]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at37bf (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37bf 0x37c5 :=
  checked p 0x37bf 0x37c5 [0x0f, 0x85, 0xe1, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x7e1
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem from3798 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3798 0x37c5 :=
  (((at3798 a p).join (at379b a p)).join
      ((at37a0 a p).join
        ((at37a2 a p).join (at37a7 a p)))).join
    (((at37ad a p).join (at37b0 a p)).join
      ((at37b6 a p).join
        ((at37ba a p).join (at37bf a p))))

private theorem at37c5 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37c5 0x37c9 :=
  checked p 0x37c5 0x37c9 [0x8b, 0x7c, 0x81, 0x0c]
    loadForm a.load (Cert.load (.r32Low 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at37c9 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37c9 0x37d0 :=
  checked p 0x37c9 0x37d0 [0x48, 0x8d, 0x05, 0xa0, 0x3f, 0x9e, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3fa0) (by decide) (by decide) (by decide)) rfl)

private theorem at37d0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37d0 0x37d3 :=
  checked p 0x37d0 0x37d3 [0x48, 0x01, 0xc7]
    regAluForm a.arithmetic (Cert.arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (by decide))

private theorem at37d3 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37d3 0x37da :=
  checked p 0x37d3 0x37da [0x48, 0x8d, 0x35, 0x32, 0x38, 0x02, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 6 (.rip 0x23832) (by decide) (by decide) (by decide)) rfl)

private theorem at37da (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37da 0x37df :=
  checked p 0x37da 0x37df [0xe8, 0x01, 0xc9, 0xff, 0xff]
    callForm a.call (Cert.call 0xffffc901 rfl (by decide) rfl rfl)

private theorem at37df (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37df 0x37e1 :=
  checked p 0x37df 0x37e1 [0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))

private theorem at37e1 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37e1 0x37e7 :=
  checked p 0x37e1 0x37e7 [0x0f, 0x85, 0xbf, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x7bf
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at37e7 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37e7 0x37ea :=
  checked p 0x37e7 0x37ea [0x4c, 0x89, 0xe1]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide)) rfl)

private theorem at37ea (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37ea 0x37f0 :=
  checked p 0x37ea 0x37f0 [0x8b, 0x85, 0x24, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at37f0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37f0 0x37f4 :=
  checked p 0x37f0 0x37f4 [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem from37c5 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37c5 0x37f4 :=
  (((at37c5 a p).join (at37c9 a p)).join
      ((at37d0 a p).join
        ((at37d3 a p).join (at37da a p)))).join
    (((at37df a p).join (at37e1 a p)).join
      ((at37e7 a p).join
        ((at37ea a p).join (at37f0 a p))))

private theorem at37f4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37f4 0x37f9 :=
  checked p 0x37f4 0x37f9 [0x41, 0x83, 0x3c, 0x84, 0x02]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x2)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at37f9 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37f9 0x37ff :=
  checked p 0x37f9 0x37ff [0x0f, 0x85, 0xa7, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x7a7
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at37ff (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37ff 0x3805 :=
  checked p 0x37ff 0x3805 [0x8b, 0x85, 0x28, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe28)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3805 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3805 0x3808 :=
  checked p 0x3805 0x3808 [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem at3808 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3808 0x380a :=
  checked p 0x3808 0x380a [0x74, 0x0e]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0xe
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at380a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x380a 0x380e :=
  checked p 0x380a 0x380e [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at380e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x380e 0x3812 :=
  checked p 0x380e 0x3812 [0x83, 0x3c, 0x81, 0x04]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x4)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3812 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3812 0x3818 :=
  checked p 0x3812 0x3818 [0x0f, 0x85, 0x8e, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x78e
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3818 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3818 0x381e :=
  checked p 0x3818 0x381e [0x8b, 0x85, 0x2c, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe2c)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at381e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x381e 0x3821 :=
  checked p 0x381e 0x3821 [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem from37f4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x37f4 0x3821 :=
  (((at37f4 a p).join (at37f9 a p)).join
      ((at37ff a p).join
        ((at3805 a p).join (at3808 a p)))).join
    (((at380a a p).join (at380e a p)).join
      ((at3812 a p).join
        ((at3818 a p).join (at381e a p))))

private theorem at3821 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3821 0x3823 :=
  checked p 0x3821 0x3823 [0x74, 0x0e]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0xe
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3823 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3823 0x3827 :=
  checked p 0x3823 0x3827 [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at3827 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3827 0x382b :=
  checked p 0x3827 0x382b [0x83, 0x3c, 0x81, 0x04]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x4)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at382b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x382b 0x3831 :=
  checked p 0x382b 0x3831 [0x0f, 0x85, 0x75, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x775
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3831 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3831 0x3837 :=
  checked p 0x3831 0x3837 [0x8b, 0x85, 0x30, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe30)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3837 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3837 0x383a :=
  checked p 0x3837 0x383a [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem at383a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x383a 0x383c :=
  checked p 0x383a 0x383c [0x74, 0x30]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0x30
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at383c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x383c 0x3840 :=
  checked p 0x383c 0x3840 [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at3840 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3840 0x3844 :=
  checked p 0x3840 0x3844 [0x83, 0x3c, 0x81, 0x03]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3844 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3844 0x384a :=
  checked p 0x3844 0x384a [0x0f, 0x85, 0x5c, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x75c
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem from3821 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3821 0x384a :=
  (((at3821 a p).join (at3823 a p)).join
      ((at3827 a p).join
        ((at382b a p).join (at3831 a p)))).join
    (((at3837 a p).join (at383a a p)).join
      ((at383c a p).join
        ((at3840 a p).join (at3844 a p))))

private theorem at384a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x384a 0x384e :=
  checked p 0x384a 0x384e [0x8b, 0x7c, 0x81, 0x0c]
    loadForm a.load (Cert.load (.r32Low 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at384e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x384e 0x3855 :=
  checked p 0x384e 0x3855 [0x48, 0x8d, 0x05, 0x1b, 0x3f, 0x9e, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3f1b) (by decide) (by decide) (by decide)) rfl)

private theorem at3855 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3855 0x3858 :=
  checked p 0x3855 0x3858 [0x48, 0x01, 0xc7]
    regAluForm a.arithmetic (Cert.arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (by decide))

private theorem at3858 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3858 0x385f :=
  checked p 0x3858 0x385f [0x48, 0x8d, 0x35, 0x6c, 0x3c, 0x02, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 6 (.rip 0x23c6c) (by decide) (by decide) (by decide)) rfl)

private theorem at385f (a : Rules) (p : Horizon r k t) : SiteRange r t 0x385f 0x3864 :=
  checked p 0x385f 0x3864 [0xe8, 0x7c, 0xc8, 0xff, 0xff]
    callForm a.call (Cert.call 0xffffc87c rfl (by decide) rfl rfl)

private theorem at3864 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3864 0x3866 :=
  checked p 0x3864 0x3866 [0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))

private theorem at3866 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3866 0x386c :=
  checked p 0x3866 0x386c [0x0f, 0x85, 0x3a, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x73a
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at386c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x386c 0x3872 :=
  checked p 0x386c 0x3872 [0x8b, 0xbd, 0x34, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 7 (.base 5 (.d32 0xfffffe34)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3872 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3872 0x3877 :=
  checked p 0x3872 0x3877 [0xe8, 0x6f, 0x0d, 0x00, 0x00]
    callForm a.call (Cert.call 0xd6f rfl (by decide) rfl rfl)

private theorem at3877 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3877 0x3879 :=
  checked p 0x3877 0x3879 [0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))

private theorem from384a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x384a 0x3879 :=
  (((at384a a p).join (at384e a p)).join
      ((at3855 a p).join
        ((at3858 a p).join (at385f a p)))).join
    (((at3864 a p).join (at3866 a p)).join
      ((at386c a p).join
        ((at3872 a p).join (at3877 a p))))

private theorem at3879 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3879 0x387f :=
  checked p 0x3879 0x387f [0x0f, 0x84, 0x27, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0x727
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at387f (a : Rules) (p : Horizon r k t) : SiteRange r t 0x387f 0x3882 :=
  checked p 0x387f 0x3882 [0x4c, 0x89, 0xe1]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide)) rfl)

private theorem at3882 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3882 0x3888 :=
  checked p 0x3882 0x3888 [0x8b, 0x85, 0x38, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe38)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3888 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3888 0x388b :=
  checked p 0x3888 0x388b [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem at388b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x388b 0x388d :=
  checked p 0x388b 0x388d [0x74, 0x77]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0x77
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at388d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x388d 0x3891 :=
  checked p 0x388d 0x3891 [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at3891 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3891 0x3895 :=
  checked p 0x3891 0x3895 [0x83, 0x3c, 0x81, 0x03]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3895 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3895 0x389b :=
  checked p 0x3895 0x389b [0x0f, 0x85, 0x0b, 0x07, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x70b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at389b (a : Rules) (p : Horizon r k t) : SiteRange r t 0x389b 0x389f :=
  checked p 0x389b 0x389f [0x8b, 0x7c, 0x81, 0x0c]
    loadForm a.load (Cert.load (.r32Low 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at389f (a : Rules) (p : Horizon r k t) : SiteRange r t 0x389f 0x38a6 :=
  checked p 0x389f 0x38a6 [0x48, 0x8d, 0x05, 0xca, 0x3e, 0x9e, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3eca) (by decide) (by decide) (by decide)) rfl)

private theorem from3879 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3879 0x38a6 :=
  (((at3879 a p).join (at387f a p)).join
      ((at3882 a p).join
        ((at3888 a p).join (at388b a p)))).join
    (((at388d a p).join (at3891 a p)).join
      ((at3895 a p).join
        ((at389b a p).join (at389f a p))))

private theorem at38a6 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38a6 0x38aa :=
  checked p 0x38a6 0x38aa [0x80, 0x3c, 0x07, 0x00]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m8_imm8 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at38aa (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38aa 0x38b0 :=
  checked p 0x38aa 0x38b0 [0x0f, 0x84, 0xf6, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0x6f6
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at38b0 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38b0 0x38b7 :=
  checked p 0x38b0 0x38b7 [0x48, 0x8d, 0x05, 0xb9, 0x3e, 0x9e, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3eb9) (by decide) (by decide) (by decide)) rfl)

private theorem at38b7 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38b7 0x38ba :=
  checked p 0x38b7 0x38ba [0x48, 0x01, 0xc7]
    regAluForm a.arithmetic (Cert.arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (by decide))

private theorem at38ba (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38ba 0x38bf :=
  checked p 0x38ba 0x38bf [0xe8, 0x09, 0xc8, 0xff, 0xff]
    callForm a.call (Cert.call 0xffffc809 rfl (by decide) rfl rfl)

private theorem at38bf (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38bf 0x38c5 :=
  checked p 0x38bf 0x38c5 [0x48, 0x3d, 0x00, 0x00, 0x10, 0x00]
    regAluForm a.arithmetic (Cert.arithmetic (.cmp_rax_imm32 0x48 0x100000 (by decide)) (by decide))

private theorem at38c5 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38c5 0x38cb :=
  checked p 0x38c5 0x38cb [0x0f, 0x87, 0xdb, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 7 0x6db
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at38cb (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38cb 0x38ce :=
  checked p 0x38cb 0x38ce [0x4c, 0x89, 0xe1]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide)) rfl)

private theorem at38ce (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38ce 0x38d4 :=
  checked p 0x38ce 0x38d4 [0x8b, 0x85, 0x38, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe38)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at38d4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38d4 0x38d8 :=
  checked p 0x38d4 0x38d8 [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem from38a6 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38a6 0x38d8 :=
  (((at38a6 a p).join (at38aa a p)).join
      ((at38b0 a p).join
        ((at38b7 a p).join (at38ba a p)))).join
    (((at38bf a p).join (at38c5 a p)).join
      ((at38cb a p).join
        ((at38ce a p).join (at38d4 a p))))

private theorem at38d8 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38d8 0x38dd :=
  checked p 0x38d8 0x38dd [0x41, 0x83, 0x3c, 0x84, 0x03]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at38dd (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38dd 0x38e3 :=
  checked p 0x38dd 0x38e3 [0x0f, 0x85, 0xc3, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x6c3
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at38e3 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38e3 0x38e7 :=
  checked p 0x38e3 0x38e7 [0x8b, 0x7c, 0x81, 0x0c]
    loadForm a.load (Cert.load (.r32Low 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at38e7 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38e7 0x38ee :=
  checked p 0x38e7 0x38ee [0x48, 0x8d, 0x05, 0x82, 0x3e, 0x9e, 0x00]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3e82) (by decide) (by decide) (by decide)) rfl)

private theorem at38ee (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38ee 0x38f1 :=
  checked p 0x38ee 0x38f1 [0x48, 0x01, 0xc7]
    regAluForm a.arithmetic (Cert.arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (by decide))

private theorem at38f1 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38f1 0x38f4 :=
  checked p 0x38f1 0x38f4 [0x4c, 0x89, 0xee]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xee (by decide) (by decide)) rfl)

private theorem at38f4 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38f4 0x38f9 :=
  checked p 0x38f4 0x38f9 [0xe8, 0xe7, 0xc7, 0xff, 0xff]
    callForm a.call (Cert.call 0xffffc7e7 rfl (by decide) rfl rfl)

private theorem at38f9 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38f9 0x38fc :=
  checked p 0x38f9 0x38fc [0x4c, 0x89, 0xe1]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide)) rfl)

private theorem at38fc (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38fc 0x38fe :=
  checked p 0x38fc 0x38fe [0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))

private theorem at38fe (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38fe 0x3904 :=
  checked p 0x38fe 0x3904 [0x0f, 0x85, 0xa2, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x6a2
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem from38d8 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x38d8 0x3904 :=
  (((at38d8 a p).join (at38dd a p)).join
      ((at38e3 a p).join
        ((at38e7 a p).join (at38ee a p)))).join
    (((at38f1 a p).join (at38f4 a p)).join
      ((at38f9 a p).join
        ((at38fc a p).join (at38fe a p))))

private theorem at3904 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3904 0x390a :=
  checked p 0x3904 0x390a [0x8b, 0x85, 0x3c, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe3c)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at390a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x390a 0x390d :=
  checked p 0x390a 0x390d [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem at390d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x390d 0x390f :=
  checked p 0x390d 0x390f [0x74, 0x0e]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0xe
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at390f (a : Rules) (p : Horizon r k t) : SiteRange r t 0x390f 0x3913 :=
  checked p 0x390f 0x3913 [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem at3913 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3913 0x3917 :=
  checked p 0x3913 0x3917 [0x83, 0x3c, 0x81, 0x01]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x1)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3917 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3917 0x391d :=
  checked p 0x3917 0x391d [0x0f, 0x85, 0x89, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x689
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at391d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x391d 0x3923 :=
  checked p 0x391d 0x3923 [0x8b, 0x85, 0x40, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe40)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3923 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3923 0x3926 :=
  checked p 0x3923 0x3926 [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem at3926 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3926 0x3928 :=
  checked p 0x3926 0x3928 [0x74, 0x0e]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc8 4 0xe
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3928 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3928 0x392c :=
  checked p 0x3928 0x392c [0x48, 0x8d, 0x04, 0x80]
    RegMove.form a.move (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)

private theorem from3904 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3904 0x392c :=
  (((at3904 a p).join (at390a a p)).join
      ((at390d a p).join
        ((at390f a p).join (at3913 a p)))).join
    (((at3917 a p).join (at391d a p)).join
      ((at3923 a p).join
        ((at3926 a p).join (at3928 a p))))

private theorem at392c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x392c 0x3930 :=
  checked p 0x392c 0x3930 [0x83, 0x3c, 0x81, 0x05]
    ReadAlu.Form a.compare (Cert.compare (fun _ => .cmp_m32_imm8 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x5)
      rfl rfl (fun _ => ⟨rfl, rfl⟩) (by decide))

private theorem at3930 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3930 0x3936 :=
  checked p 0x3930 0x3936 [0x0f, 0x85, 0x70, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 5 0x670
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at3936 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3936 0x393a :=
  checked p 0x3936 0x393a [0x4c, 0x89, 0x75, 0x90]
    movStoreForm a.storeWord (Cert.storeWord 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at393a (a : Rules) (p : Horizon r k t) : SiteRange r t 0x393a 0x3940 :=
  checked p 0x393a 0x3940 [0x8b, 0x85, 0x24, 0xfe, 0xff, 0xff]
    loadForm a.load (Cert.load (.r32Low 0 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at3940 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3940 0x3944 :=
  checked p 0x3940 0x3944 [0x48, 0x89, 0x45, 0xc0]
    movStoreForm a.storeWord (Cert.storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem at3944 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3944 0x3947 :=
  checked p 0x3944 0x3947 [0x48, 0x85, 0xc0]
    regLogicForm a.logic (Cert.logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide))

private theorem at3947 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3947 0x394d :=
  checked p 0x3947 0x394d [0x0f, 0x84, 0x59, 0x06, 0x00, 0x00]
    jumpForm a.jump (Cert.jump (fun _ ip => .jcc32 4 0x659
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at394d (a : Rules) (p : Horizon r k t) : SiteRange r t 0x394d 0x3954 :=
  checked p 0x394d 0x3954 [0x4c, 0x8d, 0xad, 0x20, 0xfe, 0xff, 0xff]
    RegMove.form a.move (Cert.move (.lea_r64 0x4c (by decide) 5 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) rfl)

private theorem at3954 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3954 0x3957 :=
  checked p 0x3954 0x3957 [0x45, 0x31, 0xff]
    regLogicForm a.logic (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide))

private theorem at3957 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3957 0x395c :=
  checked p 0x3957 0x395c [0xba, 0xa8, 0x00, 0x00, 0x00]
    RegMove.form a.move (Cert.move (.mov_r32_imm32 0xba (by decide) 0xa8) rfl)

private theorem from392c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x392c 0x395c :=
  (((at392c a p).join (at3930 a p)).join
      ((at3936 a p).join
        ((at393a a p).join (at3940 a p)))).join
    (((at3944 a p).join (at3947 a p)).join
      ((at394d a p).join
        ((at3954 a p).join (at3957 a p))))

private theorem at395c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x395c 0x395f :=
  checked p 0x395c 0x395f [0x4c, 0x89, 0xef]
    RegMove.form a.move (Cert.move (.mov_r64_r64 0x4c 0xef (by decide) (by decide)) rfl)

private theorem at395f (a : Rules) (p : Horizon r k t) : SiteRange r t 0x395f 0x3961 :=
  checked p 0x395f 0x3961 [0x31, 0xf6]
    regLogicForm a.logic (Cert.logic (fun _ => .xor_r32_r32 0xf6 (by decide)) (by decide))

private theorem at3961 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3961 0x3966 :=
  checked p 0x3961 0x3966 [0xe8, 0x1c, 0xc7, 0xff, 0xff]
    callForm a.call (Cert.call 0xffffc71c rfl (by decide) rfl rfl)

private theorem at3966 (a : Rules) (p : Horizon r k t) : SiteRange r t 0x3966 0x396e :=
  checked p 0x3966 0x396e [0x41, 0xc7, 0x45, 0x04, 0x01, 0x00, 0x00, 0x00]
    storeForm a.store (Cert.store (.mov_m32_imm32_rex 0x41 (by decide) (.base 13 (.d8 0x4)) (by decide) (by decide) (by decide) 0x1) rfl rfl rfl)

private theorem at396e (a : Rules) (p : Horizon r k t) : SiteRange r t 0x396e 0x3970 :=
  checked p 0x396e 0x3970 [0x48, 0x8b, 0x45, 0xc0]
    movLoadForm a.loadWord (Cert.loadWord 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl (by decide))

private theorem from395c (a : Rules) (p : Horizon r k t) : SiteRange r t 0x395c 0x3970 :=
  ((at395c a p).join (at395f a p)).join
    ((at3961 a p).join
      ((at3966 a p).join (at396e a p)))

theorem sitesOfRules (a : Rules) : Sites := by
  intro r k t p _
  exact ((((from3660 a p).join (from3684 a p)).join
        ((from36a7 a p).join (from36d4 a p))).join
      (((from36fb a p).join (from3720 a p)).join
        ((from3750 a p).join
          ((from3771 a p).join (from3798 a p))))).join
    ((((from37c5 a p).join (from37f4 a p)).join
        ((from3821 a p).join
          ((from384a a p).join (from3879 a p)))).join
      (((from38a6 a p).join (from38d8 a p)).join
        ((from3904 a p).join
          ((from392c a p).join (from395c a p)))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3660
