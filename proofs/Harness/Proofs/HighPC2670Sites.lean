import Harness.Proofs.HighPC2670Loop
import Harness.Proofs.HighPC2670Spec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2670
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem step27e0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27e0 0x27e7 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x81, 0xFE, 0x54, 0x02, 0x00, 0x00]) p rules.arithmetic
    (alu (.cmp_r32_imm32_rex 0x41 0xfe 0x254 (by decide) (by decide) (by decide)))
    (Ops.pinned27e0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27e7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27e7 0x27ed :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x82, 0x8A, 0x00, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 2 0x8a
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned27e7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27ed (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27ed 0x27f4 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0x7C, 0x58, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2587c) (by decide) (by decide) (by decide)))
    (Ops.pinned27ed (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27f4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27f4 0x27f9 :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x54, 0x02, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x254))
    (Ops.pinned27f4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27f9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27f9 0x27fc :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE7]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
    (Ops.pinned27f9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27fc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27fc 0x2801 :=
  High.covered (f := callForm) (bytes := [0xE8, 0x9D, 0xD8, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd89d)
    (Ops.pinned27fc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2801 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2801 0x2803 :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned2801 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2803 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2803 0x2805 :=
  High.covered (f := jumpForm) (bytes := [0x75, 0x72]) p rules.branches
    (jump (fun _ ip => .jcc8 5 0x72
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2803 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2805 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2805 0x280d :=
  High.covered (f := RegMove.form) (bytes := [0x49, 0x8D, 0x84, 0x24, 0x54, 0x02, 0x00, 0x00]) p rules.moves
    (move (.lea_r64 0x49 (by decide) 0 (.sib 12 none 0 (.d32 0x254)) (by decide) (by decide) (by decide)))
    (Ops.pinned2805 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step280d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x280d 0x2811 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x7D, 0xC8]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)))
    (Ops.pinned280d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2811 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2811 0x2814 :=
  High.covered (f := movStoreForm) (bytes := [0x48, 0x89, 0x07]) p rules.wordsOut
    (store64 0x48 0 (.base 7 .none))
    (Ops.pinned2811 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2814 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2814 0x281b :=
  High.covered (f := RegMove.form) (bytes := [0x41, 0x8D, 0x86, 0xAC, 0xFD, 0xFF, 0xFF]) p rules.moves
    (move (.lea_r32_rex 0x41 (by decide) 0 (.base 14 (.d32 0xfffffdac)) (by decide) (by decide) (by decide)))
    (Ops.pinned2814 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step281b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x281b 0x281e :=
  High.covered (f := storeForm) (bytes := [0x89, 0x47, 0x08]) p rules.stores
    (store32 (.mov_m32_r32_low 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide)))
    (Ops.pinned281b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step281e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x281e 0x2821 :=
  High.covered (f := regLogicForm) (bytes := [0x45, 0x31, 0xED]) p rules.logical
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
    (Ops.pinned281e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2821 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2821 0x2826 :=
  High.covered (f := RegMove.form) (bytes := [0xBE, 0x00, 0x00, 0x20, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xbe (by decide) 0x200000))
    (Ops.pinned2821 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2826 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2826 0x2828 :=
  High.covered (f := regLogicForm) (bytes := [0x31, 0xD2]) p rules.logical
    (logic (fun _ => .xor_r32_r32 0xd2 (by decide)))
    (Ops.pinned2826 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2828 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2828 0x282d :=
  High.covered (f := callForm) (bytes := [0xE8, 0x2E, 0x02, 0x00, 0x00]) p rules.calls
    (direct 0x22e)
    (Ops.pinned2828 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step282d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x282d 0x282f :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned282d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step282f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x282f 0x2831 :=
  High.covered (f := jumpForm) (bytes := [0x74, 0x49]) p rules.branches
    (jump (fun _ ip => .jcc8 4 0x49
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned282f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2831 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2831 0x2835 :=
  High.covered (f := loadForm) (bytes := [0x44, 0x8B, 0x7D, 0xD0]) p rules.loads
    (load32 (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned2831 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2835 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2835 0x283a :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x00, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x0))
    (Ops.pinned2835 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step283a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x283a 0x283e :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x83, 0xFF, 0x03]) p rules.arithmetic
    (alu (.cmp_r32_imm8_rex 0x41 0xff 0x3 (by decide) (by decide) (by decide)))
    (Ops.pinned283a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step283e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x283e 0x2840 :=
  High.covered (f := jumpForm) (bytes := [0x72, 0x3C]) p rules.branches
    (jump (fun _ ip => .jcc8 2 0x3c
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned283e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2840 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2840 0x2844 :=
  High.covered (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x6D, 0xC8]) p rules.wordsIn
    (load64 0x4c 5 (.base 5 (.d8 0xc8)))
    (Ops.pinned2840 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2844 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2844 0x284b :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0xC1, 0x49, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x249c1) (by decide) (by decide) (by decide)))
    (Ops.pinned2844 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step284b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x284b 0x2850 :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x03, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x3))
    (Ops.pinned284b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2850 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2850 0x2853 :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xEF]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
    (Ops.pinned2850 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2853 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2853 0x2858 :=
  High.covered (f := callForm) (bytes := [0xE8, 0x46, 0xD8, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd846)
    (Ops.pinned2853 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2858 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2858 0x285a :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned2858 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step285a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x285a 0x285c :=
  High.covered (f := jumpForm) (bytes := [0x75, 0x1B]) p rules.branches
    (jump (fun _ ip => .jcc8 5 0x1b
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned285a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step285c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x285c 0x2860 :=
  High.covered (f := regAluForm) (bytes := [0x49, 0x83, 0xC5, 0x03]) p rules.arithmetic
    (alu (.add_r64_imm8 0x49 0xc5 0x3 (by decide) (by decide) (by decide)))
    (Ops.pinned285c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2860 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2860 0x2864 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x83, 0xC7, 0xFD]) p rules.arithmetic
    (alu (.add_r32_imm8_rex 0x41 0xc7 0xfd (by decide) (by decide) (by decide)))
    (Ops.pinned2860 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2864 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2864 0x2867 :=
  High.covered (f := regAluForm) (bytes := [0x45, 0x29, 0xFE]) p rules.arithmetic
    (alu (.sub_r32_r32_rex 0x45 0xfe (by decide) (by decide)))
    (Ops.pinned2864 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2867 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2867 0x286e :=
  High.covered (f := storeForm) (bytes := [0x44, 0x89, 0x35, 0x32, 0x3E, 0x36, 0x00]) p rules.stores
    (store32 (.mov_m32_r32 0x44 (by decide) 6 (.rip 0x363e32) (by decide) (by decide) (by decide)))
    (Ops.pinned2867 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step286e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x286e 0x2875 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x81, 0xFF, 0x48, 0x07, 0x00, 0x00]) p rules.arithmetic
    (alu (.cmp_r32_imm32_rex 0x41 0xff 0x748 (by decide) (by decide) (by decide)))
    (Ops.pinned286e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2875 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2875 0x2877 :=
  High.covered (f := jumpForm) (bytes := [0x73, 0x17]) p rules.branches
    (jump (fun _ ip => .jcc8 3 0x17
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2875 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2877 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2877 0x287a :=
  High.covered (f := regLogicForm) (bytes := [0x45, 0x31, 0xED]) p rules.logical
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
    (Ops.pinned2877 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step287a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x287a 0x287c :=
  High.covered (f := regLogicForm) (bytes := [0x31, 0xD2]) p rules.logical
    (logic (fun _ => .xor_r32_r32 0xd2 (by decide)))
    (Ops.pinned287a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step287c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x287c 0x287f :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE8]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xe8 (by decide) (by decide)))
    (Ops.pinned287c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step287f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x287f 0x2883 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x83, 0xC4, 0x48]) p rules.arithmetic
    (alu (.add_r64_imm8 0x48 0xc4 0x48 (by decide) (by decide) (by decide)))
    (Ops.pinned287f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2883 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2883 0x2884 :=
  High.covered (f := stackForm) (bytes := [0x5B]) p rules.stack
    (pop (fun _ read => .pop 0x5b (by decide) read))
    (Ops.pinned2883 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2884 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2884 0x2886 :=
  High.covered (f := stackForm) (bytes := [0x41, 0x5C]) p rules.stack
    (pop (fun _ read => .popRex 0x41 0x5c (by decide) (by decide) read))
    (Ops.pinned2884 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2886 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2886 0x2888 :=
  High.covered (f := stackForm) (bytes := [0x41, 0x5D]) p rules.stack
    (pop (fun _ read => .popRex 0x41 0x5d (by decide) (by decide) read))
    (Ops.pinned2886 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2888 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2888 0x288a :=
  High.covered (f := stackForm) (bytes := [0x41, 0x5E]) p rules.stack
    (pop (fun _ read => .popRex 0x41 0x5e (by decide) (by decide) read))
    (Ops.pinned2888 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step288a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x288a 0x288c :=
  High.covered (f := stackForm) (bytes := [0x41, 0x5F]) p rules.stack
    (pop (fun _ read => .popRex 0x41 0x5f (by decide) (by decide) read))
    (Ops.pinned288a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step288c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x288c 0x288d :=
  High.covered (f := stackForm) (bytes := [0x5D]) p rules.stack
    (pop (fun _ read => .pop 0x5d (by decide) read))
    (Ops.pinned288c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step288d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x288d 0x288e :=
  High.covered (f := retForm) (bytes := [0xC3]) p rules.returns
    back
    (Ops.pinned288d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step288e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x288e 0x2895 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0x3B, 0x5A, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x25a3b) (by decide) (by decide) (by decide)))
    (Ops.pinned288e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2895 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2895 0x289a :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x48, 0x07, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x748))
    (Ops.pinned2895 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step289a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x289a 0x289d :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xEF]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
    (Ops.pinned289a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step289d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x289d 0x28a2 :=
  High.covered (f := callForm) (bytes := [0xE8, 0xFC, 0xD7, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd7fc)
    (Ops.pinned289d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28a2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28a2 0x28a5 :=
  High.covered (f := regLogicForm) (bytes := [0x45, 0x31, 0xED]) p rules.logical
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
    (Ops.pinned28a2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28a5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28a5 0x28a7 :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned28a5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28a7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28a7 0x28a9 :=
  High.covered (f := jumpForm) (bytes := [0x75, 0xD1]) p rules.branches
    (jump (fun _ ip => .jcc8 5 0xd1
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned28a7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28a9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28a9 0x28ae :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x00, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x0))
    (Ops.pinned28a9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28ae (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28ae 0x28b5 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x81, 0xFF, 0x48, 0x07, 0x00, 0x00]) p rules.arithmetic
    (alu (.cmp_r32_imm32_rex 0x41 0xff 0x748 (by decide) (by decide) (by decide)))
    (Ops.pinned28ae (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28b5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28b5 0x28b7 :=
  High.covered (f := jumpForm) (bytes := [0x75, 0xC5]) p rules.branches
    (jump (fun _ ip => .jcc8 5 0xc5
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned28b5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28b7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28b7 0x28bd :=
  High.covered (f := loadForm) (bytes := [0x8B, 0x05, 0x73, 0x3E, 0x46, 0x00]) p rules.loads
    (load32 (.r32Low 0 (.rip 0x463e73) (by decide) (by decide) (by decide)))
    (Ops.pinned28b7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28bd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28bd 0x28bf :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xDB]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xdb (by decide)))
    (Ops.pinned28bd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28bf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28bf 0x28c1 :=
  High.covered (f := jumpForm) (bytes := [0x75, 0x38]) p rules.branches
    (jump (fun _ ip => .jcc8 5 0x38
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned28bf (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28c1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28c1 0x28c8 :=
  High.covered (f := loadForm) (bytes := [0x44, 0x8B, 0x35, 0xD8, 0x3D, 0x36, 0x00]) p rules.loads
    (load32 (.r32Rex 0x44 (by decide) 6 (.rip 0x363dd8) (by decide) (by decide) (by decide)))
    (Ops.pinned28c1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28c8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28c8 0x28cd :=
  High.covered (f := RegMove.form) (bytes := [0xB9, 0x00, 0x00, 0x40, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xb9 (by decide) 0x400000))
    (Ops.pinned28c8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28cd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28cd 0x28d0 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x29, 0xC1]) p rules.arithmetic
    (alu (.sub_r64_r64 0x48 0xc1 (by decide) (by decide)))
    (Ops.pinned28cd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28d0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28d0 0x28d3 :=
  High.covered (f := regAluForm) (bytes := [0x4C, 0x39, 0xF1]) p rules.arithmetic
    (alu (.cmp_r64_r64 0x4c 0xf1 (by decide) (by decide)))
    (Ops.pinned28d0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28d3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28d3 0x28d5 :=
  High.covered (f := jumpForm) (bytes := [0x72, 0xA2]) p rules.branches
    (jump (fun _ ip => .jcc8 2 0xa2
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned28d3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28d5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28d5 0x28dc :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x3D, 0x64, 0x3E, 0x46, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 7 (.rip 0x463e64) (by decide) (by decide) (by decide)))
    (Ops.pinned28d5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28dc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28dc 0x28df :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x01, 0xC7]) p rules.arithmetic
    (alu (.add_r64_r64 0x48 0xc7 (by decide) (by decide)))
    (Ops.pinned28dc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28df (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28df 0x28e2 :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE6]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xe6 (by decide) (by decide)))
    (Ops.pinned28df (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28e2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28e2 0x28e5 :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xF2]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xf2 (by decide) (by decide)))
    (Ops.pinned28e2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28e5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28e5 0x28ea :=
  High.covered (f := callForm) (bytes := [0xE8, 0x35, 0xD7, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd735)
    (Ops.pinned28e5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28ea (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28ea 0x28f0 :=
  High.covered (f := loadForm) (bytes := [0x8B, 0x05, 0x40, 0x3E, 0x46, 0x00]) p rules.loads
    (load32 (.r32Low 0 (.rip 0x463e40) (by decide) (by decide) (by decide)))
    (Ops.pinned28ea (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28f0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28f0 0x28f3 :=
  High.covered (f := regAluForm) (bytes := [0x44, 0x01, 0xF0]) p rules.arithmetic
    (alu (.add_r32_r32_rex 0x44 0xf0 (by decide) (by decide)))
    (Ops.pinned28f0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28f3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28f3 0x28f9 :=
  High.covered (f := storeForm) (bytes := [0x89, 0x05, 0x37, 0x3E, 0x46, 0x00]) p rules.stores
    (store32 (.mov_m32_r32_low 0 (.rip 0x463e37) (by decide) (by decide) (by decide)))
    (Ops.pinned28f3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28f9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28f9 0x28fb :=
  High.covered (f := RegMove.form) (bytes := [0x89, 0xC0]) p rules.moves
    (move (.mov_r32_r32 0xc0 (by decide)))
    (Ops.pinned28f9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step28fb (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x28fb 0x2901 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x05, 0xA7, 0x07, 0xC0, 0xFF]) p rules.arithmetic
    (alu (.add_rax_imm32 0x48 0xffc007a7 (by decide)))
    (Ops.pinned28fb (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2901 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2901 0x2907 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x3D, 0xA8, 0x07, 0x00, 0x00]) p rules.arithmetic
    (alu (.cmp_rax_imm32 0x48 0x7a8 (by decide)))
    (Ops.pinned2901 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2907 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2907 0x290d :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x82, 0x6A, 0xFF, 0xFF, 0xFF]) p rules.branches
    (jump (fun _ ip => .jcc32 2 0xffffff6a
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2907 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step290d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x290d 0x2913 :=
  High.covered (f := loadForm) (bytes := [0x8B, 0x15, 0x8D, 0x3D, 0x36, 0x00]) p rules.loads
    (load32 (.r32Low 2 (.rip 0x363d8d) (by decide) (by decide) (by decide)))
    (Ops.pinned290d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2913 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2913 0x291a :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x3D, 0x86, 0x3D, 0x16, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 7 (.rip 0x163d86) (by decide) (by decide) (by decide)))
    (Ops.pinned2913 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step291a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x291a 0x291d :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE6]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xe6 (by decide) (by decide)))
    (Ops.pinned291a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step291d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x291d 0x2920 :=
  High.covered (f := callForm) (bytes := [0xE8, 0xFD, 0xD6, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd6fd)
    (Ops.pinned291d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

theorem tailRange (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27e0 0x2920 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step27e0 p rules)
              (step27e7 p rules))
            (SiteRange.join
              (step27ed p rules)
              (SiteRange.join
                (step27f4 p rules)
                (step27f9 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step27fc p rules)
              (step2801 p rules))
            (SiteRange.join
              (step2803 p rules)
              (SiteRange.join
                (step2805 p rules)
                (step280d p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step2811 p rules)
              (step2814 p rules))
            (SiteRange.join
              (step281b p rules)
              (SiteRange.join
                (step281e p rules)
                (step2821 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step2826 p rules)
              (step2828 p rules))
            (SiteRange.join
              (step282d p rules)
              (SiteRange.join
                (step282f p rules)
                (step2831 p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step2835 p rules)
              (step283a p rules))
            (SiteRange.join
              (step283e p rules)
              (SiteRange.join
                (step2840 p rules)
                (step2844 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step284b p rules)
              (step2850 p rules))
            (SiteRange.join
              (step2853 p rules)
              (SiteRange.join
                (step2858 p rules)
                (step285a p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step285c p rules)
              (step2860 p rules))
            (SiteRange.join
              (step2864 p rules)
              (SiteRange.join
                (step2867 p rules)
                (step286e p rules))))
          (SiteRange.join
            (SiteRange.join
              (step2875 p rules)
              (step2877 p rules))
            (SiteRange.join
              (step287a p rules)
              (SiteRange.join
                (step287c p rules)
                (step287f p rules)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step2883 p rules)
              (step2884 p rules))
            (SiteRange.join
              (step2886 p rules)
              (SiteRange.join
                (step2888 p rules)
                (step288a p rules))))
          (SiteRange.join
            (SiteRange.join
              (step288c p rules)
              (step288d p rules))
            (SiteRange.join
              (step288e p rules)
              (SiteRange.join
                (step2895 p rules)
                (step289a p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step289d p rules)
              (step28a2 p rules))
            (SiteRange.join
              (step28a5 p rules)
              (SiteRange.join
                (step28a7 p rules)
                (step28a9 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step28ae p rules)
              (step28b5 p rules))
            (SiteRange.join
              (step28b7 p rules)
              (SiteRange.join
                (step28bd p rules)
                (step28bf p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step28c1 p rules)
              (step28c8 p rules))
            (SiteRange.join
              (step28cd p rules)
              (SiteRange.join
                (step28d0 p rules)
                (step28d3 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step28d5 p rules)
              (step28dc p rules))
            (SiteRange.join
              (step28df p rules)
              (SiteRange.join
                (step28e2 p rules)
                (step28e5 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step28ea p rules)
              (step28f0 p rules))
            (SiteRange.join
              (step28f3 p rules)
              (SiteRange.join
                (step28f9 p rules)
                (step28fb p rules))))
          (SiteRange.join
            (SiteRange.join
              (step2901 p rules)
              (SiteRange.join
                (step2907 p rules)
                (step290d p rules)))
            (SiteRange.join
              (step2913 p rules)
              (SiteRange.join
                (step291a p rules)
                (step291d p rules))))))))

theorem sitesOfTransport
    (moves : RegMove.Replay)
    (arithmetic : RegAluTransport)
    (logical : RegLogicTransport)
    (branches : JumpTransport)
    (calls : SlotTransportFor callForm)
    (stack : StackTransport)
    (returns : RetTransport)
    (wordsIn : MovLoadTransport)
    (wordsOut : MovStoreTransport)
    (loads : LoadTransport)
    (stores : StoreTransport)
    (extended : ExtendTransport)
    (updates : WriteAlu32Transport) : Sites := by
  intro r k t p _
  have rules : Rules := ⟨moves, arithmetic, logical, branches, calls, stack, returns,
    wordsIn, wordsOut, loads, stores, extended, updates⟩
  exact (loopRange p rules).join (tailRange p rules)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2670
