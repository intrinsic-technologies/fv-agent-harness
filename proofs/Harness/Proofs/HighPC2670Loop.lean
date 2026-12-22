import Harness.Proofs.HighPC2670Forms
import Harness.Proofs.ServiceElfOpsHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2670
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  moves : RegMove.Replay
  arithmetic : RegAluTransport
  logical : RegLogicTransport
  branches : JumpTransport
  calls : SlotTransportFor callForm
  stack : StackTransport
  returns : RetTransport
  wordsIn : MovLoadTransport
  wordsOut : MovStoreTransport
  loads : LoadTransport
  stores : StoreTransport
  extended : ExtendTransport
  updates : WriteAlu32Transport

variable {r : KernelRun} {k t : Nat}

private theorem step2672 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2672 0x2676 :=
  High.covered (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x65, 0xC8]) p rules.wordsIn
    (load64 0x4c 4 (.base 5 (.d8 0xc8)))
    (Ops.pinned2672 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2676 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2676 0x267b :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x1))
    (Ops.pinned2676 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step267b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x267b 0x267e :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE7]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
    (Ops.pinned267b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step267e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x267e 0x2685 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0xAB, 0x49, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x249ab) (by decide) (by decide) (by decide)))
    (Ops.pinned267e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2685 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2685 0x268a :=
  High.covered (f := callForm) (bytes := [0xE8, 0x14, 0xDA, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffda14)
    (Ops.pinned2685 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step268a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x268a 0x268c :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned268a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step268c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x268c 0x2692 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x85, 0xE5, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 5 0x1e5
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned268c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2692 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2692 0x2696 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x83, 0xFF, 0x2B]) p rules.arithmetic
    (alu (.cmp_r32_imm8_rex 0x41 0xff 0x2b (by decide) (by decide) (by decide)))
    (Ops.pinned2692 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2696 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2696 0x269c :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x82, 0xDB, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 2 0x1db
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2696 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step269c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x269c 0x26a1 :=
  High.covered (f := RegMove.form) (bytes := [0x49, 0x8D, 0x7C, 0x24, 0x01]) p rules.moves
    (move (.lea_r64 0x49 (by decide) 7 (.sib 12 none 0 (.d8 0x1)) (by decide) (by decide) (by decide)))
    (Ops.pinned269c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26a1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26a1 0x26a6 :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x2A, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x2a))
    (Ops.pinned26a1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26a6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26a6 0x26aa :=
  High.covered (f := movStoreForm) (bytes := [0x48, 0x89, 0x7D, 0xC0]) p rules.wordsOut
    (store64 0x48 7 (.base 5 (.d8 0xc0)))
    (Ops.pinned26a6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26aa (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26aa 0x26b1 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0xB8, 0x4F, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x24fb8) (by decide) (by decide) (by decide)))
    (Ops.pinned26aa (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26b1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26b1 0x26b6 :=
  High.covered (f := callForm) (bytes := [0xE8, 0xE8, 0xD9, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd9e8)
    (Ops.pinned26b1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26b6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26b6 0x26b8 :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned26b6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26b8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26b8 0x26be :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x85, 0xB9, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 5 0x1b9
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned26b8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26be (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26be 0x26c2 :=
  High.covered (f := regAluForm) (bytes := [0x49, 0x83, 0xC4, 0x2B]) p rules.arithmetic
    (alu (.add_r64_imm8 0x49 0xc4 0x2b (by decide) (by decide) (by decide)))
    (Ops.pinned26be (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26c2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26c2 0x26c6 :=
  High.covered (f := movStoreForm) (bytes := [0x4C, 0x89, 0x65, 0xC8]) p rules.wordsOut
    (store64 0x4c 4 (.base 5 (.d8 0xc8)))
    (Ops.pinned26c2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26c6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26c6 0x26ca :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x83, 0xC7, 0xD5]) p rules.arithmetic
    (alu (.add_r32_imm8_rex 0x41 0xc7 0xd5 (by decide) (by decide) (by decide)))
    (Ops.pinned26c6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26ca (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26ca 0x26ce :=
  High.covered (f := storeForm) (bytes := [0x44, 0x89, 0x7D, 0xD0]) p rules.stores
    (store32 (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned26ca (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26ce (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26ce 0x26d2 :=
  High.covered (f := movLoadForm) (bytes := [0x48, 0x8B, 0x45, 0x98]) p rules.wordsIn
    (load64 0x48 0 (.base 5 (.d8 0x98)))
    (Ops.pinned26ce (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26d2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26d2 0x26d5 :=
  High.covered (f := extendForm) (bytes := [0x0F, 0xB6, 0x10]) p rules.extended
    (extend8 2 (.base 0 .none))
    (Ops.pinned26d2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26d5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26d5 0x26d9 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x7D, 0xC8]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)))
    (Ops.pinned26d5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26d9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26d9 0x26dd :=
  High.covered (f := movLoadForm) (bytes := [0x48, 0x8B, 0x75, 0xA0]) p rules.wordsIn
    (load64 0x48 6 (.base 5 (.d8 0xa0)))
    (Ops.pinned26d9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26dd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26dd 0x26e2 :=
  High.covered (f := callForm) (bytes := [0xE8, 0x78, 0x08, 0x00, 0x00]) p rules.calls
    (direct 0x878)
    (Ops.pinned26dd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26e2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26e2 0x26e4 :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned26e2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26e4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26e4 0x26ea :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x84, 0x8D, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 4 0x18d
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned26e4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26ea (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26ea 0x26ee :=
  High.covered (f := loadForm) (bytes := [0x44, 0x8B, 0x7D, 0xD0]) p rules.loads
    (load32 (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned26ea (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26ee (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26ee 0x26f2 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x83, 0xFF, 0x0A]) p rules.arithmetic
    (alu (.cmp_r32_imm8_rex 0x41 0xff 0xa (by decide) (by decide) (by decide)))
    (Ops.pinned26ee (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26f2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26f2 0x26f8 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x82, 0x7F, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 2 0x17f
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned26f2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26f8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26f8 0x26fc :=
  High.covered (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x65, 0xC8]) p rules.wordsIn
    (load64 0x4c 4 (.base 5 (.d8 0xc8)))
    (Ops.pinned26f8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step26fc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x26fc 0x2701 :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x0A, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0xa))
    (Ops.pinned26fc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2701 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2701 0x2704 :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE7]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
    (Ops.pinned2701 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2704 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2704 0x270b :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0x09, 0x4C, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x24c09) (by decide) (by decide) (by decide)))
    (Ops.pinned2704 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step270b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x270b 0x2710 :=
  High.covered (f := callForm) (bytes := [0xE8, 0x8E, 0xD9, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd98e)
    (Ops.pinned270b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2710 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2710 0x2712 :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned2710 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2712 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2712 0x2718 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x85, 0x5F, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 5 0x15f
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2712 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2718 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2718 0x271c :=
  High.covered (f := regAluForm) (bytes := [0x49, 0x83, 0xC4, 0x0A]) p rules.arithmetic
    (alu (.add_r64_imm8 0x49 0xc4 0xa (by decide) (by decide) (by decide)))
    (Ops.pinned2718 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step271c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x271c 0x2720 :=
  High.covered (f := movStoreForm) (bytes := [0x4C, 0x89, 0x65, 0xC8]) p rules.wordsOut
    (store64 0x4c 4 (.base 5 (.d8 0xc8)))
    (Ops.pinned271c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2720 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2720 0x2724 :=
  High.covered (f := regAluForm) (bytes := [0x41, 0x83, 0xC7, 0xF6]) p rules.arithmetic
    (alu (.add_r32_imm8_rex 0x41 0xc7 0xf6 (by decide) (by decide) (by decide)))
    (Ops.pinned2720 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2724 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2724 0x2728 :=
  High.covered (f := storeForm) (bytes := [0x44, 0x89, 0x7D, 0xD0]) p rules.stores
    (store32 (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned2724 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2728 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2728 0x272c :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x7D, 0xC8]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)))
    (Ops.pinned2728 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step272c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x272c 0x2731 :=
  High.covered (f := RegMove.form) (bytes := [0xBE, 0x00, 0x40, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xbe (by decide) 0x4000))
    (Ops.pinned272c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2731 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2731 0x2736 :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x1))
    (Ops.pinned2731 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2736 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2736 0x273b :=
  High.covered (f := callForm) (bytes := [0xE8, 0x20, 0x03, 0x00, 0x00]) p rules.calls
    (direct 0x320)
    (Ops.pinned2736 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step273b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x273b 0x273d :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned273b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step273d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x273d 0x2743 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x84, 0x34, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 4 0x134
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned273d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2743 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2743 0x2747 :=
  High.covered (f := loadForm) (bytes := [0x44, 0x8B, 0x7D, 0xD0]) p rules.loads
    (load32 (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned2743 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2747 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2747 0x274a :=
  High.covered (f := regLogicForm) (bytes := [0x45, 0x85, 0xFF]) p rules.logical
    (logic (fun _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)))
    (Ops.pinned2747 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step274a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x274a 0x2750 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x84, 0x27, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 4 0x127
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned274a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2750 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2750 0x2754 :=
  High.covered (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x6D, 0xC8]) p rules.wordsIn
    (load64 0x4c 5 (.base 5 (.d8 0xc8)))
    (Ops.pinned2750 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2754 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2754 0x2759 :=
  High.covered (f := RegMove.form) (bytes := [0xBA, 0x01, 0x00, 0x00, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xba (by decide) 0x1))
    (Ops.pinned2754 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2759 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2759 0x275c :=
  High.covered (f := RegMove.form) (bytes := [0x4C, 0x89, 0xEF]) p rules.moves
    (move (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
    (Ops.pinned2759 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step275c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x275c 0x2763 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x35, 0xCD, 0x48, 0x02, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x248cd) (by decide) (by decide) (by decide)))
    (Ops.pinned275c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2763 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2763 0x2768 :=
  High.covered (f := callForm) (bytes := [0xE8, 0x36, 0xD9, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd936)
    (Ops.pinned2763 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2768 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2768 0x276a :=
  High.covered (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logical
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned2768 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step276a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x276a 0x2770 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x85, 0x07, 0x01, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 5 0x107
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned276a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2770 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2770 0x2773 :=
  High.covered (f := regAluForm) (bytes := [0x49, 0xFF, 0xC5]) p rules.arithmetic
    (incDec (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)))
    (Ops.pinned2770 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2773 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2773 0x2777 :=
  High.covered (f := movStoreForm) (bytes := [0x4C, 0x89, 0x6D, 0xC8]) p rules.wordsOut
    (store64 0x4c 5 (.base 5 (.d8 0xc8)))
    (Ops.pinned2773 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2777 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2777 0x277a :=
  High.covered (f := regAluForm) (bytes := [0x41, 0xFF, 0xCF]) p rules.arithmetic
    (incDec (.dec_r32_rex 0x41 0xcf (by decide) (by decide) (by decide)))
    (Ops.pinned2777 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step277a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x277a 0x277e :=
  High.covered (f := storeForm) (bytes := [0x44, 0x89, 0x7D, 0xD0]) p rules.stores
    (store32 (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned277a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step277e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x277e 0x2781 :=
  High.covered (f := RegMove.form) (bytes := [0x4D, 0x89, 0xEC]) p rules.moves
    (move (.mov_r64_r64 0x4d 0xec (by decide) (by decide)))
    (Ops.pinned277e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2781 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2781 0x2785 :=
  High.covered (f := movLoadForm) (bytes := [0x48, 0x8B, 0x75, 0xC0]) p rules.wordsIn
    (load64 0x48 6 (.base 5 (.d8 0xc0)))
    (Ops.pinned2781 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2785 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2785 0x2788 :=
  High.covered (f := regAluForm) (bytes := [0x49, 0x29, 0xF4]) p rules.arithmetic
    (alu (.sub_r64_r64 0x49 0xf4 (by decide) (by decide)))
    (Ops.pinned2785 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2788 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2788 0x278b :=
  High.covered (f := RegMove.form) (bytes := [0x44, 0x89, 0xE2]) p rules.moves
    (move (.mov_r32_r32_rex 0x44 0xe2 (by decide) (by decide)))
    (Ops.pinned2788 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step278b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x278b 0x2791 :=
  High.covered (f := loadForm) (bytes := [0x8B, 0x3D, 0x9F, 0x3F, 0x46, 0x00]) p rules.loads
    (load32 (.r32Low 7 (.rip 0x463f9f) (by decide) (by decide) (by decide)))
    (Ops.pinned278b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2791 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2791 0x2796 :=
  High.covered (f := RegMove.form) (bytes := [0xB8, 0x00, 0x00, 0x40, 0x00]) p rules.moves
    (move (.mov_r32_imm32 0xb8 (by decide) 0x400000))
    (Ops.pinned2791 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2796 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2796 0x2799 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x29, 0xF8]) p rules.arithmetic
    (alu (.sub_r64_r64 0x48 0xf8 (by decide) (by decide)))
    (Ops.pinned2796 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step2799 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2799 0x279c :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x39, 0xD0]) p rules.arithmetic
    (alu (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide)))
    (Ops.pinned2799 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step279c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x279c 0x27a2 :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x82, 0xD5, 0x00, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jcc32 2 0xd5
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned279c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27a2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27a2 0x27a9 :=
  High.covered (f := RegMove.form) (bytes := [0x48, 0x8D, 0x05, 0x97, 0x3F, 0x46, 0x00]) p rules.moves
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x463f97) (by decide) (by decide) (by decide)))
    (Ops.pinned27a2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27a9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27a9 0x27ac :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x01, 0xC7]) p rules.arithmetic
    (alu (.add_r64_r64 0x48 0xc7 (by decide) (by decide)))
    (Ops.pinned27a9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27ac (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27ac 0x27b1 :=
  High.covered (f := callForm) (bytes := [0xE8, 0x6E, 0xD8, 0xFF, 0xFF]) p rules.calls
    (direct 0xffffd86e)
    (Ops.pinned27ac (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27b1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27b1 0x27b8 :=
  High.covered (f := writeAlu32Form) (bytes := [0x44, 0x01, 0x25, 0x78, 0x3F, 0x46, 0x00]) p rules.updates
    addUsed
    (Ops.pinned27b1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27b8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27b8 0x27bc :=
  High.covered (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x65, 0xA8]) p rules.wordsIn
    (load64 0x4c 4 (.base 5 (.d8 0xa8)))
    (Ops.pinned27b8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27bc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27bc 0x27c0 :=
  High.covered (f := movLoadForm) (bytes := [0x48, 0x8B, 0x55, 0xB0]) p rules.wordsIn
    (load64 0x48 2 (.base 5 (.d8 0xb0)))
    (Ops.pinned27bc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27c0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27c0 0x27c3 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0xFF, 0xC2]) p rules.arithmetic
    (incDec (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)))
    (Ops.pinned27c0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27c3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27c3 0x27ca :=
  High.covered (f := extendForm) (bytes := [0x0F, 0xB6, 0x05, 0xE6, 0x3E, 0x36, 0x00]) p rules.extended
    (extend8 0 (.rip 0x363ee6))
    (Ops.pinned27c3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27ca (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27ca 0x27ce :=
  High.covered (f := movLoadForm) (bytes := [0x48, 0x8B, 0x4D, 0xB8]) p rules.wordsIn
    (load64 0x48 1 (.base 5 (.d8 0xb8)))
    (Ops.pinned27ca (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27ce (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27ce 0x27d2 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x83, 0xC1, 0x10]) p rules.arithmetic
    (alu (.add_r64_imm8 0x48 0xc1 0x10 (by decide) (by decide) (by decide)))
    (Ops.pinned27ce (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27d2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27d2 0x27d5 :=
  High.covered (f := regAluForm) (bytes := [0x48, 0x39, 0xC2]) p rules.arithmetic
    (alu (.cmp_r64_r64 0x48 0xc2 (by decide) (by decide)))
    (Ops.pinned27d2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27d5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27d5 0x27db :=
  High.covered (f := jumpForm) (bytes := [0x0F, 0x82, 0x87, 0xFC, 0xFF, 0xFF]) p rules.branches
    (jump (fun _ ip => .jcc32 2 0xfffffc87
      (by intro f h; cases f <;> revert h <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned27d5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

private theorem step27db (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x27db 0x27e0 :=
  High.covered (f := jumpForm) (bytes := [0xE9, 0x84, 0x00, 0x00, 0x00]) p rules.branches
    (jump (fun _ ip => .jmp32 0x84 (by rw [ip]; decide)))
    (Ops.pinned27db (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)

theorem loopRange (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x2670 0x27e0 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (SiteRange.empty (a := 0x2670) (b := 0x2672) (by decide +kernel))
              (step2672 p rules))
            (SiteRange.join
              (step2676 p rules)
              (SiteRange.join
                (step267b p rules)
                (step267e p rules))))
          (SiteRange.join
            (SiteRange.join
              (step2685 p rules)
              (step268a p rules))
            (SiteRange.join
              (step268c p rules)
              (SiteRange.join
                (step2692 p rules)
                (step2696 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step269c p rules)
              (step26a1 p rules))
            (SiteRange.join
              (step26a6 p rules)
              (SiteRange.join
                (step26aa p rules)
                (step26b1 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step26b6 p rules)
              (SiteRange.join
                (step26b8 p rules)
                (step26be p rules)))
            (SiteRange.join
              (step26c2 p rules)
              (SiteRange.join
                (step26c6 p rules)
                (step26ca p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step26ce p rules)
              (step26d2 p rules))
            (SiteRange.join
              (step26d5 p rules)
              (SiteRange.join
                (step26d9 p rules)
                (step26dd p rules))))
          (SiteRange.join
            (SiteRange.join
              (step26e2 p rules)
              (step26e4 p rules))
            (SiteRange.join
              (step26ea p rules)
              (SiteRange.join
                (step26ee p rules)
                (step26f2 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step26f8 p rules)
              (step26fc p rules))
            (SiteRange.join
              (step2701 p rules)
              (SiteRange.join
                (step2704 p rules)
                (step270b p rules))))
          (SiteRange.join
            (SiteRange.join
              (step2710 p rules)
              (SiteRange.join
                (step2712 p rules)
                (step2718 p rules)))
            (SiteRange.join
              (step271c p rules)
              (SiteRange.join
                (step2720 p rules)
                (step2724 p rules)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step2728 p rules)
              (step272c p rules))
            (SiteRange.join
              (step2731 p rules)
              (SiteRange.join
                (step2736 p rules)
                (step273b p rules))))
          (SiteRange.join
            (SiteRange.join
              (step273d p rules)
              (step2743 p rules))
            (SiteRange.join
              (step2747 p rules)
              (SiteRange.join
                (step274a p rules)
                (step2750 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step2754 p rules)
              (step2759 p rules))
            (SiteRange.join
              (step275c p rules)
              (SiteRange.join
                (step2763 p rules)
                (step2768 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step276a p rules)
              (SiteRange.join
                (step2770 p rules)
                (step2773 p rules)))
            (SiteRange.join
              (step2777 p rules)
              (SiteRange.join
                (step277a p rules)
                (step277e p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step2781 p rules)
              (step2785 p rules))
            (SiteRange.join
              (step2788 p rules)
              (SiteRange.join
                (step278b p rules)
                (step2791 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step2796 p rules)
              (step2799 p rules))
            (SiteRange.join
              (step279c p rules)
              (SiteRange.join
                (step27a2 p rules)
                (step27a9 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (step27ac p rules)
              (step27b1 p rules))
            (SiteRange.join
              (step27b8 p rules)
              (SiteRange.join
                (step27bc p rules)
                (step27c0 p rules))))
          (SiteRange.join
            (SiteRange.join
              (step27c3 p rules)
              (SiteRange.join
                (step27ca p rules)
                (step27ce p rules)))
            (SiteRange.join
              (step27d2 p rules)
              (SiteRange.join
                (step27d5 p rules)
                (step27db p rules))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2670
