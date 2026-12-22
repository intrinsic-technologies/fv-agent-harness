import Harness.Proofs.HighPC2bcaForms
import Harness.Proofs.HighPC2bcaRange
import Harness.Proofs.ServiceElfOpsHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2bca
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem extend2c93 :
    High.Supports extendForm 0x2c93 [0x42, 0x0F, 0xB6, 0x04, 0x20] := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v : OperandBytes s ((AddrMode.sib 0 (some 12) 0 .none).addr s (offsetBy (pcAt 0x2c93) 5)) 1 := m
  exact ⟨knownAt (pcAt 0x2c93), ⟨fun _ h => h, 0, .sib 0 (some 12) 0 .none, 1,
    by decide, .rex 0xb6 1 (by decide) 0x42 (by decide) rfl rfl,
    by rw [ip]; exact v.span⟩, (FlagSet.empty _).project (by decide)⟩

private theorem cmp2d19 :
    High.Supports ReadAlu.Form 0x2d19 [0x45, 0x38, 0x44, 0x24, 0xFF] := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v : OperandBytes s ((AddrMode.sib 12 none 0 (.d8 0xff)).addr s (offsetBy (pcAt 0x2d19) 5)) 1 := m
  refine ⟨(liveOut 0x2d19).getLsbD, ⟨_, _, _, _,
    .cmp_m8_r8_rex 0x45 (by decide) 0 (.sib 12 none 0 (.d8 0xff)) (by decide) rfl rfl,
    ⟨rfl, by rw [ip]; exact v.perms.1⟩, ?_⟩, fun _ h => h⟩
  refine FlagSet.project (i := 0x2d19) (m := 64) ?_ (by decide)
  exact FlagSet.zf rfl

private theorem inc2df4 :
    High.Supports writeAlu32Form 0x2df4 [0xFF, 0x45, 0xD4] := by
  intro s _ ip m
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have v : OperandBytes s ((AddrMode.base 5 (.d8 0xd4)).addr s (offsetBy (pcAt 0x2df4) 3)) 4 := m
  exact ⟨writeAluAfter .inc (knownAt (pcAt 0x2df4)),
    ⟨.inc, none, .base 5 (.d8 0xd4), by decide, by decide, rfl, rfl, rfl,
      ⟨rfl, by rw [ip]; exact v.perms.2, by rw [ip]; exact v.perms.2.mem⟩, fun _ h => h⟩,
    (FlagSet.empty _).project (by decide)⟩

private theorem exec2bc7 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bc7 :=
  High.executes (i := 0x2bc7) (f := stackForm) (bytes := [0x55]) p rules.stack
    (Cert.push fun _ w => .push 0x55 (by decide) w)
    (Ops.pinned2bc7 (σ := Slot.Mem) (by decide))

private theorem exec2bc8 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bc8 :=
  High.executes (i := 0x2bc8) (f := RegMove.form) (bytes := [0x48, 0x89, 0xE5]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
    (Ops.pinned2bc8 (σ := Slot.Mem) (by decide))

private theorem exec2bcb (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bcb :=
  High.executes (i := 0x2bcb) (f := stackForm) (bytes := [0x41, 0x57]) p rules.stack
    (Cert.push fun _ w => .pushRex 0x41 0x57 (by decide) (by decide) w)
    (Ops.pinned2bcb (σ := Slot.Mem) (by decide))

private theorem exec2bcd (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bcd :=
  High.executes (i := 0x2bcd) (f := stackForm) (bytes := [0x41, 0x56]) p rules.stack
    (Cert.push fun _ w => .pushRex 0x41 0x56 (by decide) (by decide) w)
    (Ops.pinned2bcd (σ := Slot.Mem) (by decide))

private theorem exec2bcf (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bcf :=
  High.executes (i := 0x2bcf) (f := stackForm) (bytes := [0x41, 0x55]) p rules.stack
    (Cert.push fun _ w => .pushRex 0x41 0x55 (by decide) (by decide) w)
    (Ops.pinned2bcf (σ := Slot.Mem) (by decide))

private theorem exec2bd1 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bd1 :=
  High.executes (i := 0x2bd1) (f := stackForm) (bytes := [0x41, 0x54]) p rules.stack
    (Cert.push fun _ w => .pushRex 0x41 0x54 (by decide) (by decide) w)
    (Ops.pinned2bd1 (σ := Slot.Mem) (by decide))

private theorem exec2bd3 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bd3 :=
  High.executes (i := 0x2bd3) (f := stackForm) (bytes := [0x53]) p rules.stack
    (Cert.push fun _ w => .push 0x53 (by decide) w)
    (Ops.pinned2bd3 (σ := Slot.Mem) (by decide))

private theorem exec2bd4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bd4 :=
  High.executes (i := 0x2bd4) (f := regAluForm) (bytes := [0x48, 0x83, 0xEC, 0x38]) p rules.alu
    (Cert.alu (.sub_r64_imm8 0x48 0xec 0x38 (by decide) (by decide) (by decide)))
    (Ops.pinned2bd4 (σ := Slot.Mem) (by decide))

private theorem exec2bd8 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bd8 :=
  High.executes (i := 0x2bd8) (f := RegMove.form) (bytes := [0x89, 0xF3]) p rules.move
    (Cert.move (.mov_r32_r32 0xf3 (by decide)))
    (Ops.pinned2bd8 (σ := Slot.Mem) (by decide))

private theorem exec2bda (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bda :=
  High.executes (i := 0x2bda) (f := movStoreForm) (bytes := [0x48, 0x89, 0x7D, 0xB8]) p rules.store64
    (Cert.store64 0x48 7 (.base 5 (.d8 0xb8)))
    (Ops.pinned2bda (σ := Slot.Mem) (by decide))

private theorem exec2bde (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bde :=
  High.executes (i := 0x2bde) (f := loadForm) (bytes := [0x8B, 0x0D, 0xB0, 0x3A, 0x16, 0x00]) p rules.load
    (Cert.load (.r32Low 1 (.rip 0x163ab0) (by decide) (by decide) (by decide)))
    (Ops.pinned2bde (σ := Slot.Mem) (by decide))

private theorem exec2be4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2be4 :=
  High.executes (i := 0x2be4) (f := storeForm) (bytes := [0xC7, 0x05, 0xA6, 0x3A, 0x16, 0x00, 0x04, 0x00, 0x00, 0x00]) p rules.store
    (Cert.store (.mov_m32_imm32 (.rip 0x163aa6) (by decide) (by decide) (by decide) 0x4))
    (Ops.pinned2be4 (σ := Slot.Mem) (by decide))

private theorem exec2bee (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bee :=
  High.executes (i := 0x2bee) (f := RegMove.form) (bytes := [0x8D, 0xB3, 0xFF, 0xFF, 0xBF, 0xFF]) p rules.move
    (Cert.move (.lea_r32 6 (.base 3 (.d32 0xffbfffff)) (by decide) (by decide) (by decide)))
    (Ops.pinned2bee (σ := Slot.Mem) (by decide))

private theorem exec2bf4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bf4 :=
  High.executes (i := 0x2bf4) (f := regLogicForm) (bytes := [0x31, 0xD2]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xd2 (by decide))
    (Ops.pinned2bf4 (σ := Slot.Mem) (by decide))

private theorem exec2bf6 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bf6 :=
  High.executes (i := 0x2bf6) (f := RegMove.form) (bytes := [0xB8, 0x00, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xb8 (by decide) 0x0))
    (Ops.pinned2bf6 (σ := Slot.Mem) (by decide))

private theorem exec2bfb (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2bfb :=
  High.executes (i := 0x2bfb) (f := regAluForm) (bytes := [0x81, 0xFE, 0x00, 0x00, 0xC0, 0xFF]) p rules.alu
    (Cert.alu (.cmp_r32_imm32 0xfe 0xffc00000 (by decide) (by decide)))
    (Ops.pinned2bfb (σ := Slot.Mem) (by decide))

private theorem exec2c01 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c01 :=
  High.executes (i := 0x2c01) (f := jumpForm) (bytes := [0x0F, 0x82, 0x1C, 0x03, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 2 0x31c
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c01 (σ := Slot.Mem) (by decide))

private theorem exec2c07 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c07 :=
  High.executes (i := 0x2c07) (f := regAluForm) (bytes := [0x83, 0xF9, 0x01]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf9 0x1 (by decide) (by decide)))
    (Ops.pinned2c07 (σ := Slot.Mem) (by decide))

private theorem exec2c0a (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c0a :=
  High.executes (i := 0x2c0a) (f := jumpForm) (bytes := [0x0F, 0x85, 0x13, 0x03, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 5 0x313
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c0a (σ := Slot.Mem) (by decide))

private theorem exec2c10 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c10 :=
  High.executes (i := 0x2c10) (f := RegMove.form) (bytes := [0x48, 0x8D, 0x15, 0x05, 0x45, 0x02, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 2 (.rip 0x24505) (by decide) (by decide) (by decide)))
    (Ops.pinned2c10 (σ := Slot.Mem) (by decide))

private theorem exec2c17 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c17 :=
  High.executes (i := 0x2c17) (f := RegMove.form) (bytes := [0x4C, 0x8D, 0x25, 0x92, 0x3A, 0x36, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x4c (by decide) 4 (.rip 0x363a92) (by decide) (by decide) (by decide)))
    (Ops.pinned2c17 (σ := Slot.Mem) (by decide))

private theorem exec2c1e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c1e :=
  High.executes (i := 0x2c1e) (f := movLoadForm) (bytes := [0x48, 0x8B, 0x7D, 0xB8]) p rules.load64
    (Cert.load64 0x48 7 (.base 5 (.d8 0xb8)))
    (Ops.pinned2c1e (σ := Slot.Mem) (by decide))

private theorem exec2c22 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c22 :=
  High.executes (i := 0x2c22) (f := RegMove.form) (bytes := [0x89, 0xDE]) p rules.move
    (Cert.move (.mov_r32_r32 0xde (by decide)))
    (Ops.pinned2c22 (σ := Slot.Mem) (by decide))

private theorem exec2c24 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c24 :=
  High.executes (i := 0x2c24) (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE1]) p rules.move
    (Cert.move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide)))
    (Ops.pinned2c24 (σ := Slot.Mem) (by decide))

private theorem exec2c27 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c27 :=
  High.executes (i := 0x2c27) (f := callForm) (bytes := [0xE8, 0x14, 0x04, 0x00, 0x00]) p rules.call
    (Cert.call 0x414)
    (Ops.pinned2c27 (σ := Slot.Mem) (by decide))

private theorem exec2c2c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c2c :=
  High.executes (i := 0x2c2c) (f := RegMove.form) (bytes := [0x89, 0xC6]) p rules.move
    (Cert.move (.mov_r32_r32 0xc6 (by decide)))
    (Ops.pinned2c2c (σ := Slot.Mem) (by decide))

private theorem exec2c2e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c2e :=
  High.executes (i := 0x2c2e) (f := RegMove.form) (bytes := [0x8D, 0x8E, 0xFF, 0xFF, 0xEF, 0xFF]) p rules.move
    (Cert.move (.lea_r32 1 (.base 6 (.d32 0xffefffff)) (by decide) (by decide) (by decide)))
    (Ops.pinned2c2e (σ := Slot.Mem) (by decide))

private theorem exec2c34 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c34 :=
  High.executes (i := 0x2c34) (f := regLogicForm) (bytes := [0x31, 0xC0]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xc0 (by decide))
    (Ops.pinned2c34 (σ := Slot.Mem) (by decide))

private theorem exec2c36 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c36 :=
  High.executes (i := 0x2c36) (f := regAluForm) (bytes := [0x81, 0xF9, 0x00, 0x00, 0xF0, 0xFF]) p rules.alu
    (Cert.alu (.cmp_r32_imm32 0xf9 0xfff00000 (by decide) (by decide)))
    (Ops.pinned2c36 (σ := Slot.Mem) (by decide))

private theorem exec2c3c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c3c :=
  High.executes (i := 0x2c3c) (f := jumpForm) (bytes := [0x0F, 0x82, 0xDF, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 2 0x2df
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c3c (σ := Slot.Mem) (by decide))

private theorem exec2c42 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c42 :=
  High.executes (i := 0x2c42) (f := loadForm) (bytes := [0x8A, 0x0D, 0x68, 0x3A, 0x36, 0x00]) p rules.load
    (Cert.load (.r8 1 (.rip 0x363a68) (by decide) (by decide) (by decide)))
    (Ops.pinned2c42 (σ := Slot.Mem) (by decide))

private theorem exec2c48 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c48 :=
  High.executes (i := 0x2c48) (f := regLogicForm) (bytes := [0x84, 0xC9]) p rules.logic
    (Cert.logic fun _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide))
    (Ops.pinned2c48 (σ := Slot.Mem) (by decide))

private theorem exec2c4a (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c4a :=
  High.executes (i := 0x2c4a) (f := jumpForm) (bytes := [0x0F, 0x84, 0xD1, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 4 0x2d1
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c4a (σ := Slot.Mem) (by decide))

private theorem exec2c50 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c50 :=
  High.executes (i := 0x2c50) (f := regAluForm) (bytes := [0x80, 0xF9, 0x08]) p rules.alu
    (Cert.alu (.cmp_r8_imm8 0xf9 0x8 (by decide) (by decide) (by decide)))
    (Ops.pinned2c50 (σ := Slot.Mem) (by decide))

private theorem exec2c53 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c53 :=
  High.executes (i := 0x2c53) (f := jumpForm) (bytes := [0x0F, 0x87, 0xC8, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 7 0x2c8
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c53 (σ := Slot.Mem) (by decide))

private theorem exec2c59 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c59 :=
  High.executes (i := 0x2c59) (f := RegMove.form) (bytes := [0xBA, 0x00, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xba (by decide) 0x0))
    (Ops.pinned2c59 (σ := Slot.Mem) (by decide))

private theorem exec2c5e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c5e :=
  High.executes (i := 0x2c5e) (f := movStoreForm) (bytes := [0x48, 0x89, 0x75, 0xC8]) p rules.store64
    (Cert.store64 0x48 6 (.base 5 (.d8 0xc8)))
    (Ops.pinned2c5e (σ := Slot.Mem) (by decide))

private theorem exec2c62 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c62 :=
  High.executes (i := 0x2c62) (f := regAluForm) (bytes := [0x83, 0xFE, 0x01]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xfe 0x1 (by decide) (by decide)))
    (Ops.pinned2c62 (σ := Slot.Mem) (by decide))

private theorem exec2c65 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c65 :=
  High.executes (i := 0x2c65) (f := jumpForm) (bytes := [0x0F, 0x84, 0xB8, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 4 0x2b8
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c65 (σ := Slot.Mem) (by decide))

private theorem exec2c6b (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c6b :=
  High.executes (i := 0x2c6b) (f := movStoreForm) (bytes := [0x48, 0x89, 0x5D, 0xB0]) p rules.store64
    (Cert.store64 0x48 3 (.base 5 (.d8 0xb0)))
    (Ops.pinned2c6b (σ := Slot.Mem) (by decide))

private theorem exec2c6f (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c6f :=
  High.executes (i := 0x2c6f) (f := RegMove.form) (bytes := [0x41, 0xBD, 0x01, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x1))
    (Ops.pinned2c6f (σ := Slot.Mem) (by decide))

private theorem exec2c75 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c75 :=
  High.executes (i := 0x2c75) (f := RegMove.form) (bytes := [0x48, 0x8D, 0x15, 0x34, 0x3A, 0x46, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 2 (.rip 0x463a34) (by decide) (by decide) (by decide)))
    (Ops.pinned2c75 (σ := Slot.Mem) (by decide))

private theorem exec2c7c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c7c :=
  High.executes (i := 0x2c7c) (f := regLogicForm) (bytes := [0x31, 0xF6]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xf6 (by decide))
    (Ops.pinned2c7c (σ := Slot.Mem) (by decide))

private theorem exec2c7e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c7e :=
  High.executes (i := 0x2c7e) (f := storeForm) (bytes := [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00]) p rules.store
    (Cert.store (.mov_m32_imm32 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0))
    (Ops.pinned2c7e (σ := Slot.Mem) (by decide))

private theorem exec2c85 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c85 :=
  High.executes (i := 0x2c85) (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x7D, 0xC8]) p rules.load64
    (Cert.load64 0x4c 7 (.base 5 (.d8 0xc8)))
    (Ops.pinned2c85 (σ := Slot.Mem) (by decide))

private theorem exec2c89 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c89 :=
  High.executes (i := 0x2c89) (f := RegMove.form) (bytes := [0x48, 0x89, 0xF1]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xf1 (by decide) (by decide)))
    (Ops.pinned2c89 (σ := Slot.Mem) (by decide))

private theorem exec2c8c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c8c :=
  High.executes (i := 0x2c8c) (f := regLogicForm) (bytes := [0x48, 0xC1, 0xE1, 0x04]) p rules.logic
    (Cert.shift 0x4 fun _ => .shl_r64_imm8 0x48 0xe1 0x4 (by decide) (by decide) (by decide))
    (Ops.pinned2c8c (σ := Slot.Mem) (by decide))

private theorem exec2c90 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c90 :=
  High.executes (i := 0x2c90) (f := RegMove.form) (bytes := [0x44, 0x89, 0xE8]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xe8 (by decide) (by decide)))
    (Ops.pinned2c90 (σ := Slot.Mem) (by decide))

private theorem exec2c93 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c93 :=
  High.executes (i := 0x2c93) (f := extendForm) (bytes := [0x42, 0x0F, 0xB6, 0x04, 0x20]) p rules.extend
    extend2c93
    (Ops.pinned2c93 (σ := Slot.Mem) (by decide))

private theorem exec2c98 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c98 :=
  High.executes (i := 0x2c98) (f := storeForm) (bytes := [0x89, 0x04, 0x11]) p rules.store
    (Cert.store (.mov_m32_r32_low 0 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide)))
    (Ops.pinned2c98 (σ := Slot.Mem) (by decide))

private theorem exec2c9b (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c9b :=
  High.executes (i := 0x2c9b) (f := regAluForm) (bytes := [0x83, 0xF8, 0x07]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0x7 (by decide) (by decide)))
    (Ops.pinned2c9b (σ := Slot.Mem) (by decide))

private theorem exec2c9e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2c9e :=
  High.executes (i := 0x2c9e) (f := jumpForm) (bytes := [0x0F, 0x87, 0x7B, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 7 0x27b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2c9e (σ := Slot.Mem) (by decide))

private theorem exec2ca4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ca4 :=
  High.executes (i := 0x2ca4) (f := movStoreForm) (bytes := [0x48, 0x89, 0x75, 0xA0]) p rules.store64
    (Cert.store64 0x48 6 (.base 5 (.d8 0xa0)))
    (Ops.pinned2ca4 (σ := Slot.Mem) (by decide))

private theorem exec2ca8 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ca8 :=
  High.executes (i := 0x2ca8) (f := RegMove.form) (bytes := [0x41, 0x8D, 0x5D, 0x01]) p rules.move
    (Cert.move (.lea_r32_rex 0x41 (by decide) 3 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide)))
    (Ops.pinned2ca8 (σ := Slot.Mem) (by decide))

private theorem exec2cac (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cac :=
  High.executes (i := 0x2cac) (f := regAluForm) (bytes := [0x3C, 0x07]) p rules.alu
    (Cert.alu (.cmp_al_imm8 0x7))
    (Ops.pinned2cac (σ := Slot.Mem) (by decide))

private theorem exec2cae (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cae :=
  High.executes (i := 0x2cae) (f := jumpForm) (bytes := [0x0F, 0x84, 0x4A, 0x01, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 4 0x14a
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2cae (σ := Slot.Mem) (by decide))

private theorem exec2cb4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cb4 :=
  High.executes (i := 0x2cb4) (f := regAluForm) (bytes := [0x44, 0x39, 0xFB]) p rules.alu
    (Cert.alu (.cmp_r32_r32_rex 0x44 0xfb (by decide) (by decide)))
    (Ops.pinned2cb4 (σ := Slot.Mem) (by decide))

private theorem exec2cb7 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cb7 :=
  High.executes (i := 0x2cb7) (f := jumpForm) (bytes := [0x0F, 0x84, 0x62, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 4 0x262
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2cb7 (σ := Slot.Mem) (by decide))

private theorem exec2cbd (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cbd :=
  High.executes (i := 0x2cbd) (f := regAluForm) (bytes := [0x41, 0x83, 0xC5, 0x02]) p rules.alu
    (Cert.alu (.add_r32_imm8_rex 0x41 0xc5 0x2 (by decide) (by decide) (by decide)))
    (Ops.pinned2cbd (σ := Slot.Mem) (by decide))

private theorem exec2cc1 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cc1 :=
  High.executes (i := 0x2cc1) (f := RegMove.form) (bytes := [0x89, 0xD8]) p rules.move
    (Cert.move (.mov_r32_r32 0xd8 (by decide)))
    (Ops.pinned2cc1 (σ := Slot.Mem) (by decide))

private theorem exec2cc3 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cc3 :=
  High.executes (i := 0x2cc3) (f := loadForm) (bytes := [0x46, 0x8A, 0x04, 0x20]) p rules.load
    (Cert.load (.r8Rex 0x46 (by decide) 0 (.sib 0 (some 12) 0 .none) (by decide) (by decide) (by decide)))
    (Ops.pinned2cc3 (σ := Slot.Mem) (by decide))

private theorem exec2cc7 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cc7 :=
  High.executes (i := 0x2cc7) (f := RegMove.form) (bytes := [0x4C, 0x89, 0xF8]) p rules.move
    (Cert.move (.mov_r64_r64 0x4c 0xf8 (by decide) (by decide)))
    (Ops.pinned2cc7 (σ := Slot.Mem) (by decide))

private theorem exec2cca (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cca :=
  High.executes (i := 0x2cca) (f := RegMove.form) (bytes := [0x41, 0x0F, 0xB6, 0xD8]) p rules.move
    (Cert.move (.movzx_r32_r8_rex 0x41 (by decide) 0xd8 (by decide)))
    (Ops.pinned2cca (σ := Slot.Mem) (by decide))

private theorem exec2cce (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cce :=
  High.executes (i := 0x2cce) (f := regAluForm) (bytes := [0x44, 0x29, 0xE8]) p rules.alu
    (Cert.alu (.sub_r32_r32_rex 0x44 0xe8 (by decide) (by decide)))
    (Ops.pinned2cce (σ := Slot.Mem) (by decide))

private theorem exec2cd1 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cd1 :=
  High.executes (i := 0x2cd1) (f := regAluForm) (bytes := [0x39, 0xD8]) p rules.alu
    (Cert.alu (.cmp_r32_r32 0xd8 (by decide)))
    (Ops.pinned2cd1 (σ := Slot.Mem) (by decide))

private theorem exec2cd3 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cd3 :=
  High.executes (i := 0x2cd3) (f := jumpForm) (bytes := [0x0F, 0x82, 0x46, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 2 0x246
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2cd3 (σ := Slot.Mem) (by decide))

private theorem exec2cd9 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cd9 :=
  High.executes (i := 0x2cd9) (f := movStoreForm) (bytes := [0x48, 0x89, 0x4D, 0xA8]) p rules.store64
    (Cert.store64 0x48 1 (.base 5 (.d8 0xa8)))
    (Ops.pinned2cd9 (σ := Slot.Mem) (by decide))

private theorem exec2cdd (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cdd :=
  High.executes (i := 0x2cdd) (f := RegMove.form) (bytes := [0x8D, 0x4B, 0xBF]) p rules.move
    (Cert.move (.lea_r32 1 (.base 3 (.d8 0xbf)) (by decide) (by decide) (by decide)))
    (Ops.pinned2cdd (σ := Slot.Mem) (by decide))

private theorem exec2ce0 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ce0 :=
  High.executes (i := 0x2ce0) (f := regLogicForm) (bytes := [0x31, 0xC0]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xc0 (by decide))
    (Ops.pinned2ce0 (σ := Slot.Mem) (by decide))

private theorem exec2ce2 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ce2 :=
  High.executes (i := 0x2ce2) (f := regAluForm) (bytes := [0x83, 0xF9, 0xC0]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf9 0xc0 (by decide) (by decide)))
    (Ops.pinned2ce2 (σ := Slot.Mem) (by decide))

private theorem exec2ce5 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ce5 :=
  High.executes (i := 0x2ce5) (f := jumpForm) (bytes := [0x0F, 0x82, 0x36, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 2 0x236
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2ce5 (σ := Slot.Mem) (by decide))

private theorem exec2ceb (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ceb :=
  High.executes (i := 0x2ceb) (f := loadForm) (bytes := [0x8B, 0x0D, 0x4F, 0x4A, 0x8A, 0x00]) p rules.load
    (Cert.load (.r32Low 1 (.rip 0x8a4a4f) (by decide) (by decide) (by decide)))
    (Ops.pinned2ceb (σ := Slot.Mem) (by decide))

private theorem exec2cf1 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cf1 :=
  High.executes (i := 0x2cf1) (f := RegMove.form) (bytes := [0xBA, 0x00, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xba (by decide) 0x0))
    (Ops.pinned2cf1 (σ := Slot.Mem) (by decide))

private theorem exec2cf6 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cf6 :=
  High.executes (i := 0x2cf6) (f := regAluForm) (bytes := [0x81, 0xF9, 0x00, 0x10, 0x00, 0x00]) p rules.alu
    (Cert.alu (.cmp_r32_imm32 0xf9 0x1000 (by decide) (by decide)))
    (Ops.pinned2cf6 (σ := Slot.Mem) (by decide))

private theorem exec2cfc (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2cfc :=
  High.executes (i := 0x2cfc) (f := jumpForm) (bytes := [0x0F, 0x84, 0x21, 0x02, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 4 0x221
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2cfc (σ := Slot.Mem) (by decide))

private theorem exec2d02 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d02 :=
  High.executes (i := 0x2d02) (f := RegMove.form) (bytes := [0x45, 0x89, 0xEE]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x45 0xee (by decide) (by decide)))
    (Ops.pinned2d02 (σ := Slot.Mem) (by decide))

private theorem exec2d05 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d05 :=
  High.executes (i := 0x2d05) (f := regAluForm) (bytes := [0x4D, 0x01, 0xE6]) p rules.alu
    (Cert.alu (.add_r64_r64 0x4d 0xe6 (by decide) (by decide)))
    (Ops.pinned2d05 (σ := Slot.Mem) (by decide))

private theorem exec2d08 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d08 :=
  High.executes (i := 0x2d08) (f := regLogicForm) (bytes := [0x85, 0xC9]) p rules.logic
    (Cert.logic fun _ => .test_r32_r32 0xc9 (by decide))
    (Ops.pinned2d08 (σ := Slot.Mem) (by decide))

private theorem exec2d0a (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d0a :=
  High.executes (i := 0x2d0a) (f := jumpForm) (bytes := [0x74, 0x57]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 4 0x57
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d0a (σ := Slot.Mem) (by decide))

private theorem exec2d0c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d0c :=
  High.executes (i := 0x2d0c) (f := movStoreForm) (bytes := [0x48, 0x89, 0x5D, 0xC0]) p rules.store64
    (Cert.store64 0x48 3 (.base 5 (.d8 0xc0)))
    (Ops.pinned2d0c (σ := Slot.Mem) (by decide))

private theorem exec2d10 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d10 :=
  High.executes (i := 0x2d10) (f := RegMove.form) (bytes := [0x4C, 0x8D, 0x25, 0x2A, 0x3A, 0x86, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x4c (by decide) 4 (.rip 0x863a2a) (by decide) (by decide) (by decide)))
    (Ops.pinned2d10 (σ := Slot.Mem) (by decide))

private theorem exec2d17 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d17 :=
  High.executes (i := 0x2d17) (f := regLogicForm) (bytes := [0x31, 0xDB]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xdb (by decide))
    (Ops.pinned2d17 (σ := Slot.Mem) (by decide))

private theorem exec2d19 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d19 :=
  High.executes (i := 0x2d19) (f := ReadAlu.Form) (bytes := [0x45, 0x38, 0x44, 0x24, 0xFF]) p rules.cmp
    cmp2d19
    (Ops.pinned2d19 (σ := Slot.Mem) (by decide))

private theorem exec2d1e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d1e :=
  High.executes (i := 0x2d1e) (f := jumpForm) (bytes := [0x75, 0x23]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 5 0x23
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d1e (σ := Slot.Mem) (by decide))

private theorem exec2d20 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d20 :=
  High.executes (i := 0x2d20) (f := RegMove.form) (bytes := [0x45, 0x89, 0xC7]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x45 0xc7 (by decide) (by decide)))
    (Ops.pinned2d20 (σ := Slot.Mem) (by decide))

private theorem exec2d23 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d23 :=
  High.executes (i := 0x2d23) (f := RegMove.form) (bytes := [0x4C, 0x89, 0xF7]) p rules.move
    (Cert.move (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)))
    (Ops.pinned2d23 (σ := Slot.Mem) (by decide))

private theorem exec2d26 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d26 :=
  High.executes (i := 0x2d26) (f := RegMove.form) (bytes := [0x4C, 0x89, 0xE6]) p rules.move
    (Cert.move (.mov_r64_r64 0x4c 0xe6 (by decide) (by decide)))
    (Ops.pinned2d26 (σ := Slot.Mem) (by decide))

private theorem exec2d29 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d29 :=
  High.executes (i := 0x2d29) (f := movLoadForm) (bytes := [0x48, 0x8B, 0x55, 0xC0]) p rules.load64
    (Cert.load64 0x48 2 (.base 5 (.d8 0xc0)))
    (Ops.pinned2d29 (σ := Slot.Mem) (by decide))

private theorem exec2d2d (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d2d :=
  High.executes (i := 0x2d2d) (f := callForm) (bytes := [0xE8, 0x6C, 0xD3, 0xFF, 0xFF]) p rules.call
    (Cert.call 0xffffd36c)
    (Ops.pinned2d2d (σ := Slot.Mem) (by decide))

private theorem exec2d32 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d32 :=
  High.executes (i := 0x2d32) (f := regLogicForm) (bytes := [0x85, 0xC0]) p rules.logic
    (Cert.logic fun _ => .test_r32_r32 0xc0 (by decide))
    (Ops.pinned2d32 (σ := Slot.Mem) (by decide))

private theorem exec2d34 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d34 :=
  High.executes (i := 0x2d34) (f := jumpForm) (bytes := [0x0F, 0x84, 0xE5, 0x01, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 4 0x1e5
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d34 (σ := Slot.Mem) (by decide))

private theorem exec2d3a (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d3a :=
  High.executes (i := 0x2d3a) (f := loadForm) (bytes := [0x8B, 0x0D, 0x00, 0x4A, 0x8A, 0x00]) p rules.load
    (Cert.load (.r32Low 1 (.rip 0x8a4a00) (by decide) (by decide) (by decide)))
    (Ops.pinned2d3a (σ := Slot.Mem) (by decide))

private theorem exec2d40 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d40 :=
  High.executes (i := 0x2d40) (f := RegMove.form) (bytes := [0x45, 0x89, 0xF8]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x45 0xf8 (by decide) (by decide)))
    (Ops.pinned2d40 (σ := Slot.Mem) (by decide))

private theorem exec2d43 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d43 :=
  High.executes (i := 0x2d43) (f := regAluForm) (bytes := [0x48, 0xFF, 0xC3]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc3 (by decide) (by decide) (by decide)))
    (Ops.pinned2d43 (σ := Slot.Mem) (by decide))

private theorem exec2d46 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d46 :=
  High.executes (i := 0x2d46) (f := RegMove.form) (bytes := [0x89, 0xC8]) p rules.move
    (Cert.move (.mov_r32_r32 0xc8 (by decide)))
    (Ops.pinned2d46 (σ := Slot.Mem) (by decide))

private theorem exec2d48 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d48 :=
  High.executes (i := 0x2d48) (f := regAluForm) (bytes := [0x49, 0x83, 0xC4, 0x41]) p rules.alu
    (Cert.alu (.add_r64_imm8 0x49 0xc4 0x41 (by decide) (by decide) (by decide)))
    (Ops.pinned2d48 (σ := Slot.Mem) (by decide))

private theorem exec2d4c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d4c :=
  High.executes (i := 0x2d4c) (f := regAluForm) (bytes := [0x48, 0x39, 0xC3]) p rules.alu
    (Cert.alu (.cmp_r64_r64 0x48 0xc3 (by decide) (by decide)))
    (Ops.pinned2d4c (σ := Slot.Mem) (by decide))

private theorem exec2d4f (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d4f :=
  High.executes (i := 0x2d4f) (f := jumpForm) (bytes := [0x72, 0xC8]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 2 0xc8
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d4f (σ := Slot.Mem) (by decide))

private theorem exec2d51 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d51 :=
  High.executes (i := 0x2d51) (f := regLogicForm) (bytes := [0x45, 0x84, 0xC0]) p rules.logic
    (Cert.logic fun _ => .test_r8_r8_rex 0x45 0xc0 (by decide) (by decide))
    (Ops.pinned2d51 (σ := Slot.Mem) (by decide))

private theorem exec2d54 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d54 :=
  High.executes (i := 0x2d54) (f := jumpForm) (bytes := [0x74, 0x4C]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 4 0x4c
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d54 (σ := Slot.Mem) (by decide))

private theorem exec2d56 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d56 :=
  High.executes (i := 0x2d56) (f := RegMove.form) (bytes := [0x4C, 0x8D, 0x25, 0x53, 0x39, 0x36, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x4c (by decide) 4 (.rip 0x363953) (by decide) (by decide) (by decide)))
    (Ops.pinned2d56 (σ := Slot.Mem) (by decide))

private theorem exec2d5d (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d5d :=
  High.executes (i := 0x2d5d) (f := movLoadForm) (bytes := [0x48, 0x8B, 0x5D, 0xC0]) p rules.load64
    (Cert.load64 0x48 3 (.base 5 (.d8 0xc0)))
    (Ops.pinned2d5d (σ := Slot.Mem) (by decide))

private theorem exec2d61 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d61 :=
  High.executes (i := 0x2d61) (f := jumpForm) (bytes := [0xEB, 0x02]) p rules.jump
    (Cert.jump fun _ ip => .jmp8 0x2 (by rw [ip]; decide))
    (Ops.pinned2d61 (σ := Slot.Mem) (by decide))

private theorem exec2d63 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d63 :=
  High.executes (i := 0x2d63) (f := regLogicForm) (bytes := [0x31, 0xC0]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xc0 (by decide))
    (Ops.pinned2d63 (σ := Slot.Mem) (by decide))

private theorem exec2d65 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d65 :=
  High.executes (i := 0x2d65) (f := regLogicForm) (bytes := [0x31, 0xC9]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xc9 (by decide))
    (Ops.pinned2d65 (σ := Slot.Mem) (by decide))

private theorem exec2d67 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d67 :=
  High.executes (i := 0x2d67) (f := loadForm) (bytes := [0x41, 0x8A, 0x14, 0x0E]) p rules.load
    (Cert.load (.r8Rex 0x41 (by decide) 2 (.sib 14 (some 1) 0 .none) (by decide) (by decide) (by decide)))
    (Ops.pinned2d67 (σ := Slot.Mem) (by decide))

private theorem exec2d6b (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d6b :=
  High.executes (i := 0x2d6b) (f := RegMove.form) (bytes := [0x8D, 0x72, 0xD0]) p rules.move
    (Cert.move (.lea_r32 6 (.base 2 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned2d6b (σ := Slot.Mem) (by decide))

private theorem exec2d6e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d6e :=
  High.executes (i := 0x2d6e) (f := regAluForm) (bytes := [0x40, 0x80, 0xFE, 0x0A]) p rules.alu
    (Cert.alu (.cmp_r8_imm8_rex 0x40 0xfe 0xa (by decide) (by decide) (by decide)))
    (Ops.pinned2d6e (σ := Slot.Mem) (by decide))

private theorem exec2d72 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d72 :=
  High.executes (i := 0x2d72) (f := jumpForm) (bytes := [0x72, 0x21]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 2 0x21
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d72 (σ := Slot.Mem) (by decide))

private theorem exec2d74 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d74 :=
  High.executes (i := 0x2d74) (f := RegMove.form) (bytes := [0x89, 0xD6]) p rules.move
    (Cert.move (.mov_r32_r32 0xd6 (by decide)))
    (Ops.pinned2d74 (σ := Slot.Mem) (by decide))

private theorem exec2d76 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d76 :=
  High.executes (i := 0x2d76) (f := regLogicForm) (bytes := [0x40, 0x80, 0xE6, 0xDF]) p rules.logic
    (Cert.logic fun _ => .and_r8_imm8_rex 0x40 0xe6 0xdf (by decide) (by decide) (by decide))
    (Ops.pinned2d76 (σ := Slot.Mem) (by decide))

private theorem exec2d7a (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d7a :=
  High.executes (i := 0x2d7a) (f := regAluForm) (bytes := [0x40, 0x80, 0xC6, 0xBF]) p rules.alu
    (Cert.alu (.add_r8_imm8_rex 0x40 0xc6 0xbf (by decide) (by decide) (by decide)))
    (Ops.pinned2d7a (σ := Slot.Mem) (by decide))

private theorem exec2d7e (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d7e :=
  High.executes (i := 0x2d7e) (f := regAluForm) (bytes := [0x40, 0x80, 0xFE, 0x1A]) p rules.alu
    (Cert.alu (.cmp_r8_imm8_rex 0x40 0xfe 0x1a (by decide) (by decide) (by decide)))
    (Ops.pinned2d7e (σ := Slot.Mem) (by decide))

private theorem exec2d82 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d82 :=
  High.executes (i := 0x2d82) (f := jumpForm) (bytes := [0x72, 0x11]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 2 0x11
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d82 (σ := Slot.Mem) (by decide))

private theorem exec2d84 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d84 :=
  High.executes (i := 0x2d84) (f := regAluForm) (bytes := [0x80, 0xFA, 0x5F]) p rules.alu
    (Cert.alu (.cmp_r8_imm8 0xfa 0x5f (by decide) (by decide) (by decide)))
    (Ops.pinned2d84 (σ := Slot.Mem) (by decide))

private theorem exec2d87 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d87 :=
  High.executes (i := 0x2d87) (f := jumpForm) (bytes := [0x74, 0x0C]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 4 0xc
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d87 (σ := Slot.Mem) (by decide))

private theorem exec2d89 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d89 :=
  High.executes (i := 0x2d89) (f := RegMove.form) (bytes := [0x0F, 0xB6, 0xD2]) p rules.move
    (Cert.move (.movzx_r32_r8 0xd2 (by decide) (by decide)))
    (Ops.pinned2d89 (σ := Slot.Mem) (by decide))

private theorem exec2d8c (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d8c :=
  High.executes (i := 0x2d8c) (f := regAluForm) (bytes := [0x83, 0xFA, 0x2D]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xfa 0x2d (by decide) (by decide)))
    (Ops.pinned2d8c (σ := Slot.Mem) (by decide))

private theorem exec2d8f (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d8f :=
  High.executes (i := 0x2d8f) (f := jumpForm) (bytes := [0x0F, 0x85, 0x8A, 0x01, 0x00, 0x00]) p rules.jump
    (Cert.jump fun _ ip => .jcc32 5 0x18a
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d8f (σ := Slot.Mem) (by decide))

private theorem exec2d95 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d95 :=
  High.executes (i := 0x2d95) (f := regAluForm) (bytes := [0x48, 0xFF, 0xC1]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)))
    (Ops.pinned2d95 (σ := Slot.Mem) (by decide))

private theorem exec2d98 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d98 :=
  High.executes (i := 0x2d98) (f := regAluForm) (bytes := [0x48, 0x39, 0xCB]) p rules.alu
    (Cert.alu (.cmp_r64_r64 0x48 0xcb (by decide) (by decide)))
    (Ops.pinned2d98 (σ := Slot.Mem) (by decide))

private theorem exec2d9b (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d9b :=
  High.executes (i := 0x2d9b) (f := jumpForm) (bytes := [0x75, 0xCA]) p rules.jump
    (Cert.jump fun _ ip => .jcc8 5 0xca
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide))
    (Ops.pinned2d9b (σ := Slot.Mem) (by decide))

private theorem exec2d9d (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2d9d :=
  High.executes (i := 0x2d9d) (f := RegMove.form) (bytes := [0x48, 0x89, 0xDA]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xda (by decide) (by decide)))
    (Ops.pinned2d9d (σ := Slot.Mem) (by decide))

private theorem exec2da0 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2da0 :=
  High.executes (i := 0x2da0) (f := jumpForm) (bytes := [0xEB, 0x0D]) p rules.jump
    (Cert.jump fun _ ip => .jmp8 0xd (by rw [ip]; decide))
    (Ops.pinned2da0 (σ := Slot.Mem) (by decide))

private theorem exec2da2 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2da2 :=
  High.executes (i := 0x2da2) (f := regLogicForm) (bytes := [0x31, 0xD2]) p rules.logic
    (Cert.logic fun _ => .xor_r32_r32 0xd2 (by decide))
    (Ops.pinned2da2 (σ := Slot.Mem) (by decide))

private theorem exec2da4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2da4 :=
  High.executes (i := 0x2da4) (f := RegMove.form) (bytes := [0x4C, 0x8D, 0x25, 0x05, 0x39, 0x36, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x4c (by decide) 4 (.rip 0x363905) (by decide) (by decide) (by decide)))
    (Ops.pinned2da4 (σ := Slot.Mem) (by decide))

private theorem exec2dab (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dab :=
  High.executes (i := 0x2dab) (f := movLoadForm) (bytes := [0x48, 0x8B, 0x5D, 0xC0]) p rules.load64
    (Cert.load64 0x48 3 (.base 5 (.d8 0xc0)))
    (Ops.pinned2dab (σ := Slot.Mem) (by decide))

private theorem exec2daf (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2daf :=
  High.executes (i := 0x2daf) (f := RegMove.form) (bytes := [0x48, 0x89, 0xC1]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xc1 (by decide) (by decide)))
    (Ops.pinned2daf (σ := Slot.Mem) (by decide))

private theorem exec2db2 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2db2 :=
  High.executes (i := 0x2db2) (f := regLogicForm) (bytes := [0x48, 0xC1, 0xE1, 0x06]) p rules.logic
    (Cert.shift 0x6 fun _ => .shl_r64_imm8 0x48 0xe1 0x6 (by decide) (by decide) (by decide))
    (Ops.pinned2db2 (σ := Slot.Mem) (by decide))

private theorem exec2db6 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2db6 :=
  High.executes (i := 0x2db6) (f := regAluForm) (bytes := [0x48, 0x01, 0xC1]) p rules.alu
    (Cert.alu (.add_r64_r64 0x48 0xc1 (by decide) (by decide)))
    (Ops.pinned2db6 (σ := Slot.Mem) (by decide))

private theorem exec2db9 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2db9 :=
  High.executes (i := 0x2db9) (f := RegMove.form) (bytes := [0x48, 0x8D, 0x05, 0x80, 0x39, 0x86, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x863980) (by decide) (by decide) (by decide)))
    (Ops.pinned2db9 (σ := Slot.Mem) (by decide))

private theorem exec2dc0 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dc0 :=
  High.executes (i := 0x2dc0) (f := RegMove.form) (bytes := [0x48, 0x8D, 0x3C, 0x08]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide)))
    (Ops.pinned2dc0 (σ := Slot.Mem) (by decide))

private theorem exec2dc4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dc4 :=
  High.executes (i := 0x2dc4) (f := regAluForm) (bytes := [0x48, 0xFF, 0xC7]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))
    (Ops.pinned2dc4 (σ := Slot.Mem) (by decide))

private theorem exec2dc7 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dc7 :=
  High.executes (i := 0x2dc7) (f := storeForm) (bytes := [0x44, 0x88, 0x47, 0xFF]) p rules.store
    (Cert.store (.mov_m8_r8_rex 0x44 (by decide) 0 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide)))
    (Ops.pinned2dc7 (σ := Slot.Mem) (by decide))

private theorem exec2dcb (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dcb :=
  High.executes (i := 0x2dcb) (f := RegMove.form) (bytes := [0x4C, 0x89, 0xF6]) p rules.move
    (Cert.move (.mov_r64_r64 0x4c 0xf6 (by decide) (by decide)))
    (Ops.pinned2dcb (σ := Slot.Mem) (by decide))

private theorem exec2dce (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dce :=
  High.executes (i := 0x2dce) (f := callForm) (bytes := [0xE8, 0x4C, 0xD2, 0xFF, 0xFF]) p rules.call
    (Cert.call 0xffffd24c)
    (Ops.pinned2dce (σ := Slot.Mem) (by decide))

private theorem exec2dd3 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dd3 :=
  High.executes (i := 0x2dd3) (f := loadForm) (bytes := [0x8B, 0x05, 0x67, 0x49, 0x8A, 0x00]) p rules.load
    (Cert.load (.r32Low 0 (.rip 0x8a4967) (by decide) (by decide) (by decide)))
    (Ops.pinned2dd3 (σ := Slot.Mem) (by decide))

private theorem exec2dd9 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dd9 :=
  High.executes (i := 0x2dd9) (f := RegMove.form) (bytes := [0x8D, 0x48, 0x01]) p rules.move
    (Cert.move (.lea_r32 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)))
    (Ops.pinned2dd9 (σ := Slot.Mem) (by decide))

private theorem exec2ddc (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ddc :=
  High.executes (i := 0x2ddc) (f := storeForm) (bytes := [0x89, 0x0D, 0x5E, 0x49, 0x8A, 0x00]) p rules.store
    (Cert.store (.mov_m32_r32_low 1 (.rip 0x8a495e) (by decide) (by decide) (by decide)))
    (Ops.pinned2ddc (σ := Slot.Mem) (by decide))

private theorem exec2de2 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2de2 :=
  High.executes (i := 0x2de2) (f := RegMove.form) (bytes := [0x48, 0x8D, 0x15, 0xC7, 0x38, 0x46, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 2 (.rip 0x4638c7) (by decide) (by decide) (by decide)))
    (Ops.pinned2de2 (σ := Slot.Mem) (by decide))

private theorem exec2de9 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2de9 :=
  High.executes (i := 0x2de9) (f := movLoadForm) (bytes := [0x48, 0x8B, 0x4D, 0xA8]) p rules.load64
    (Cert.load64 0x48 1 (.base 5 (.d8 0xa8)))
    (Ops.pinned2de9 (σ := Slot.Mem) (by decide))

private theorem exec2ded (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2ded :=
  High.executes (i := 0x2ded) (f := storeForm) (bytes := [0x89, 0x44, 0x11, 0x04]) p rules.store
    (Cert.store (.mov_m32_r32_low 0 (.sib 1 (some 2) 0 (.d8 0x4)) (by decide) (by decide) (by decide)))
    (Ops.pinned2ded (σ := Slot.Mem) (by decide))

private theorem exec2df1 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2df1 :=
  High.executes (i := 0x2df1) (f := regAluForm) (bytes := [0x41, 0x01, 0xDD]) p rules.alu
    (Cert.alu (.add_r32_r32_rex 0x41 0xdd (by decide) (by decide)))
    (Ops.pinned2df1 (σ := Slot.Mem) (by decide))

private theorem exec2df4 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2df4 :=
  High.executes (i := 0x2df4) (f := writeAlu32Form) (bytes := [0xFF, 0x45, 0xD4]) p rules.inc
    inc2df4
    (Ops.pinned2df4 (σ := Slot.Mem) (by decide))

private theorem exec2df7 (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2df7 :=
  High.executes (i := 0x2df7) (f := RegMove.form) (bytes := [0x44, 0x89, 0xEB]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xeb (by decide) (by decide)))
    (Ops.pinned2df7 (σ := Slot.Mem) (by decide))

private theorem exec2dfa (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dfa :=
  High.executes (i := 0x2dfa) (f := movLoadForm) (bytes := [0x4C, 0x8B, 0x7D, 0xC8]) p rules.load64
    (Cert.load64 0x4c 7 (.base 5 (.d8 0xc8)))
    (Ops.pinned2dfa (σ := Slot.Mem) (by decide))

private theorem exec2dfe (rules : Rules) (p : Horizon r k t) : ExecutesSite r t 0x2dfe :=
  High.executes (i := 0x2dfe) (f := RegMove.form) (bytes := [0x44, 0x89, 0xF8]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xf8 (by decide) (by decide)))
    (Ops.pinned2dfe (σ := Slot.Mem) (by decide))

theorem Rules.steps (rules : Rules) (p : Horizon r k t) : Steps r t where
  at2bc7 := exec2bc7 rules p
  at2bc8 := exec2bc8 rules p
  at2bcb := exec2bcb rules p
  at2bcd := exec2bcd rules p
  at2bcf := exec2bcf rules p
  at2bd1 := exec2bd1 rules p
  at2bd3 := exec2bd3 rules p
  at2bd4 := exec2bd4 rules p
  at2bd8 := exec2bd8 rules p
  at2bda := exec2bda rules p
  at2bde := exec2bde rules p
  at2be4 := exec2be4 rules p
  at2bee := exec2bee rules p
  at2bf4 := exec2bf4 rules p
  at2bf6 := exec2bf6 rules p
  at2bfb := exec2bfb rules p
  at2c01 := exec2c01 rules p
  at2c07 := exec2c07 rules p
  at2c0a := exec2c0a rules p
  at2c10 := exec2c10 rules p
  at2c17 := exec2c17 rules p
  at2c1e := exec2c1e rules p
  at2c22 := exec2c22 rules p
  at2c24 := exec2c24 rules p
  at2c27 := exec2c27 rules p
  at2c2c := exec2c2c rules p
  at2c2e := exec2c2e rules p
  at2c34 := exec2c34 rules p
  at2c36 := exec2c36 rules p
  at2c3c := exec2c3c rules p
  at2c42 := exec2c42 rules p
  at2c48 := exec2c48 rules p
  at2c4a := exec2c4a rules p
  at2c50 := exec2c50 rules p
  at2c53 := exec2c53 rules p
  at2c59 := exec2c59 rules p
  at2c5e := exec2c5e rules p
  at2c62 := exec2c62 rules p
  at2c65 := exec2c65 rules p
  at2c6b := exec2c6b rules p
  at2c6f := exec2c6f rules p
  at2c75 := exec2c75 rules p
  at2c7c := exec2c7c rules p
  at2c7e := exec2c7e rules p
  at2c85 := exec2c85 rules p
  at2c89 := exec2c89 rules p
  at2c8c := exec2c8c rules p
  at2c90 := exec2c90 rules p
  at2c93 := exec2c93 rules p
  at2c98 := exec2c98 rules p
  at2c9b := exec2c9b rules p
  at2c9e := exec2c9e rules p
  at2ca4 := exec2ca4 rules p
  at2ca8 := exec2ca8 rules p
  at2cac := exec2cac rules p
  at2cae := exec2cae rules p
  at2cb4 := exec2cb4 rules p
  at2cb7 := exec2cb7 rules p
  at2cbd := exec2cbd rules p
  at2cc1 := exec2cc1 rules p
  at2cc3 := exec2cc3 rules p
  at2cc7 := exec2cc7 rules p
  at2cca := exec2cca rules p
  at2cce := exec2cce rules p
  at2cd1 := exec2cd1 rules p
  at2cd3 := exec2cd3 rules p
  at2cd9 := exec2cd9 rules p
  at2cdd := exec2cdd rules p
  at2ce0 := exec2ce0 rules p
  at2ce2 := exec2ce2 rules p
  at2ce5 := exec2ce5 rules p
  at2ceb := exec2ceb rules p
  at2cf1 := exec2cf1 rules p
  at2cf6 := exec2cf6 rules p
  at2cfc := exec2cfc rules p
  at2d02 := exec2d02 rules p
  at2d05 := exec2d05 rules p
  at2d08 := exec2d08 rules p
  at2d0a := exec2d0a rules p
  at2d0c := exec2d0c rules p
  at2d10 := exec2d10 rules p
  at2d17 := exec2d17 rules p
  at2d19 := exec2d19 rules p
  at2d1e := exec2d1e rules p
  at2d20 := exec2d20 rules p
  at2d23 := exec2d23 rules p
  at2d26 := exec2d26 rules p
  at2d29 := exec2d29 rules p
  at2d2d := exec2d2d rules p
  at2d32 := exec2d32 rules p
  at2d34 := exec2d34 rules p
  at2d3a := exec2d3a rules p
  at2d40 := exec2d40 rules p
  at2d43 := exec2d43 rules p
  at2d46 := exec2d46 rules p
  at2d48 := exec2d48 rules p
  at2d4c := exec2d4c rules p
  at2d4f := exec2d4f rules p
  at2d51 := exec2d51 rules p
  at2d54 := exec2d54 rules p
  at2d56 := exec2d56 rules p
  at2d5d := exec2d5d rules p
  at2d61 := exec2d61 rules p
  at2d63 := exec2d63 rules p
  at2d65 := exec2d65 rules p
  at2d67 := exec2d67 rules p
  at2d6b := exec2d6b rules p
  at2d6e := exec2d6e rules p
  at2d72 := exec2d72 rules p
  at2d74 := exec2d74 rules p
  at2d76 := exec2d76 rules p
  at2d7a := exec2d7a rules p
  at2d7e := exec2d7e rules p
  at2d82 := exec2d82 rules p
  at2d84 := exec2d84 rules p
  at2d87 := exec2d87 rules p
  at2d89 := exec2d89 rules p
  at2d8c := exec2d8c rules p
  at2d8f := exec2d8f rules p
  at2d95 := exec2d95 rules p
  at2d98 := exec2d98 rules p
  at2d9b := exec2d9b rules p
  at2d9d := exec2d9d rules p
  at2da0 := exec2da0 rules p
  at2da2 := exec2da2 rules p
  at2da4 := exec2da4 rules p
  at2dab := exec2dab rules p
  at2daf := exec2daf rules p
  at2db2 := exec2db2 rules p
  at2db6 := exec2db6 rules p
  at2db9 := exec2db9 rules p
  at2dc0 := exec2dc0 rules p
  at2dc4 := exec2dc4 rules p
  at2dc7 := exec2dc7 rules p
  at2dcb := exec2dcb rules p
  at2dce := exec2dce rules p
  at2dd3 := exec2dd3 rules p
  at2dd9 := exec2dd9 rules p
  at2ddc := exec2ddc rules p
  at2de2 := exec2de2 rules p
  at2de9 := exec2de9 rules p
  at2ded := exec2ded rules p
  at2df1 := exec2df1 rules p
  at2df4 := exec2df4 rules p
  at2df7 := exec2df7 rules p
  at2dfa := exec2dfa rules p
  at2dfe := exec2dfe rules p

theorem sitesOfRules (rules : Rules) : Sites := by
  intro r k t p _
  exact (rules.steps p).range

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2bca
