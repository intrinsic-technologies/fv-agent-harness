import Harness.Proofs.HighPC18e5Rules

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem pc19a0 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19a0 0x19a4 :=
  interval (f := RegMove.form) p moves 0x19a0 0x19a4 [0x48, 0x8d, 0x48, 0xff]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 1 (.base 0 (.d8 0xff)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc19a4 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x19a4 0x19a7 :=
  interval (f := regLogicForm) p logic 0x19a4 0x19a7 [0x45, 0x31, 0xc9]
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xc9 (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc19a7 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19a7 0x19b1 :=
  interval (f := RegMove.form) p moves 0x19a7 0x19b1 [0x48, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_imm64 0x48 0xbe (by decide) (by decide) 0x4000000000003, rfl⟩))

private theorem pc19b1 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x19b1 0x19b3 :=
  interval (f := regLogicForm) p logic 0x19b1 0x19b3 [0x31, 0xff]
    (logical (fun _ => .xor_r32_r32 0xff (by decide)) (by exact FlagSet.empty _))

private theorem pc19b3 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19b3 0x19b6 :=
  interval (f := RegMove.form) p moves 0x19b3 0x19b6 [0x4d, 0x89, 0xc8]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4d 0xc8 (by decide) (by decide), rfl⟩))

private theorem pc19b6 (p : Horizon r k t) (loads : LoadTransport) :
    SiteRange r t 0x19b6 0x19bb :=
  interval (f := loadForm) p loads 0x19b6 0x19bb [0x46, 0x8a, 0x4c, 0x02, 0x0c]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 2 (some 8) 0 (.d8 0xc)).addr s (offsetBy (pcAt 0x19b6) 5)) 1 := op
        exact ⟨_, _, _, _, _, .r8Rex 0x46 (by decide) 1 (.sib 2 (some 8) 0 (.d8 0xc)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩))

private theorem pc19bb (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19bb 0x19bf :=
  interval (f := RegMove.form) p moves 0x19bb 0x19bf [0x45, 0x8d, 0x51, 0xd0]
    (preserving (fun _ _ _ _ => ⟨.lea_r32_rex 0x45 (by decide) 2 (.base 9 (.d8 0xd0)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc19bf (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19bf 0x19c3 :=
  interval (f := regAluForm) p alu 0x19bf 0x19c3 [0x41, 0x80, 0xfa, 0x0a]
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xfa 0xa (by decide) (by decide) (by decide)) (by exact FlagSet.single (i := 0) rfl))

private theorem pc19c3 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19c3 0x19c5 :=
  interval (f := jumpForm) p branch 0x19c3 0x19c5 [0x72, 0x25]
    (preserving (fun _ _ ip _ => ⟨.jcc8 2 0x25
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc19c5 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19c5 0x19c8 :=
  interval (f := RegMove.form) p moves 0x19c5 0x19c8 [0x45, 0x89, 0xca]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x45 0xca (by decide) (by decide), rfl⟩))

private theorem pc19c8 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x19c8 0x19cc :=
  interval (f := regLogicForm) p logic 0x19c8 0x19cc [0x41, 0x80, 0xe2, 0xdf]
    (logical (fun _ => .and_r8_imm8_rex 0x41 0xe2 0xdf (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc19cc (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19cc 0x19d0 :=
  interval (f := regAluForm) p alu 0x19cc 0x19d0 [0x41, 0x80, 0xc2, 0xbf]
    (arithmetic (.add_r8_imm8_rex 0x41 0xc2 0xbf (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc19d0 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19d0 0x19d4 :=
  interval (f := regAluForm) p alu 0x19d0 0x19d4 [0x41, 0x80, 0xfa, 0x1a]
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xfa 0x1a (by decide) (by decide) (by decide)) (by exact FlagSet.single (i := 0) rfl))

private theorem pc19d4 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19d4 0x19d6 :=
  interval (f := jumpForm) p branch 0x19d4 0x19d6 [0x72, 0x14]
    (preserving (fun _ _ ip _ => ⟨.jcc8 2 0x14
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc19d6 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19d6 0x19da :=
  interval (f := RegMove.form) p moves 0x19d6 0x19da [0x45, 0x0f, 0xb6, 0xc9]
    (preserving (fun _ _ _ _ => ⟨.movzx_r32_r8_rex 0x45 (by decide) 0xc9 (by decide), rfl⟩))

private theorem pc19da (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19da 0x19de :=
  interval (f := regAluForm) p alu 0x19da 0x19de [0x41, 0x83, 0xc1, 0xd3]
    (arithmetic (.add_r32_imm8_rex 0x41 0xc1 0xd3 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc19de (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19de 0x19e2 :=
  interval (f := regAluForm) p alu 0x19de 0x19e2 [0x41, 0x83, 0xf9, 0x32]
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xf9 0x32 (by decide) (by decide) (by decide)) (by exact FlagSet.cfZf rfl rfl))

private theorem pc19e2 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19e2 0x19e4 :=
  interval (f := jumpForm) p branch 0x19e2 0x19e4 [0x77, 0x10]
    (preserving (fun _ _ ip _ => ⟨.jcc8 7 0x10
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc19e4 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x19e4 0x19e8 :=
  interval (f := regLogicForm) p logic 0x19e4 0x19e8 [0x4c, 0x0f, 0xa3, 0xce]
    (logical (fun _ => .bt_r64_r64 0x4c (by decide) 0xce (by decide)) (by exact FlagSet.single (i := 0) rfl))

private theorem pc19e8 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19e8 0x19ea :=
  interval (f := jumpForm) p branch 0x19e8 0x19ea [0x73, 0x0a]
    (preserving (fun _ _ ip _ => ⟨.jcc8 3 0xa
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc19ea (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19ea 0x19ed :=
  interval (f := regAluForm) p alu 0x19ea 0x19ed [0x49, 0xff, 0xc0]
    (arithmetic (.inc_r64 0x49 0xc0 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc19ed (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19ed 0x19f0 :=
  interval (f := regAluForm) p alu 0x19ed 0x19f0 [0x4c, 0x39, 0xc0]
    (arithmetic (.cmp_r64_r64 0x4c 0xc0 (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc19f0 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19f0 0x19f2 :=
  interval (f := jumpForm) p branch 0x19f0 0x19f2 [0x75, 0xc4]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xc4
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc19f2 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19f2 0x19f4 :=
  interval (f := jumpForm) p branch 0x19f2 0x19f4 [0xeb, 0x0e]
    (preserving (fun _ _ ip _ => ⟨.jmp8 0xe (by rw [ip]; decide), fun _ h => h⟩))

private theorem pc19f4 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19f4 0x19f8 :=
  interval (f := RegMove.form) p moves 0x19f4 0x19f8 [0x4d, 0x8d, 0x48, 0x01]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x4d (by decide) 1 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc19f8 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x19f8 0x19fb :=
  interval (f := RegMove.form) p moves 0x19f8 0x19fb [0x40, 0xb7, 0x01]
    (preserving (fun _ _ _ _ => ⟨.mov_r8_imm8_rex 0x40 (by decide) 0xb7 (by decide) 0x1, rfl⟩))

private theorem pc19fb (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x19fb 0x19fe :=
  interval (f := regAluForm) p alu 0x19fb 0x19fe [0x4c, 0x39, 0xc1]
    (arithmetic (.cmp_r64_r64 0x4c 0xc1 (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc19fe (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x19fe 0x1a00 :=
  interval (f := jumpForm) p branch 0x19fe 0x1a00 [0x75, 0xb3]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xb3
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1a00 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1a00 0x1a02 :=
  interval (f := jumpForm) p branch 0x1a00 0x1a02 [0xeb, 0x06]
    (preserving (fun _ _ ip _ => ⟨.jmp8 0x6 (by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1a02 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1a02 0x1a06 :=
  interval (f := regLogicForm) p logic 0x1a02 0x1a06 [0x40, 0xf6, 0xc7, 0x01]
    (logical (fun _ => .test_r8_imm8 0x40 0xc7 0x1 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1a06 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1a06 0x1a08 :=
  interval (f := jumpForm) p branch 0x1a06 0x1a08 [0x74, 0x15]
    (preserving (fun _ _ ip _ => ⟨.jcc8 4 0x15
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1a08 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1a08 0x1a0a :=
  interval (f := regLogicForm) p logic 0x1a08 0x1a0a [0x31, 0xc0]
    (logical (fun _ => .xor_r32_r32 0xc0 (by decide)) (by exact FlagSet.empty _))

private theorem pc1a0a (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1a0a 0x1a0c :=
  interval (f := regLogicForm) p logic 0x1a0a 0x1a0c [0x31, 0xc9]
    (logical (fun _ => .xor_r32_r32 0xc9 (by decide)) (by exact FlagSet.empty _))

private theorem pc1a0c (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1a0c 0x1a10 :=
  interval (f := storeForm) p stores 0x1a0c 0x1a10 [0xc6, 0x04, 0x0a, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 2 (some 1) 0 .none).addr s (offsetBy (pcAt 0x1a0c) 4)) 1 := op
        exact ⟨_, _, _, _, .mov_m8_imm8 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x0,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc1a10 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1a10 0x1a13 :=
  interval (f := regAluForm) p alu 0x1a10 0x1a13 [0x48, 0xff, 0xc1]
    (arithmetic (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1a13 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1a13 0x1a1a :=
  interval (f := regAluForm) p alu 0x1a13 0x1a1a [0x48, 0x81, 0xf9, 0x0c, 0x04, 0x00, 0x00]
    (arithmetic (.cmp_r64_imm32 0x48 0xf9 0x40c (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1a1a (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1a1a 0x1a1c :=
  interval (f := jumpForm) p branch 0x1a1a 0x1a1c [0x75, 0xf0]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xf0
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1a1c (p : Horizon r k t) (returns : RetTransport) :
    SiteRange r t 0x1a1c 0x1a1d :=
  interval (f := retForm) p returns 0x1a1c 0x1a1d [0xc3]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 ∧
            (stackTop s).toNat < memoryLimit Slot.Mem := op
        exact ⟨rfl, ⟨⟨rfl, mem.1.perms.1⟩, mem.2⟩, rfl⟩))

private theorem pc1a1d (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1a1d 0x1a20 :=
  interval (f := storeForm) p stores 0x1a1d 0x1a20 [0x89, 0x42, 0x08]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 2 (.d8 0x8)).addr s (offsetBy (pcAt 0x1a1d) 3)) 4 := op
        exact ⟨_, _, _, _, .mov_m32_r32_low 0 (.base 2 (.d8 0x8)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc1a20 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1a20 0x1a25 :=
  interval (f := RegMove.form) p moves 0x1a20 0x1a25 [0xb8, 0x01, 0x00, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xb8 (by decide) 0x1, rfl⟩))

-- The final RET ends the routine. All remaining offsets up to the
-- next entry at 0x1a82 have zero site length, checked by interval.
private theorem pc1a25 (p : Horizon r k t) (returns : RetTransport) :
    SiteRange r t 0x1a25 0x1a82 :=
  interval (f := retForm) p returns 0x1a25 0x1a82 [0xc3]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 ∧
            (stackTop s).toNat < memoryLimit Slot.Mem := op
        exact ⟨rfl, ⟨⟨rfl, mem.1.perms.1⟩, mem.2⟩, rfl⟩))

theorem validateToken (p : Horizon r k t)
    (moves : RegMove.Replay) (logic : RegLogicTransport) (alu : RegAluTransport)
    (branch : JumpTransport) (loads : LoadTransport) (stores : StoreTransport)
    (returns : RetTransport) :
    SiteRange r t 0x19a0 0x1a82 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc19a0 p moves)
            (pc19a4 p logic))
          (SiteRange.join (pc19a7 p moves)
            (SiteRange.join (pc19b1 p logic)
              (pc19b3 p moves))))
        (SiteRange.join (SiteRange.join (pc19b6 p loads)
            (pc19bb p moves))
          (SiteRange.join (pc19bf p alu)
            (SiteRange.join (pc19c3 p branch)
              (pc19c5 p moves)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (pc19c8 p logic)
            (pc19cc p alu))
          (SiteRange.join (pc19d0 p alu)
            (SiteRange.join (pc19d4 p branch)
              (pc19d6 p moves))))
        (SiteRange.join (SiteRange.join (pc19da p alu)
            (pc19de p alu))
          (SiteRange.join (pc19e2 p branch)
            (SiteRange.join (pc19e4 p logic)
              (pc19e8 p branch))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc19ea p alu)
            (pc19ed p alu))
          (SiteRange.join (pc19f0 p branch)
            (SiteRange.join (pc19f2 p branch)
              (pc19f4 p moves))))
        (SiteRange.join (SiteRange.join (pc19f8 p moves)
            (pc19fb p alu))
          (SiteRange.join (pc19fe p branch)
            (SiteRange.join (pc1a00 p branch)
              (pc1a02 p logic)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (pc1a06 p branch)
            (pc1a08 p logic))
          (SiteRange.join (pc1a0a p logic)
            (SiteRange.join (pc1a0c p stores)
              (pc1a10 p alu))))
        (SiteRange.join (SiteRange.join (pc1a13 p alu)
            (SiteRange.join (pc1a1a p branch)
              (pc1a1c p returns)))
          (SiteRange.join (pc1a1d p stores)
            (SiteRange.join (pc1a20 p moves)
              (pc1a25 p returns)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
