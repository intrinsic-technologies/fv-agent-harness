import Harness.Proofs.HighPC4230Rules

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem at4386 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4386 0x438a :=
  coveredSite p 0x4386 0x438a [0x48, 0x8b, 0x4f, 0x08] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at438a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x438a 0x438e :=
  coveredSite p 0x438a 0x438e [0x48, 0x8b, 0x57, 0x10] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 2 (.base 7 (.d8 16)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at438e (g : Rules) (p : Horizon r k t) : SiteRange r t 0x438e 0x4391 :=
  coveredSite p 0x438e 0x4391 [0x48, 0x29, 0xca] regAluForm g.alu
    (arithmetic (.sub_r64_r64 0x48 0xca (by decide) (by decide)) (by decide))

private theorem at4391 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4391 0x4393 :=
  coveredSite p 0x4391 0x4393 [0x31, 0xc0] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (.empty _))

private theorem at4393 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4393 0x4397 :=
  coveredSite p 0x4393 0x4397 [0x48, 0x83, 0xfa, 0x04] regAluForm g.alu
    (arithmetic (.cmp_r64_imm8 0x48 0xfa 0x4 (by decide) (by decide) (by decide)) (by decide))

private theorem at4397 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4397 0x4399 :=
  coveredSite p 0x4397 0x4399 [0x7c, 0x61] jumpForm g.jump
    (branch (fun _ ip => .jcc8 12 0x61
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4399 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4399 0x439a :=
  coveredSite p 0x4399 0x439a [0x55] stackForm g.stack
    (stack (fun s a => .push 0x55 (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at439a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x439a 0x439d :=
  coveredSite p 0x439a 0x439d [0x48, 0x89, 0xe5] RegMove.form g.move
    (move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide))

private theorem at439d (g : Rules) (p : Horizon r k t) : SiteRange r t 0x439d 0x43a0 :=
  coveredSite p 0x439d 0x43a0 [0x48, 0xff, 0xc1] regAluForm g.alu
    (incDec (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by decide))

private theorem at43a0 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43a0 0x43a2 :=
  coveredSite p 0x43a0 0x43a2 [0x31, 0xc0] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (.empty _))

private theorem at43a2 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43a2 0x43a7 :=
  coveredSite p 0x43a2 0x43a7 [0xba, 0x04, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32 0xba (by decide) 0x4) (by decide))

private theorem at43a7 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43a7 0x43ab :=
  coveredSite p 0x43a7 0x43ab [0x48, 0x89, 0x4f, 0x08] movStoreForm g.wordStore
    (wordStore 0x48 (by decide) 1 (.base 7 (.d8 8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at43ab (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43ab 0x43b0 :=
  coveredSite p 0x43ab 0x43b0 [0x44, 0x0f, 0xb6, 0x41, 0xff] extendForm g.extend
    (extend 0 (.base 1 (.d8 0xff)) 1 (by decide)
      (.rex 0xb6 1 (by decide) 0x44 (by decide) rfl rfl) rfl rfl)

private theorem at43b0 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43b0 0x43b3 :=
  coveredSite p 0x43b0 0x43b3 [0xc1, 0xe0, 0x04] regLogicForm g.logic
    (logic (fun _ => .shl_r32_imm8 0xe0 0x4 (by decide) (by decide)) (.empty _))

private theorem at43b3 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43b3 0x43b7 :=
  coveredSite p 0x43b3 0x43b7 [0x45, 0x8d, 0x48, 0xd0] RegMove.form g.move
    (move (.lea_r32_rex 0x45 (by decide) 1 (.base 8 (.d8 0xd0)) (by decide) (by decide) (by decide)) (by decide))

private theorem at43b7 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43b7 0x43bb :=
  coveredSite p 0x43b7 0x43bb [0x41, 0x80, 0xf9, 0x09] regAluForm g.alu
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xf9 0x9 (by decide) (by decide) (by decide)) (by decide))

private theorem at43bb (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43bb 0x43bd :=
  coveredSite p 0x43bb 0x43bd [0x77, 0x08] jumpForm g.jump
    (branch (fun _ ip => .jcc8 7 0x8
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at43bd (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43bd 0x43c0 :=
  coveredSite p 0x43bd 0x43c0 [0x44, 0x01, 0xc0] regAluForm g.alu
    (arithmetic (.add_r32_r32_rex 0x44 0xc0 (by decide) (by decide)) (by decide))

private theorem at43c0 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43c0 0x43c3 :=
  coveredSite p 0x43c0 0x43c3 [0x83, 0xc0, 0xd0] regAluForm g.alu
    (arithmetic (.add_r32_imm8 0xc0 0xd0 (by decide) (by decide)) (by decide))

private theorem at43c3 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43c3 0x43c5 :=
  coveredSite p 0x43c3 0x43c5 [0xeb, 0x22] jumpForm g.jump
    (branch (fun _ ip => .jmp8 0x22 (by rw [ip]; decide)) rfl)

private theorem at43c5 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43c5 0x43c9 :=
  coveredSite p 0x43c5 0x43c9 [0x45, 0x8d, 0x48, 0x9f] RegMove.form g.move
    (move (.lea_r32_rex 0x45 (by decide) 1 (.base 8 (.d8 0x9f)) (by decide) (by decide) (by decide)) (by decide))

private theorem at43c9 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43c9 0x43cd :=
  coveredSite p 0x43c9 0x43cd [0x41, 0x80, 0xf9, 0x05] regAluForm g.alu
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xf9 0x5 (by decide) (by decide) (by decide)) (by decide))

private theorem at43cd (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43cd 0x43cf :=
  coveredSite p 0x43cd 0x43cf [0x77, 0x08] jumpForm g.jump
    (branch (fun _ ip => .jcc8 7 0x8
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at43cf (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43cf 0x43d2 :=
  coveredSite p 0x43cf 0x43d2 [0x44, 0x01, 0xc0] regAluForm g.alu
    (arithmetic (.add_r32_r32_rex 0x44 0xc0 (by decide) (by decide)) (by decide))

private theorem at43d2 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43d2 0x43d5 :=
  coveredSite p 0x43d2 0x43d5 [0x83, 0xc0, 0xa9] regAluForm g.alu
    (arithmetic (.add_r32_imm8 0xc0 0xa9 (by decide) (by decide)) (by decide))

private theorem at43d5 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43d5 0x43d7 :=
  coveredSite p 0x43d5 0x43d7 [0xeb, 0x10] jumpForm g.jump
    (branch (fun _ ip => .jmp8 0x10 (by rw [ip]; decide)) rfl)

private theorem at43d7 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43d7 0x43db :=
  coveredSite p 0x43d7 0x43db [0x45, 0x8d, 0x48, 0xbf] RegMove.form g.move
    (move (.lea_r32_rex 0x45 (by decide) 1 (.base 8 (.d8 0xbf)) (by decide) (by decide) (by decide)) (by decide))

private theorem at43db (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43db 0x43df :=
  coveredSite p 0x43db 0x43df [0x41, 0x80, 0xf9, 0x05] regAluForm g.alu
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xf9 0x5 (by decide) (by decide) (by decide)) (by decide))

private theorem at43df (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43df 0x43e1 :=
  coveredSite p 0x43df 0x43e1 [0x77, 0x16] jumpForm g.jump
    (branch (fun _ ip => .jcc8 7 0x16
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at43e1 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43e1 0x43e4 :=
  coveredSite p 0x43e1 0x43e4 [0x44, 0x01, 0xc0] regAluForm g.alu
    (arithmetic (.add_r32_r32_rex 0x44 0xc0 (by decide) (by decide)) (by decide))

private theorem at43e4 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43e4 0x43e7 :=
  coveredSite p 0x43e4 0x43e7 [0x83, 0xc0, 0xc9] regAluForm g.alu
    (arithmetic (.add_r32_imm8 0xc0 0xc9 (by decide) (by decide)) (by decide))

private theorem at43e7 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43e7 0x43ea :=
  coveredSite p 0x43e7 0x43ea [0x48, 0xff, 0xc1] regAluForm g.alu
    (incDec (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by decide))

private theorem at43ea (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43ea 0x43ec :=
  coveredSite p 0x43ea 0x43ec [0xff, 0xca] regAluForm g.alu
    (incDec (.dec_r32 0xca (by decide) (by decide)) (by decide))

private theorem at43ec (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43ec 0x43ee :=
  coveredSite p 0x43ec 0x43ee [0x75, 0xb9] jumpForm g.jump
    (branch (fun _ ip => .jcc8 5 0xb9
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at43ee (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43ee 0x43f0 :=
  coveredSite p 0x43ee 0x43f0 [0x89, 0x06] storeForm g.store
    (store (.mov_m32_r32_low 0 (.base 6 .none) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at43f0 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43f0 0x43f5 :=
  coveredSite p 0x43f0 0x43f5 [0xb8, 0x01, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32 0xb8 (by decide) 0x1) (by decide))

private theorem at43f5 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43f5 0x43f7 :=
  coveredSite p 0x43f5 0x43f7 [0xeb, 0x02] jumpForm g.jump
    (branch (fun _ ip => .jmp8 0x2 (by rw [ip]; decide)) rfl)

private theorem at43f7 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43f7 0x43f9 :=
  coveredSite p 0x43f7 0x43f9 [0x31, 0xc0] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (.empty _))

private theorem at43f9 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43f9 0x43fa :=
  coveredSite p 0x43f9 0x43fa [0x5d] stackForm g.stack
    (stack (fun s a => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at43fa (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43fa 0x43fb :=
  coveredSite p 0x43fa 0x43fb [0xc3] retForm g.ret
    (returnSite rfl rfl)

private theorem at43fb (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43fb 0x43fc :=
  coveredSite p 0x43fb 0x43fc [0x55] stackForm g.stack
    (stack (fun s a => .push 0x55 (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at43fc (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43fc 0x43ff :=
  coveredSite p 0x43fc 0x43ff [0x48, 0x89, 0xe5] RegMove.form g.move
    (move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide))

private theorem at43ff (g : Rules) (p : Horizon r k t) : SiteRange r t 0x43ff 0x4401 :=
  coveredSite p 0x43ff 0x4401 [0x41, 0x57] stackForm g.stack
    (stack (fun s a => .pushRex 0x41 0x57 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at4401 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4401 0x4403 :=
  coveredSite p 0x4401 0x4403 [0x41, 0x56] stackForm g.stack
    (stack (fun s a => .pushRex 0x41 0x56 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at4403 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4403 0x4405 :=
  coveredSite p 0x4403 0x4405 [0x41, 0x55] stackForm g.stack
    (stack (fun s a => .pushRex 0x41 0x55 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at4405 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4405 0x4407 :=
  coveredSite p 0x4405 0x4407 [0x41, 0x54] stackForm g.stack
    (stack (fun s a => .pushRex 0x41 0x54 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at4407 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4407 0x4408 :=
  coveredSite p 0x4407 0x4408 [0x53] stackForm g.stack
    (stack (fun s a => .push 0x53 (by decide)
      (show OperandBytes s (pushAddr s) 8 from a).perms.2) rfl)

private theorem at4408 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4408 0x440c :=
  coveredSite p 0x4408 0x440c [0x48, 0x83, 0xec, 0x28] regAluForm g.alu
    (arithmetic (.sub_r64_imm8 0x48 0xec 0x28 (by decide) (by decide) (by decide)) (by decide))

private theorem at440c (g : Rules) (p : Horizon r k t) : SiteRange r t 0x440c 0x4410 :=
  coveredSite p 0x440c 0x4410 [0x48, 0x89, 0x7d, 0xc8] movStoreForm g.wordStore
    (wordStore 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4410 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4410 0x4412 :=
  coveredSite p 0x4410 0x4412 [0x89, 0xf8] RegMove.form g.move
    (move (.mov_r32_r32 0xf8 (by decide)) (by decide))

private theorem at4412 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4412 0x4416 :=
  coveredSite p 0x4412 0x4416 [0x48, 0x8d, 0x1c, 0x80] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 3 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at4416 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4416 0x441d :=
  coveredSite p 0x4416 0x441d [0x48, 0x8d, 0x05, 0x33, 0x33, 0x8a, 0x00] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x8a3333) (by decide) (by decide) (by decide)) (by decide))

private theorem at441d (g : Rules) (p : Horizon r k t) : SiteRange r t 0x441d 0x4420 :=
  coveredSite p 0x441d 0x4420 [0x45, 0x31, 0xe4] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (.empty _))

private theorem at4420 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4420 0x4424 :=
  coveredSite p 0x4420 0x4424 [0x83, 0x3c, 0x98, 0x01] ReadAlu.Form g.read
    (compareMem (.sib 0 (some 3) 2 .none) 4 4
      (fun _ => ⟨_, .cmp_m32_imm8 (.sib 0 (some 3) 2 .none) (by decide) (by decide) (by decide) 0x1,
        .cfZf rfl rfl⟩) rfl rfl (by decide))

private theorem at4424 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4424 0x442a :=
  coveredSite p 0x4424 0x442a [0x0f, 0x85, 0xaa, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 5 0x1aa
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at442a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x442a 0x442d :=
  coveredSite p 0x442a 0x442d [0x49, 0x89, 0xf5] RegMove.form g.move
    (move (.mov_r64_r64 0x49 0xf5 (by decide) (by decide)) (by decide))

private theorem at442d (g : Rules) (p : Horizon r k t) : SiteRange r t 0x442d 0x4430 :=
  coveredSite p 0x442d 0x4430 [0x45, 0x31, 0xe4] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (.empty _))

private theorem at4430 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4430 0x4435 :=
  coveredSite p 0x4430 0x4435 [0xba, 0x50, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32 0xba (by decide) 0x50) (by decide))

private theorem at4435 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4435 0x4438 :=
  coveredSite p 0x4435 0x4438 [0x48, 0x89, 0xf7] RegMove.form g.move
    (move (.mov_r64_r64 0x48 0xf7 (by decide) (by decide)) (by decide))

private theorem at4438 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4438 0x443a :=
  coveredSite p 0x4438 0x443a [0x31, 0xf6] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32 0xf6 (by decide)) (.empty _))

private theorem at443a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x443a 0x443f :=
  coveredSite p 0x443a 0x443f [0xe8, 0x43, 0xbc, 0xff, 0xff] callForm g.call
    (directCall 0xffffbc43 rfl (by decide) rfl rfl)

private theorem at443f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x443f 0x4446 :=
  coveredSite p 0x443f 0x4446 [0x48, 0x8d, 0x35, 0x0a, 0x33, 0x8a, 0x00] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x8a330a) (by decide) (by decide) (by decide)) (by decide))

private theorem at4446 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4446 0x444a :=
  coveredSite p 0x4446 0x444a [0x48, 0x8b, 0x45, 0xc8] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at444a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x444a 0x444e :=
  coveredSite p 0x444a 0x444e [0x44, 0x8d, 0x78, 0x01] RegMove.form g.move
    (move (.lea_r32_rex 0x44 (by decide) 7 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide))

private theorem at444e (g : Rules) (p : Horizon r k t) : SiteRange r t 0x444e 0x4453 :=
  coveredSite p 0x444e 0x4453 [0x44, 0x3b, 0x7c, 0x9e, 0x04] ReadAlu.Form g.read
    (compareMem (.sib 6 (some 3) 2 (.d8 0x4)) 5 4
      (fun _ => ⟨_, .cmp_r32_m32_rex 0x44 (by decide) 7 (.sib 6 (some 3) 2 (.d8 0x4)) (by decide) (by decide) (by decide),
        .cfZf rfl rfl⟩) rfl rfl (by decide))

private theorem at4453 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4453 0x4459 :=
  coveredSite p 0x4453 0x4459 [0x0f, 0x83, 0x7b, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 3 0x17b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4459 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4459 0x445d :=
  coveredSite p 0x4459 0x445d [0x48, 0x8d, 0x04, 0x9e] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 6 (some 3) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at445d (g : Rules) (p : Horizon r k t) : SiteRange r t 0x445d 0x4461 :=
  coveredSite p 0x445d 0x4461 [0x48, 0x83, 0xc0, 0x04] regAluForm g.alu
    (arithmetic (.add_r64_imm8 0x48 0xc0 0x4 (by decide) (by decide) (by decide)) (by decide))

private theorem at4461 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4461 0x4465 :=
  coveredSite p 0x4461 0x4465 [0x48, 0x89, 0x45, 0xb0] movStoreForm g.wordStore
    (wordStore 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4465 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4465 0x4468 :=
  coveredSite p 0x4465 0x4468 [0x45, 0x31, 0xe4] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (.empty _))

private theorem at4468 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4468 0x446f :=
  coveredSite p 0x4468 0x446f [0x4c, 0x8d, 0x35, 0x01, 0x33, 0x9e, 0x00] RegMove.form g.move
    (move (.lea_r64 0x4c (by decide) 6 (.rip 0x9e3301) (by decide) (by decide) (by decide)) (by decide))

private theorem at446f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x446f 0x4473 :=
  coveredSite p 0x446f 0x4473 [0x4c, 0x89, 0x6d, 0xb8] movStoreForm g.wordStore
    (wordStore 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4473 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4473 0x4477 :=
  coveredSite p 0x4473 0x4477 [0x4c, 0x89, 0x65, 0xd0] movStoreForm g.wordStore
    (wordStore 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4477 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4477 0x447a :=
  coveredSite p 0x4477 0x447a [0x44, 0x89, 0xf8] RegMove.form g.move
    (move (.mov_r32_r32_rex 0x44 0xf8 (by decide) (by decide)) (by decide))

private theorem at447a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x447a 0x447e :=
  coveredSite p 0x447a 0x447e [0x48, 0x8d, 0x04, 0x80] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at447e (g : Rules) (p : Horizon r k t) : SiteRange r t 0x447e 0x4482 :=
  coveredSite p 0x447e 0x4482 [0x48, 0x89, 0x45, 0xc0] movStoreForm g.wordStore
    (wordStore 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4482 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4482 0x4486 :=
  coveredSite p 0x4482 0x4486 [0x4c, 0x8d, 0x24, 0x86] RegMove.form g.move
    (move (.lea_r64 0x4c (by decide) 4 (.sib 6 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at4486 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4486 0x448a :=
  coveredSite p 0x4486 0x448a [0x49, 0x83, 0xc4, 0x08] regAluForm g.alu
    (arithmetic (.add_r64_imm8 0x49 0xc4 0x8 (by decide) (by decide) (by decide)) (by decide))

private theorem at448a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x448a 0x4490 :=
  coveredSite p 0x448a 0x4490 [0x4c, 0x8d, 0x2d, 0x5f, 0x4e, 0x02, 0x00] RegMove.form g.move
    (move (.lea_r64 0x4c (by decide) 5 (.rip 0x24e5f) (by decide) (by decide) (by decide)) (by decide))

theorem decodeRange (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4386 0x4490 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4386 g p)
              (at438a g p))
            (SiteRange.join
              (at438e g p)
              (at4391 g p)))
          (SiteRange.join
            (SiteRange.join
              (at4393 g p)
              (at4397 g p))
            (SiteRange.join
              (at4399 g p)
              (SiteRange.join
                (at439a g p)
                (at439d g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at43a0 g p)
              (at43a2 g p))
            (SiteRange.join
              (at43a7 g p)
              (SiteRange.join
                (at43ab g p)
                (at43b0 g p))))
          (SiteRange.join
            (SiteRange.join
              (at43b3 g p)
              (at43b7 g p))
            (SiteRange.join
              (at43bb g p)
              (SiteRange.join
                (at43bd g p)
                (at43c0 g p))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at43c3 g p)
              (at43c5 g p))
            (SiteRange.join
              (at43c9 g p)
              (SiteRange.join
                (at43cd g p)
                (at43cf g p))))
          (SiteRange.join
            (SiteRange.join
              (at43d2 g p)
              (at43d5 g p))
            (SiteRange.join
              (at43d7 g p)
              (SiteRange.join
                (at43db g p)
                (at43df g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at43e1 g p)
              (at43e4 g p))
            (SiteRange.join
              (at43e7 g p)
              (SiteRange.join
                (at43ea g p)
                (at43ec g p))))
          (SiteRange.join
            (SiteRange.join
              (at43ee g p)
              (at43f0 g p))
            (SiteRange.join
              (at43f5 g p)
              (SiteRange.join
                (at43f7 g p)
                (at43f9 g p)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at43fa g p)
              (at43fb g p))
            (SiteRange.join
              (at43fc g p)
              (SiteRange.join
                (at43ff g p)
                (at4401 g p))))
          (SiteRange.join
            (SiteRange.join
              (at4403 g p)
              (at4405 g p))
            (SiteRange.join
              (at4407 g p)
              (SiteRange.join
                (at4408 g p)
                (at440c g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4410 g p)
              (at4412 g p))
            (SiteRange.join
              (at4416 g p)
              (SiteRange.join
                (at441d g p)
                (at4420 g p))))
          (SiteRange.join
            (SiteRange.join
              (at4424 g p)
              (at442a g p))
            (SiteRange.join
              (at442d g p)
              (SiteRange.join
                (at4430 g p)
                (at4435 g p))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4438 g p)
              (at443a g p))
            (SiteRange.join
              (at443f g p)
              (SiteRange.join
                (at4446 g p)
                (at444a g p))))
          (SiteRange.join
            (SiteRange.join
              (at444e g p)
              (at4453 g p))
            (SiteRange.join
              (at4459 g p)
              (SiteRange.join
                (at445d g p)
                (at4461 g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4465 g p)
              (at4468 g p))
            (SiteRange.join
              (at446f g p)
              (SiteRange.join
                (at4473 g p)
                (at4477 g p))))
          (SiteRange.join
            (SiteRange.join
              (at447a g p)
              (at447e g p))
            (SiteRange.join
              (at4482 g p)
              (SiteRange.join
                (at4486 g p)
                (at448a g p)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230
