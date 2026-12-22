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

private theorem at4231 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4231 0x4236 :=
  coveredSite p 0x4231 0x4236 [0xe9, 0x16, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jmp32 0x116 (by rw [ip]; decide)) rfl)

private theorem at4236 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4236 0x423c :=
  coveredSite p 0x4236 0x423c [0x41, 0xbe, 0x0c, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0xc) (by decide))

private theorem at423c (g : Rules) (p : Horizon r k t) : SiteRange r t 0x423c 0x4241 :=
  coveredSite p 0x423c 0x4241 [0xe9, 0x0b, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jmp32 0x10b (by rw [ip]; decide)) rfl)

private theorem at4241 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4241 0x4245 :=
  coveredSite p 0x4241 0x4245 [0x48, 0x8b, 0x43, 0x08] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4245 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4245 0x4249 :=
  coveredSite p 0x4245 0x4249 [0x48, 0x8b, 0x4b, 0x10] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 1 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4249 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4249 0x424c :=
  coveredSite p 0x4249 0x424c [0x48, 0x39, 0xc8] regAluForm g.alu
    (arithmetic (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide)) (by decide))

private theorem at424c (g : Rules) (p : Horizon r k t) : SiteRange r t 0x424c 0x4252 :=
  coveredSite p 0x424c 0x4252 [0x0f, 0x84, 0x22, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 4 0x122
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4252 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4252 0x4255 :=
  coveredSite p 0x4252 0x4255 [0x80, 0x38, 0x5c] ReadAlu.Form g.read
    (compareMem (.base 0 .none) 3 1
      (fun _ => ⟨_, .cmp_m8_imm8 (.base 0 .none) (by decide) (by decide) (by decide) 0x5c,
        .cfZf rfl rfl⟩) rfl rfl (by decide))

private theorem at4255 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4255 0x425b :=
  coveredSite p 0x4255 0x425b [0x0f, 0x85, 0x19, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 5 0x119
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at425b (g : Rules) (p : Horizon r k t) : SiteRange r t 0x425b 0x425f :=
  coveredSite p 0x425b 0x425f [0x48, 0x8d, 0x50, 0x01] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide))

private theorem at425f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x425f 0x4263 :=
  coveredSite p 0x425f 0x4263 [0x48, 0x89, 0x53, 0x08] movStoreForm g.wordStore
    (wordStore 0x48 (by decide) 2 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4263 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4263 0x4266 :=
  coveredSite p 0x4263 0x4266 [0x48, 0x39, 0xca] regAluForm g.alu
    (arithmetic (.cmp_r64_r64 0x48 0xca (by decide) (by decide)) (by decide))

private theorem at4266 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4266 0x426c :=
  coveredSite p 0x4266 0x426c [0x0f, 0x84, 0x08, 0x01, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 4 0x108
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at426c (g : Rules) (p : Horizon r k t) : SiteRange r t 0x426c 0x426f :=
  coveredSite p 0x426c 0x426f [0x80, 0x3a, 0x75] ReadAlu.Form g.read
    (compareMem (.base 2 .none) 3 1
      (fun _ => ⟨_, .cmp_m8_imm8 (.base 2 .none) (by decide) (by decide) (by decide) 0x75,
        .cfZf rfl rfl⟩) rfl rfl (by decide))

private theorem at426f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x426f 0x4275 :=
  coveredSite p 0x426f 0x4275 [0x0f, 0x85, 0xff, 0x00, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 5 0xff
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4275 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4275 0x4279 :=
  coveredSite p 0x4275 0x4279 [0x48, 0x83, 0xc0, 0x02] regAluForm g.alu
    (arithmetic (.add_r64_imm8 0x48 0xc0 0x2 (by decide) (by decide) (by decide)) (by decide))

private theorem at4279 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4279 0x427d :=
  coveredSite p 0x4279 0x427d [0x48, 0x89, 0x43, 0x08] movStoreForm g.wordStore
    (wordStore 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at427d (g : Rules) (p : Horizon r k t) : SiteRange r t 0x427d 0x4280 :=
  coveredSite p 0x427d 0x4280 [0x48, 0x89, 0xdf] RegMove.form g.move
    (move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))

private theorem at4280 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4280 0x4284 :=
  coveredSite p 0x4280 0x4284 [0x48, 0x8d, 0x75, 0xd0] RegMove.form g.move
    (move (.lea_r64 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) (by decide))

private theorem at4284 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4284 0x4289 :=
  coveredSite p 0x4284 0x4289 [0xe8, 0xfd, 0x00, 0x00, 0x00] callForm g.call
    (directCall 0xfd rfl (by decide) rfl rfl)

private theorem at4289 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4289 0x428b :=
  coveredSite p 0x4289 0x428b [0x85, 0xc0] regLogicForm g.logic
    (logic (fun _ => .test_r32_r32 0xc0 (by decide)) (.zf rfl))

private theorem at428b (g : Rules) (p : Horizon r k t) : SiteRange r t 0x428b 0x4291 :=
  coveredSite p 0x428b 0x4291 [0x0f, 0x84, 0xe3, 0x00, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 4 0xe3
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4291 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4291 0x4294 :=
  coveredSite p 0x4291 0x4294 [0x8b, 0x45, 0xd0] loadForm g.load
    (load (.r32Low 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at4294 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4294 0x4299 :=
  coveredSite p 0x4294 0x4299 [0x3d, 0x00, 0xdc, 0x00, 0x00] regAluForm g.alu
    (arithmetic (.cmp_eax_imm32 0xdc00) (by decide))

private theorem at4299 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4299 0x429f :=
  coveredSite p 0x4299 0x429f [0x0f, 0x82, 0xd5, 0x00, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 2 0xd5
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at429f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x429f 0x42a4 :=
  coveredSite p 0x429f 0x42a4 [0x3d, 0x00, 0xe0, 0x00, 0x00] regAluForm g.alu
    (arithmetic (.cmp_eax_imm32 0xe000) (by decide))

private theorem at42a4 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42a4 0x42aa :=
  coveredSite p 0x42a4 0x42aa [0x0f, 0x83, 0xca, 0x00, 0x00, 0x00] jumpForm g.jump
    (branch (fun _ ip => .jcc32 3 0xca
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at42aa (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42aa 0x42ae :=
  coveredSite p 0x42aa 0x42ae [0x41, 0xc1, 0xe6, 0x0a] regLogicForm g.logic
    (logic (fun _ => .shl_r32_imm8_rex 0x41 0xe6 0xa (by decide) (by decide) (by decide)) (.empty _))

private theorem at42ae (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42ae 0x42b1 :=
  coveredSite p 0x42ae 0x42b1 [0x41, 0x01, 0xc6] regAluForm g.alu
    (arithmetic (.add_r32_r32_rex 0x41 0xc6 (by decide) (by decide)) (by decide))

private theorem at42b1 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42b1 0x42b8 :=
  coveredSite p 0x42b1 0x42b8 [0x41, 0x81, 0xc6, 0x00, 0x24, 0xa0, 0xfc] regAluForm g.alu
    (arithmetic (.add_r32_imm32_rex 0x41 0xc6 0xfca02400 (by decide) (by decide) (by decide)) (by decide))

private theorem at42b8 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42b8 0x42bc :=
  coveredSite p 0x42b8 0x42bc [0x44, 0x89, 0x75, 0xd4] storeForm g.store
    (store (.mov_m32_r32 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at42bc (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42bc 0x42bf :=
  coveredSite p 0x42bc 0x42bf [0x4c, 0x89, 0xfe] RegMove.form g.move
    (move (.mov_r64_r64 0x4c 0xfe (by decide) (by decide)) (by decide))

private theorem at42bf (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42bf 0x42c9 :=
  coveredSite p 0x42bf 0x42c9 [0x48, 0xbf, 0x01, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04] RegMove.form g.move
    (move (.mov_r64_imm64 0x48 0xbf (by decide) (by decide) 0x400000000002001) (by decide))

private theorem at42c9 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42c9 0x42ce :=
  coveredSite p 0x42c9 0x42ce [0xb9, 0xe0, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32 0xb9 (by decide) 0xe0) (by decide))

private theorem at42ce (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42ce 0x42d2 :=
  coveredSite p 0x42ce 0x42d2 [0x41, 0xc1, 0xee, 0x12] regLogicForm g.logic
    (logic (fun _ => .shr_r32_imm8_rex 0x41 0xee 0x12 (by decide) (by decide) (by decide)) (.empty _))

private theorem at42d2 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42d2 0x42d6 :=
  coveredSite p 0x42d2 0x42d6 [0x41, 0x80, 0xce, 0xf0] regLogicForm g.logic
    (logic (fun _ => .or_r8_imm8_rex 0x41 0xce 0xf0 (by decide) (by decide) (by decide)) (.empty _))

private theorem at42d6 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42d6 0x42da :=
  coveredSite p 0x42d6 0x42da [0x45, 0x88, 0x75, 0x00] storeForm g.store
    (store (.mov_m8_r8_rex 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at42da (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42da 0x42dd :=
  coveredSite p 0x42da 0x42dd [0x49, 0xff, 0xc5] regAluForm g.alu
    (incDec (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)) (by decide))

private theorem at42dd (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42dd 0x42e1 :=
  coveredSite p 0x42dd 0x42e1 [0x44, 0x8b, 0x75, 0xd4] loadForm g.load
    (load (.r32Rex 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at42e1 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42e1 0x42e8 :=
  coveredSite p 0x42e1 0x42e8 [0x41, 0x81, 0xfe, 0x00, 0x08, 0x00, 0x00] regAluForm g.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0x800 (by decide) (by decide) (by decide)) (by decide))

private theorem at42e8 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42e8 0x42ea :=
  coveredSite p 0x42e8 0x42ea [0x72, 0x25] jumpForm g.jump
    (branch (fun _ ip => .jcc8 2 0x25
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at42ea (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42ea 0x42f1 :=
  coveredSite p 0x42ea 0x42f1 [0x41, 0x81, 0xfe, 0x00, 0x00, 0x01, 0x00] regAluForm g.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0x10000 (by decide) (by decide) (by decide)) (by decide))

private theorem at42f1 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42f1 0x42f6 :=
  coveredSite p 0x42f1 0x42f6 [0xb8, 0x80, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32 0xb8 (by decide) 0x80) (by decide))

private theorem at42f6 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42f6 0x42f9 :=
  coveredSite p 0x42f6 0x42f9 [0x0f, 0x42, 0xc1] condForm g.cond
    (condition (cc := 2) (.cmov32 0xc1 (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide) rfl)

private theorem at42f9 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42f9 0x42fd :=
  coveredSite p 0x42f9 0x42fd [0x41, 0xc1, 0xee, 0x0c] regLogicForm g.logic
    (logic (fun _ => .shr_r32_imm8_rex 0x41 0xee 0xc (by decide) (by decide) (by decide)) (.empty _))

private theorem at42fd (g : Rules) (p : Horizon r k t) : SiteRange r t 0x42fd 0x4301 :=
  coveredSite p 0x42fd 0x4301 [0x41, 0x83, 0xe6, 0x3f] regLogicForm g.logic
    (logic (fun _ => .and_r32_imm8_rex 0x41 0xe6 0x3f (by decide) (by decide) (by decide)) (.empty _))

private theorem at4301 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4301 0x4304 :=
  coveredSite p 0x4301 0x4304 [0x41, 0x09, 0xc6] regLogicForm g.logic
    (logic (fun _ => .or_r32_r32_rex 0x41 0xc6 (by decide) (by decide)) (.empty _))

private theorem at4304 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4304 0x4308 :=
  coveredSite p 0x4304 0x4308 [0x45, 0x88, 0x75, 0x00] storeForm g.store
    (store (.mov_m8_r8_rex 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at4308 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4308 0x430b :=
  coveredSite p 0x4308 0x430b [0x49, 0xff, 0xc5] regAluForm g.alu
    (incDec (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)) (by decide))

private theorem at430b (g : Rules) (p : Horizon r k t) : SiteRange r t 0x430b 0x430f :=
  coveredSite p 0x430b 0x430f [0x44, 0x8b, 0x75, 0xd4] loadForm g.load
    (load (.r32Rex 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at430f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x430f 0x4316 :=
  coveredSite p 0x430f 0x4316 [0x41, 0x81, 0xfe, 0x80, 0x00, 0x00, 0x00] regAluForm g.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0x80 (by decide) (by decide) (by decide)) (by decide))

private theorem at4316 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4316 0x4318 :=
  coveredSite p 0x4316 0x4318 [0x72, 0x34] jumpForm g.jump
    (branch (fun _ ip => .jcc8 2 0x34
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4318 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4318 0x431a :=
  coveredSite p 0x4318 0x431a [0x31, 0xc0] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (.empty _))

private theorem at431a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x431a 0x4321 :=
  coveredSite p 0x431a 0x4321 [0x41, 0x81, 0xfe, 0x00, 0x08, 0x00, 0x00] regAluForm g.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0x800 (by decide) (by decide) (by decide)) (by decide))

private theorem at4321 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4321 0x4324 :=
  coveredSite p 0x4321 0x4324 [0x0f, 0x92, 0xc0] condForm g.cond
    (condition (cc := 2) (.set8 0xc0 (by decide) (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide) rfl)

private theorem at4324 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4324 0x4327 :=
  coveredSite p 0x4324 0x4327 [0xc1, 0xe0, 0x06] regLogicForm g.logic
    (logic (fun _ => .shl_r32_imm8 0xe0 0x6 (by decide) (by decide)) (.empty _))

private theorem at4327 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4327 0x432b :=
  coveredSite p 0x4327 0x432b [0x41, 0xc1, 0xee, 0x06] regLogicForm g.logic
    (logic (fun _ => .shr_r32_imm8_rex 0x41 0xee 0x6 (by decide) (by decide) (by decide)) (.empty _))

private theorem at432b (g : Rules) (p : Horizon r k t) : SiteRange r t 0x432b 0x432f :=
  coveredSite p 0x432b 0x432f [0x41, 0x83, 0xe6, 0x3f] regLogicForm g.logic
    (logic (fun _ => .and_r32_imm8_rex 0x41 0xe6 0x3f (by decide) (by decide) (by decide)) (.empty _))

private theorem at432f (g : Rules) (p : Horizon r k t) : SiteRange r t 0x432f 0x4332 :=
  coveredSite p 0x432f 0x4332 [0x41, 0x09, 0xc6] regLogicForm g.logic
    (logic (fun _ => .or_r32_r32_rex 0x41 0xc6 (by decide) (by decide)) (.empty _))

private theorem at4332 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4332 0x4336 :=
  coveredSite p 0x4332 0x4336 [0x41, 0x80, 0xce, 0x80] regLogicForm g.logic
    (logic (fun _ => .or_r8_imm8_rex 0x41 0xce 0x80 (by decide) (by decide) (by decide)) (.empty _))

private theorem at4336 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4336 0x433a :=
  coveredSite p 0x4336 0x433a [0x45, 0x88, 0x75, 0x00] storeForm g.store
    (store (.mov_m8_r8_rex 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at433a (g : Rules) (p : Horizon r k t) : SiteRange r t 0x433a 0x433d :=
  coveredSite p 0x433a 0x433d [0x49, 0xff, 0xc5] regAluForm g.alu
    (incDec (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)) (by decide))

private theorem at433d (g : Rules) (p : Horizon r k t) : SiteRange r t 0x433d 0x4341 :=
  coveredSite p 0x433d 0x4341 [0x44, 0x8b, 0x75, 0xd4] loadForm g.load
    (load (.r32Rex 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at4341 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4341 0x4345 :=
  coveredSite p 0x4341 0x4345 [0x41, 0x83, 0xe6, 0x3f] regLogicForm g.logic
    (logic (fun _ => .and_r32_imm8_rex 0x41 0xe6 0x3f (by decide) (by decide) (by decide)) (.empty _))

private theorem at4345 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4345 0x434c :=
  coveredSite p 0x4345 0x434c [0x41, 0x81, 0xce, 0x80, 0x00, 0x00, 0x00] regLogicForm g.logic
    (logic (fun _ => .or_r32_imm32_rex 0x41 0xce 0x80 (by decide) (by decide) (by decide)) (.empty _))

private theorem at434c (g : Rules) (p : Horizon r k t) : SiteRange r t 0x434c 0x4350 :=
  coveredSite p 0x434c 0x4350 [0x45, 0x88, 0x75, 0x00] storeForm g.store
    (store (.mov_m8_r8_rex 0x45 (by decide) 6 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide)) rfl rfl rfl)

private theorem at4350 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4350 0x4353 :=
  coveredSite p 0x4350 0x4353 [0x49, 0xff, 0xc5] regAluForm g.alu
    (incDec (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)) (by decide))

private theorem at4353 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4353 0x4357 :=
  coveredSite p 0x4353 0x4357 [0x48, 0x8b, 0x43, 0x08] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at4357 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4357 0x435b :=
  coveredSite p 0x4357 0x435b [0x48, 0x8b, 0x4b, 0x10] movLoadForm g.wordLoad
    (wordLoad 0x48 (by decide) 1 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide) rfl rfl)

private theorem at435b (g : Rules) (p : Horizon r k t) : SiteRange r t 0x435b 0x435e :=
  coveredSite p 0x435b 0x435e [0x48, 0x39, 0xc8] regAluForm g.alu
    (arithmetic (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide)) (by decide))

private theorem at435e (g : Rules) (p : Horizon r k t) : SiteRange r t 0x435e 0x4364 :=
  coveredSite p 0x435e 0x4364 [0x0f, 0x82, 0xa1, 0xfd, 0xff, 0xff] jumpForm g.jump
    (branch (fun _ ip => .jcc32 2 0xfffffda1
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)) rfl)

private theorem at4364 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4364 0x4367 :=
  coveredSite p 0x4364 0x4367 [0x45, 0x31, 0xe4] regLogicForm g.logic
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (.empty _))

private theorem at4367 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4367 0x4369 :=
  coveredSite p 0x4367 0x4369 [0xeb, 0x0b] jumpForm g.jump
    (branch (fun _ ip => .jmp8 0xb (by rw [ip]; decide)) rfl)

private theorem at4369 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4369 0x436e :=
  coveredSite p 0x4369 0x436e [0x41, 0xc6, 0x45, 0x00, 0x00] storeForm g.store
    (store (.mov_m8_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x0) rfl rfl rfl)

private theorem at436e (g : Rules) (p : Horizon r k t) : SiteRange r t 0x436e 0x4374 :=
  coveredSite p 0x436e 0x4374 [0x41, 0xbc, 0x01, 0x00, 0x00, 0x00] RegMove.form g.move
    (move (.mov_r32_imm32_rex 0x41 0xbc (by decide) (by decide) 0x1) (by decide))

private theorem at4374 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4374 0x4377 :=
  coveredSite p 0x4374 0x4377 [0x44, 0x89, 0xe0] RegMove.form g.move
    (move (.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide)) (by decide))

private theorem at4377 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4377 0x437b :=
  coveredSite p 0x4377 0x437b [0x48, 0x83, 0xc4, 0x08] regAluForm g.alu
    (arithmetic (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)) (by decide))

private theorem at437b (g : Rules) (p : Horizon r k t) : SiteRange r t 0x437b 0x437c :=
  coveredSite p 0x437b 0x437c [0x5b] stackForm g.stack
    (stack (fun s a => .pop 0x5b (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at437c (g : Rules) (p : Horizon r k t) : SiteRange r t 0x437c 0x437e :=
  coveredSite p 0x437c 0x437e [0x41, 0x5c] stackForm g.stack
    (stack (fun s a => .popRex 0x41 0x5c (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at437e (g : Rules) (p : Horizon r k t) : SiteRange r t 0x437e 0x4380 :=
  coveredSite p 0x437e 0x4380 [0x41, 0x5d] stackForm g.stack
    (stack (fun s a => .popRex 0x41 0x5d (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at4380 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4380 0x4382 :=
  coveredSite p 0x4380 0x4382 [0x41, 0x5e] stackForm g.stack
    (stack (fun s a => .popRex 0x41 0x5e (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at4382 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4382 0x4384 :=
  coveredSite p 0x4382 0x4384 [0x41, 0x5f] stackForm g.stack
    (stack (fun s a => .popRex 0x41 0x5f (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at4384 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4384 0x4385 :=
  coveredSite p 0x4384 0x4385 [0x5d] stackForm g.stack
    (stack (fun s a => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from a).perms.1) rfl)

private theorem at4385 (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4385 0x4386 :=
  coveredSite p 0x4385 0x4386 [0xc3] retForm g.ret
    (returnSite rfl rfl)

theorem quoteRange (g : Rules) (p : Horizon r k t) : SiteRange r t 0x4231 0x4386 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4231 g p)
              (at4236 g p))
            (SiteRange.join
              (at423c g p)
              (SiteRange.join
                (at4241 g p)
                (at4245 g p))))
          (SiteRange.join
            (SiteRange.join
              (at4249 g p)
              (at424c g p))
            (SiteRange.join
              (at4252 g p)
              (SiteRange.join
                (at4255 g p)
                (at425b g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at425f g p)
              (at4263 g p))
            (SiteRange.join
              (at4266 g p)
              (SiteRange.join
                (at426c g p)
                (at426f g p))))
          (SiteRange.join
            (SiteRange.join
              (at4275 g p)
              (SiteRange.join
                (at4279 g p)
                (at427d g p)))
            (SiteRange.join
              (at4280 g p)
              (SiteRange.join
                (at4284 g p)
                (at4289 g p))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at428b g p)
              (at4291 g p))
            (SiteRange.join
              (at4294 g p)
              (SiteRange.join
                (at4299 g p)
                (at429f g p))))
          (SiteRange.join
            (SiteRange.join
              (at42a4 g p)
              (at42aa g p))
            (SiteRange.join
              (at42ae g p)
              (SiteRange.join
                (at42b1 g p)
                (at42b8 g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at42bc g p)
              (at42bf g p))
            (SiteRange.join
              (at42c9 g p)
              (SiteRange.join
                (at42ce g p)
                (at42d2 g p))))
          (SiteRange.join
            (SiteRange.join
              (at42d6 g p)
              (SiteRange.join
                (at42da g p)
                (at42dd g p)))
            (SiteRange.join
              (at42e1 g p)
              (SiteRange.join
                (at42e8 g p)
                (at42ea g p)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at42f1 g p)
              (at42f6 g p))
            (SiteRange.join
              (at42f9 g p)
              (SiteRange.join
                (at42fd g p)
                (at4301 g p))))
          (SiteRange.join
            (SiteRange.join
              (at4304 g p)
              (at4308 g p))
            (SiteRange.join
              (at430b g p)
              (SiteRange.join
                (at430f g p)
                (at4316 g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4318 g p)
              (at431a g p))
            (SiteRange.join
              (at4321 g p)
              (SiteRange.join
                (at4324 g p)
                (at4327 g p))))
          (SiteRange.join
            (SiteRange.join
              (at432b g p)
              (SiteRange.join
                (at432f g p)
                (at4332 g p)))
            (SiteRange.join
              (at4336 g p)
              (SiteRange.join
                (at433a g p)
                (at433d g p))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4341 g p)
              (at4345 g p))
            (SiteRange.join
              (at434c g p)
              (SiteRange.join
                (at4350 g p)
                (at4353 g p))))
          (SiteRange.join
            (SiteRange.join
              (at4357 g p)
              (at435b g p))
            (SiteRange.join
              (at435e g p)
              (SiteRange.join
                (at4364 g p)
                (at4367 g p)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join
              (at4369 g p)
              (at436e g p))
            (SiteRange.join
              (at4374 g p)
              (SiteRange.join
                (at4377 g p)
                (at437b g p))))
          (SiteRange.join
            (SiteRange.join
              (at437c g p)
              (SiteRange.join
                (at437e g p)
                (at4380 g p)))
            (SiteRange.join
              (at4382 g p)
              (SiteRange.join
                (at4384 g p)
                (at4385 g p)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230
