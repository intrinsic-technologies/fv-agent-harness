import Harness.Proofs.HighPC3c80Compare
import Harness.Proofs.HighPC3c80Emit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3c80
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem site3f08 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f08 0x3f0c :=
  High.covered (i := 0x3f08) (b := 0x3f0c) (f := movLoadForm) (bytes := [0x48,0x8b,0x45,0xd0]) p rules.wordLoad
    (wordLoad 0x48 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f0c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f0c 0x3f14 :=
  High.covered (i := 0x3f0c) (b := 0x3f14) (f := RegMove.form) (bytes := [0x4c,0x8d,0x34,0x85,0x38,0xfe,0xff,0xff]) p rules.move
    (move (.lea_r64 0x4c (by decide) 6 (.abs (some 0) 2 0xfffffe38) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f14 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f14 0x3f17 :=
  High.covered (i := 0x3f14) (b := 0x3f17) (f := regAluForm) (bytes := [0x49,0x01,0xee]) p rules.alu
    (arithmetic (.add_r64_r64 0x49 0xee (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f17 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f17 0x3f19 :=
  High.covered (i := 0x3f17) (b := 0x3f19) (f := regLogicForm) (bytes := [0x31,0xc9]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3f17)))
      (fun _ => .xor_r32_r32 0xc9 (by decide)) (fun _ => FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f19 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f19 0x3f1c :=
  High.covered (i := 0x3f19) (b := 0x3f1c) (f := loadForm) (bytes := [0x41,0x8b,0x06]) p rules.load
    (load (.r32Rex 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f1c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f1c 0x3f1e :=
  High.covered (i := 0x3f1c) (b := 0x3f1e) (f := regLogicForm) (bytes := [0xd3,0xe8]) p rules.logic
    (fun _ _ _ _ => ⟨(0#64).getLsbD,⟨_,.shr_r32_cl 0xe8 (by decide) (by decide),FlagSet.empty _⟩,FlagSet.empty _⟩)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f1e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f1e 0x3f21 :=
  High.covered (i := 0x3f1e) (b := 0x3f21) (f := storeForm) (bytes := [0x41,0x88,0x07]) p rules.store
    (store (.mov_m8_r8_rex 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f21 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f21 0x3f24 :=
  High.covered (i := 0x3f21) (b := 0x3f24) (f := regAluForm) (bytes := [0x49,0xff,0xc7]) p rules.alu
    (arithmetic (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f24 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f24 0x3f27 :=
  High.covered (i := 0x3f24) (b := 0x3f27) (f := regAluForm) (bytes := [0x83,0xc1,0x08]) p rules.alu
    (arithmetic (.add_r32_imm8 0xc1 0x8 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f27 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f27 0x3f2a :=
  High.covered (i := 0x3f27) (b := 0x3f2a) (f := regAluForm) (bytes := [0x83,0xf9,0x20]) p rules.alu
    (arithmetic (.cmp_r32_imm8 0xf9 0x20 (by decide) (by decide)) (FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f2a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f2a 0x3f2c :=
  High.covered (i := 0x3f2a) (b := 0x3f2c) (f := jumpForm) (bytes := [0x75,0xed]) p rules.branch
    (branch (fun _ ip => .jcc8 5 0xed (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f2c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f2c 0x3f30 :=
  High.covered (i := 0x3f2c) (b := 0x3f30) (f := movLoadForm) (bytes := [0x48,0x8b,0x45,0xd0]) p rules.wordLoad
    (wordLoad 0x48 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f30 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f30 0x3f37 :=
  High.covered (i := 0x3f30) (b := 0x3f37) (f := loadForm) (bytes := [0x8b,0x84,0x85,0x30,0xfe,0xff,0xff]) p rules.load
    (load (.r32Low 0 (.sib 5 (some 0) 2 (.d32 0xfffffe30)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f37 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f37 0x3f3b :=
  High.covered (i := 0x3f37) (b := 0x3f3b) (f := RegMove.form) (bytes := [0x48,0x8d,0x04,0x80]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f3b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f3b 0x3f40 :=
  High.covered (i := 0x3f3b) (b := 0x3f40) (f := loadForm) (bytes := [0x41,0x8b,0x74,0x84,0x0c]) p rules.load
    (load (.r32Rex 0x41 (by decide) 6 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f40 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f40 0x3f47 :=
  High.covered (i := 0x3f40) (b := 0x3f47) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0x29, 0x38, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3829) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f47 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f47 0x3f4a :=
  High.covered (i := 0x3f47) (b := 0x3f4a) (f := regAluForm) (bytes := [0x48,0x01,0xc6]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc6 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f4a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f4a 0x3f4d :=
  High.covered (i := 0x3f4a) (b := 0x3f4d) (f := loadForm) (bytes := [0x41,0x8b,0x16]) p rules.load
    (load (.r32Rex 0x41 (by decide) 2 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f4d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f4d 0x3f50 :=
  High.covered (i := 0x3f4d) (b := 0x3f50) (f := RegMove.form) (bytes := [0x4c,0x89,0xff]) p rules.move
    (move (.mov_r64_r64 0x4c 0xff (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f50 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f50 0x3f55 :=
  High.covered (i := 0x3f50) (b := 0x3f55) (f := callForm) (bytes := [0xe8,0xca,0xc0,0xff,0xff]) p rules.call
    (call 0xffffc0ca rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f55 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f55 0x3f58 :=
  High.covered (i := 0x3f55) (b := 0x3f58) (f := loadForm) (bytes := [0x41,0x8b,0x06]) p rules.load
    (load (.r32Rex 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f58 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f58 0x3f5b :=
  High.covered (i := 0x3f58) (b := 0x3f5b) (f := regAluForm) (bytes := [0x4c,0x01,0xf8]) p rules.alu
    (arithmetic (.add_r64_r64 0x4c 0xf8 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f5b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f5b 0x3f5e :=
  High.covered (i := 0x3f5b) (b := 0x3f5e) (f := RegMove.form) (bytes := [0x49,0x89,0xc7]) p rules.move
    (move (.mov_r64_r64 0x49 0xc7 (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f5e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f5e 0x3f61 :=
  High.covered (i := 0x3f5e) (b := 0x3f61) (f := regAluForm) (bytes := [0x49,0xff,0xc5]) p rules.alu
    (arithmetic (.inc_r64 0x49 0xc5 (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f61 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f61 0x3f67 :=
  High.covered (i := 0x3f61) (b := 0x3f67) (f := loadForm) (bytes := [0x8b,0x85,0x20,0xfe,0xff,0xff]) p rules.load
    (load (.r32Low 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f67 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f67 0x3f6a :=
  High.covered (i := 0x3f67) (b := 0x3f6a) (f := regAluForm) (bytes := [0x49,0x39,0xc5]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x49 0xc5 (by decide) (by decide)) (FlagSet.single (i := 0) rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f6a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f6a 0x3f70 :=
  High.covered (i := 0x3f6a) (b := 0x3f70) (f := jumpForm) (bytes := [0x0f,0x82,0x2b,0xff,0xff,0xff]) p rules.branch
    (branch (fun _ ip => .jcc32 2 0xffffff2b (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f70 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f70 0x3f77 :=
  High.covered (i := 0x3f70) (b := 0x3f77) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x3d, 0xf9, 0x37, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 7 (.rip 0x9e37f9) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f77 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f77 0x3f7b :=
  High.covered (i := 0x3f77) (b := 0x3f7b) (f := movLoadForm) (bytes := [0x48,0x8b,0x75,0x90]) p rules.wordLoad
    (wordLoad 0x48 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f7b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f7b 0x3f7f :=
  High.covered (i := 0x3f7b) (b := 0x3f7f) (f := movLoadForm) (bytes := [0x48,0x8b,0x55,0x98]) p rules.wordLoad
    (wordLoad 0x48 2 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f7f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f7f 0x3f84 :=
  High.covered (i := 0x3f7f) (b := 0x3f84) (f := callForm) (bytes := [0xe8,0x9b,0xc0,0xff,0xff]) p rules.call
    (call 0xffffc09b rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f84 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f84 0x3f88 :=
  High.covered (i := 0x3f84) (b := 0x3f88) (f := movLoadForm) (bytes := [0x48,0x8b,0x45,0xc0]) p rules.wordLoad
    (wordLoad 0x48 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f88 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f88 0x3f8e :=
  High.covered (i := 0x3f88) (b := 0x3f8e) (f := storeForm) (bytes := [0x89, 0x05, 0xe2, 0x37, 0xde, 0x00]) p rules.store
    (store (.mov_m32_r32_low 0 (.rip 0xde37e2) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f8e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f8e 0x3f91 :=
  High.covered (i := 0x3f8e) (b := 0x3f91) (f := loadForm) (bytes := [0x8b,0x45,0xc8]) p rules.load
    (load (.r32Low 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f91 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f91 0x3f97 :=
  High.covered (i := 0x3f91) (b := 0x3f97) (f := storeForm) (bytes := [0x89, 0x05, 0xdd, 0x37, 0xde, 0x00]) p rules.store
    (store (.mov_m32_r32_low 0 (.rip 0xde37dd) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f97 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f97 0x3f9d :=
  High.covered (i := 0x3f97) (b := 0x3f9d) (f := storeForm) (bytes := [0x89, 0x1d, 0xab, 0x37, 0x8a, 0x00]) p rules.store
    (store (.mov_m32_r32_low 3 (.rip 0x8a37ab) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f9d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f9d 0x3fa4 :=
  High.covered (i := 0x3f9d) (b := 0x3fa4) (f := loadForm) (bytes := [0x44,0x8b,0xbd,0x24,0xfe,0xff,0xff]) p rules.load
    (load (.r32Rex 0x44 (by decide) 7 (.base 5 (.d32 0xfffffe24)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fa4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fa4 0x3fa6 :=
  High.covered (i := 0x3fa4) (b := 0x3fa6) (f := jumpForm) (bytes := [0xeb,0x03]) p rules.branch
    (branch (fun _ ip => .jmp8 0x3 (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fa6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fa6 0x3fa9 :=
  High.covered (i := 0x3fa6) (b := 0x3fa9) (f := regLogicForm) (bytes := [0x45,0x31,0xff]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3fa6)))
      (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (fun _ => FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fa9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fa9 0x3fac :=
  High.covered (i := 0x3fa9) (b := 0x3fac) (f := RegMove.form) (bytes := [0x44,0x89,0xf8]) p rules.move
    (move (.mov_r32_r32_rex 0x44 0xf8 (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fac (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fac 0x3fb3 :=
  High.covered (i := 0x3fac) (b := 0x3fb3) (f := regAluForm) (bytes := [0x48,0x81,0xc4,0xb8,0x01,0x00,0x00]) p rules.alu
    (arithmetic (.add_r64_imm32 0x48 0xc4 0x1b8 (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fb3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fb3 0x3fb4 :=
  High.covered (i := 0x3fb3) (b := 0x3fb4) (f := stackForm) (bytes := [0x5b]) p rules.stack
    (pop (fun _ => .pop 0x5b (by decide)) rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fb4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fb4 0x3fb6 :=
  High.covered (i := 0x3fb4) (b := 0x3fb6) (f := stackForm) (bytes := [0x41,0x5c]) p rules.stack
    (pop (fun _ => .popRex 0x41 0x5c (by decide) (by decide)) rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fb6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fb6 0x3fb8 :=
  High.covered (i := 0x3fb6) (b := 0x3fb8) (f := stackForm) (bytes := [0x41,0x5d]) p rules.stack
    (pop (fun _ => .popRex 0x41 0x5d (by decide) (by decide)) rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fb8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fb8 0x3fba :=
  High.covered (i := 0x3fb8) (b := 0x3fba) (f := stackForm) (bytes := [0x41,0x5e]) p rules.stack
    (pop (fun _ => .popRex 0x41 0x5e (by decide) (by decide)) rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fba (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fba 0x3fbc :=
  High.covered (i := 0x3fba) (b := 0x3fbc) (f := stackForm) (bytes := [0x41,0x5f]) p rules.stack
    (pop (fun _ => .popRex 0x41 0x5f (by decide) (by decide)) rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fbc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fbc 0x3fbd :=
  High.covered (i := 0x3fbc) (b := 0x3fbd) (f := stackForm) (bytes := [0x5d]) p rules.stack
    (pop (fun _ => .pop 0x5d (by decide)) rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3fbd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3fbd 0x3fbe :=
  High.covered (i := 0x3fbd) (b := 0x3fbe) (f := retForm) (bytes := [0xc3]) p rules.ret
    (ret)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem finish (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f08 0x3fbe :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (site3f08 p rules)
            (SiteRange.join (site3f0c p rules) (site3f14 p rules)))
          (SiteRange.join
            (site3f17 p rules)
            (SiteRange.join (site3f19 p rules) (site3f1c p rules))))
        (SiteRange.join
          (SiteRange.join
            (site3f1e p rules)
            (SiteRange.join (site3f21 p rules) (site3f24 p rules)))
          (SiteRange.join
            (site3f27 p rules)
            (SiteRange.join (site3f2a p rules) (site3f2c p rules)))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (site3f30 p rules)
            (SiteRange.join (site3f37 p rules) (site3f3b p rules)))
          (SiteRange.join
            (site3f40 p rules)
            (SiteRange.join (site3f47 p rules) (site3f4a p rules))))
        (SiteRange.join
          (SiteRange.join
            (site3f4d p rules)
            (SiteRange.join (site3f50 p rules) (site3f55 p rules)))
          (SiteRange.join
            (site3f58 p rules)
            (SiteRange.join (site3f5b p rules) (site3f5e p rules))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (site3f61 p rules)
            (SiteRange.join (site3f67 p rules) (site3f6a p rules)))
          (SiteRange.join
            (site3f70 p rules)
            (SiteRange.join (site3f77 p rules) (site3f7b p rules))))
        (SiteRange.join
          (SiteRange.join
            (site3f7f p rules)
            (SiteRange.join (site3f84 p rules) (site3f88 p rules)))
          (SiteRange.join
            (site3f8e p rules)
            (SiteRange.join (site3f91 p rules) (site3f97 p rules)))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (site3f9d p rules)
            (SiteRange.join (site3fa4 p rules) (site3fa6 p rules)))
          (SiteRange.join
            (site3fa9 p rules)
            (SiteRange.join (site3fac p rules) (site3fb3 p rules))))
        (SiteRange.join
          (SiteRange.join
            (site3fb4 p rules)
            (SiteRange.join (site3fb6 p rules) (site3fb8 p rules)))
          (SiteRange.join
            (site3fba p rules)
            (SiteRange.join (site3fbc p rules) (site3fbd p rules))))))

theorem sitesOfRules (rules : Rules) : Sites := by
  intro r k t p _
  exact start.join ((comparisons p rules).join ((emission p rules).join (finish p rules)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3c80
