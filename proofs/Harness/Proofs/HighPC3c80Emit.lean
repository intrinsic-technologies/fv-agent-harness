import Harness.Proofs.HighPC3c80Step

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

private theorem site3ddc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ddc 0x3de3 :=
  High.covered (i := 0x3ddc) (b := 0x3de3) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x7c,0x36,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2367c) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3de3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3de3 0x3dea :=
  High.covered (i := 0x3de3) (b := 0x3dea) (f := RegMove.form) (bytes := [0x48,0x8d,0x95,0x20,0xfe,0xff,0xff]) p rules.move
    (move (.lea_r64 0x48 (by decide) 2 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dea (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dea 0x3def :=
  High.covered (i := 0x3dea) (b := 0x3def) (f := callForm) (bytes := [0xe8,0x3d,0x09,0x00,0x00]) p rules.call
    (call 0x93d rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3def (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3def 0x3df1 :=
  High.covered (i := 0x3def) (b := 0x3df1) (f := RegMove.form) (bytes := [0x89,0xc1]) p rules.move
    (move (.mov_r32_r32 0xc1 (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3df1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3df1 0x3df3 :=
  High.covered (i := 0x3df1) (b := 0x3df3) (f := regLogicForm) (bytes := [0x31,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3df1)))
      (fun _ => .xor_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3df3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3df3 0x3df5 :=
  High.covered (i := 0x3df3) (b := 0x3df5) (f := regLogicForm) (bytes := [0x85,0xc9]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3df3)))
      (fun _ => .test_r32_r32 0xc9 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3df5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3df5 0x3df8 :=
  High.covered (i := 0x3df5) (b := 0x3df8) (f := condForm) (bytes := [0x0f,0x95,0xc0]) p rules.condition
    (fun _ _ _ _ => ⟨knownAt (pcAt 0x3df5),
      ⟨5,.set8 0xc0 (by decide) (by decide),by unfold KnownCondition; decide,rfl⟩,FlagSet.empty _⟩)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3df8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3df8 0x3dfa :=
  High.covered (i := 0x3df8) (b := 0x3dfa) (f := jumpForm) (bytes := [0xeb,0x3c]) p rules.branch
    (branch (fun _ ip => .jmp8 0x3c (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dfa (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dfa 0x3dfc :=
  High.covered (i := 0x3dfa) (b := 0x3dfc) (f := regLogicForm) (bytes := [0x31,0xf6]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3dfa)))
      (fun _ => .xor_r32_r32 0xf6 (by decide)) (fun _ => FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dfc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dfc 0x3dfe :=
  High.covered (i := 0x3dfc) (b := 0x3dfe) (f := jumpForm) (bytes := [0xeb,0x21]) p rules.branch
    (branch (fun _ ip => .jmp8 0x21 (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dfe (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dfe 0x3e03 :=
  High.covered (i := 0x3dfe) (b := 0x3e03) (f := RegMove.form) (bytes := [0xbe,0x01,0x00,0x00,0x00]) p rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x1) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e03 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e03 0x3e05 :=
  High.covered (i := 0x3e03) (b := 0x3e05) (f := jumpForm) (bytes := [0xeb,0x1a]) p rules.branch
    (branch (fun _ ip => .jmp8 0x1a (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e05 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e05 0x3e0a :=
  High.covered (i := 0x3e05) (b := 0x3e0a) (f := RegMove.form) (bytes := [0xbe,0x02,0x00,0x00,0x00]) p rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x2) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e0a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e0a 0x3e0c :=
  High.covered (i := 0x3e0a) (b := 0x3e0c) (f := jumpForm) (bytes := [0xeb,0x13]) p rules.branch
    (branch (fun _ ip => .jmp8 0x13 (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e0c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e0c 0x3e11 :=
  High.covered (i := 0x3e0c) (b := 0x3e11) (f := RegMove.form) (bytes := [0xbe,0x03,0x00,0x00,0x00]) p rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x3) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e11 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e11 0x3e13 :=
  High.covered (i := 0x3e11) (b := 0x3e13) (f := jumpForm) (bytes := [0xeb,0x0c]) p rules.branch
    (branch (fun _ ip => .jmp8 0xc (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e13 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e13 0x3e18 :=
  High.covered (i := 0x3e13) (b := 0x3e18) (f := RegMove.form) (bytes := [0xbe,0x04,0x00,0x00,0x00]) p rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x4) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e18 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e18 0x3e1a :=
  High.covered (i := 0x3e18) (b := 0x3e1a) (f := jumpForm) (bytes := [0xeb,0x05]) p rules.branch
    (branch (fun _ ip => .jmp8 0x5 (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e1a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e1a 0x3e1f :=
  High.covered (i := 0x3e1a) (b := 0x3e1f) (f := RegMove.form) (bytes := [0xbe,0x05,0x00,0x00,0x00]) p rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x5) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e1f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e1f 0x3e26 :=
  High.covered (i := 0x3e1f) (b := 0x3e26) (f := RegMove.form) (bytes := [0x48,0x8d,0xbd,0x20,0xfe,0xff,0xff]) p rules.move
    (move (.lea_r64 0x48 (by decide) 7 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e26 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e26 0x3e2a :=
  High.covered (i := 0x3e26) (b := 0x3e2a) (f := movLoadForm) (bytes := [0x48,0x8b,0x55,0x80]) p rules.wordLoad
    (wordLoad 0x48 2 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e2a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e2a 0x3e31 :=
  High.covered (i := 0x3e2a) (b := 0x3e31) (f := movLoadForm) (bytes := [0x48,0x8b,0x8d,0x78,0xff,0xff,0xff]) p rules.wordLoad
    (wordLoad 0x48 1 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e31 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e31 0x3e36 :=
  High.covered (i := 0x3e31) (b := 0x3e36) (f := callForm) (bytes := [0xe8,0x80,0x0a,0x00,0x00]) p rules.call
    (call 0xa80 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e36 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e36 0x3e38 :=
  High.covered (i := 0x3e36) (b := 0x3e38) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3e36)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e38 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e38 0x3e3e :=
  High.covered (i := 0x3e38) (b := 0x3e3e) (f := jumpForm) (bytes := [0x0f,0x84,0x6b,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0x16b (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e3e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e3e 0x3e42 :=
  High.covered (i := 0x3e3e) (b := 0x3e42) (f := movLoadForm) (bytes := [0x48,0x8b,0x45,0xb8]) p rules.wordLoad
    (wordLoad 0x48 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e42 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e42 0x3e45 :=
  High.covered (i := 0x3e42) (b := 0x3e45) (f := regAluForm) (bytes := [0x83,0xf8,0x01]) p rules.alu
    (arithmetic (.cmp_r32_imm8 0xf8 0x1 (by decide) (by decide)) (FlagSet.single (i := 0) rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e45 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e45 0x3e48 :=
  High.covered (i := 0x3e45) (b := 0x3e48) (f := RegMove.form) (bytes := [0x8d,0x40,0x01]) p rules.move
    (move (.lea_r32 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e48 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e48 0x3e4b :=
  High.covered (i := 0x3e48) (b := 0x3e4b) (f := loadForm) (bytes := [0x8b,0x4d,0xd0]) p rules.load
    (load (.r32Low 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e4b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e4b 0x3e4f :=
  High.covered (i := 0x3e4b) (b := 0x3e4f) (f := RegMove.form) (bytes := [0x48,0x8d,0x0c,0x89]) p rules.move
    (move (.lea_r64 0x48 (by decide) 1 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e4f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e4f 0x3e52 :=
  High.covered (i := 0x3e4f) (b := 0x3e52) (f := loadForm) (bytes := [0x8b,0x75,0xc8]) p rules.load
    (load (.r32Low 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e52 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e52 0x3e55 :=
  High.covered (i := 0x3e52) (b := 0x3e55) (f := regSbbForm) (bytes := [0x83,0xde,0xff]) p rules.sbb
    (fun _ _ _ _ => ⟨regAluFlags false (knownAt (pcAt 0x3e52)),
      ⟨rfl,.sbb_r32_imm8 0xde 0xff (by decide) (by decide),fun _ h => h.2⟩,FlagSet.empty _⟩)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e55 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e55 0x3e58 :=
  High.covered (i := 0x3e55) (b := 0x3e58) (f := RegMove.form) (bytes := [0x4c,0x89,0xe2]) p rules.move
    (move (.mov_r64_r64 0x4c 0xe2 (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e58 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e58 0x3e5d :=
  High.covered (i := 0x3e58) (b := 0x3e5d) (f := ReadAlu.Form) (bytes := [0x41,0x03,0x74,0x8c,0x10]) p rules.read
    (read (am := (.sib 12 (some 1) 2 (.d8 0x10))) (len := 5)
      (fun _ => ⟨_,.add_r32_m32_rex 0x41 (by decide) 6 (.sib 12 (some 1) 2 (.d8 0x10)) (by decide) (by decide) (by decide),
        FlagSet.empty _⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e5d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e5d 0x3e62 :=
  High.covered (i := 0x3e5d) (b := 0x3e62) (f := ReadAlu.Form) (bytes := [0x41,0x2b,0x74,0x8c,0x0c]) p rules.read
    (read (am := (.sib 12 (some 1) 2 (.d8 0xc))) (len := 5)
      (fun _ => ⟨_,.sub_r32_m32_rex 0x41 (by decide) 6 (.sib 12 (some 1) 2 (.d8 0xc)) (by decide) (by decide) (by decide),
        FlagSet.empty _⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e62 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e62 0x3e65 :=
  High.covered (i := 0x3e62) (b := 0x3e65) (f := storeForm) (bytes := [0x89,0x75,0xc8]) p rules.store
    (store (.mov_m32_r32_low 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e65 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e65 0x3e6a :=
  High.covered (i := 0x3e65) (b := 0x3e6a) (f := loadForm) (bytes := [0x41,0x8b,0x4c,0x8c,0x04]) p rules.load
    (load (.r32Rex 0x41 (by decide) 1 (.sib 12 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e6a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e6a 0x3e6e :=
  High.covered (i := 0x3e6a) (b := 0x3e6e) (f := movStoreForm) (bytes := [0x48,0x89,0x45,0xb8]) p rules.wordStore
    (wordStore 0x48 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e6e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e6e 0x3e75 :=
  High.covered (i := 0x3e6e) (b := 0x3e75) (f := movLoadForm) (bytes := [0x48,0x8b,0x85,0x70,0xff,0xff,0xff]) p rules.wordLoad
    (wordLoad 0x48 0 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e75 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e75 0x3e78 :=
  High.covered (i := 0x3e75) (b := 0x3e78) (f := storeForm) (bytes := [0x89,0x4d,0xd0]) p rules.store
    (store (.mov_m32_r32_low 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e78 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e78 0x3e7a :=
  High.covered (i := 0x3e78) (b := 0x3e7a) (f := ReadAlu.Form) (bytes := [0x3b,0x08]) p rules.read
    (read (am := (.base 0 .none)) (len := 2)
      (fun _ => ⟨_,.cmp_r32_m32 1 (.base 0 .none) (by decide) (by decide) (by decide),
        FlagSet.single (i := 0) rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e7a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e7a 0x3e80 :=
  High.covered (i := 0x3e7a) (b := 0x3e80) (f := jumpForm) (bytes := [0x0f,0x82,0x26,0xfb,0xff,0xff]) p rules.branch
    (branch (fun _ ip => .jcc32 2 0xfffffb26 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e80 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e80 0x3e86 :=
  High.covered (i := 0x3e80) (b := 0x3e86) (f := loadForm) (bytes := [0x8b,0x85,0x20,0xfe,0xff,0xff]) p rules.load
    (load (.r32Low 0 (.base 5 (.d32 0xfffffe20)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e86 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e86 0x3e88 :=
  High.covered (i := 0x3e86) (b := 0x3e88) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3e86)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e88 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e88 0x3e8e :=
  High.covered (i := 0x3e88) (b := 0x3e8e) (f := jumpForm) (bytes := [0x0f,0x84,0x1b,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0x11b (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e8e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e8e 0x3e92 :=
  High.covered (i := 0x3e8e) (b := 0x3e92) (f := movLoadForm) (bytes := [0x4c,0x8b,0x7d,0x88]) p rules.wordLoad
    (wordLoad 0x4c 7 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e92 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e92 0x3e95 :=
  High.covered (i := 0x3e92) (b := 0x3e95) (f := storeForm) (bytes := [0x41,0x88,0x07]) p rules.store
    (store (.mov_m8_r8_rex 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e95 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e95 0x3e98 :=
  High.covered (i := 0x3e95) (b := 0x3e98) (f := regAluForm) (bytes := [0x49,0xff,0xc7]) p rules.alu
    (arithmetic (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e98 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e98 0x3e9b :=
  High.covered (i := 0x3e98) (b := 0x3e9b) (f := regLogicForm) (bytes := [0x45,0x31,0xed]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3e98)))
      (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)) (fun _ => FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3e9b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3e9b 0x3ea3 :=
  High.covered (i := 0x3e9b) (b := 0x3ea3) (f := RegMove.form) (bytes := [0x4a,0x8d,0x0c,0xad,0x00,0x00,0x00,0x00]) p rules.move
    (move (.lea_r64 0x4a (by decide) 1 (.abs (some 13) 2 0x0) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ea3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ea3 0x3ea6 :=
  High.covered (i := 0x3ea3) (b := 0x3ea6) (f := regAluForm) (bytes := [0x4c,0x01,0xe9]) p rules.alu
    (arithmetic (.add_r64_r64 0x4c 0xe9 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ea6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ea6 0x3ead :=
  High.covered (i := 0x3ea6) (b := 0x3ead) (f := loadForm) (bytes := [0x8a,0x84,0x8d,0x28,0xfe,0xff,0xff]) p rules.load
    (load (.r8 0 (.sib 5 (some 1) 2 (.d32 0xfffffe28)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ead (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ead 0x3eb0 :=
  High.covered (i := 0x3ead) (b := 0x3eb0) (f := storeForm) (bytes := [0x41,0x88,0x07]) p rules.store
    (store (.mov_m8_r8_rex 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3eb0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3eb0 0x3eb4 :=
  High.covered (i := 0x3eb0) (b := 0x3eb4) (f := movStoreForm) (bytes := [0x48,0x89,0x4d,0xd0]) p rules.wordStore
    (wordStore 0x48 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3eb4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3eb4 0x3ebc :=
  High.covered (i := 0x3eb4) (b := 0x3ebc) (f := ReadAlu.Form) (bytes := [0x83,0xbc,0x8d,0x2c,0xfe,0xff,0xff,0x00]) p rules.read
    (read (am := (.sib 5 (some 1) 2 (.d32 0xfffffe2c))) (len := 8)
      (fun _ => ⟨_,.cmp_m32_imm8 (.sib 5 (some 1) 2 (.d32 0xfffffe2c)) (by decide) (by decide) (by decide) 0x0,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ebc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ebc 0x3ebe :=
  High.covered (i := 0x3ebc) (b := 0x3ebe) (f := jumpForm) (bytes := [0x74,0x47]) p rules.branch
    (branch (fun _ ip => .jcc8 4 0x47 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ebe (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ebe 0x3ec2 :=
  High.covered (i := 0x3ebe) (b := 0x3ec2) (f := movLoadForm) (bytes := [0x48,0x8b,0x45,0xd0]) p rules.wordLoad
    (wordLoad 0x48 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ec2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ec2 0x3eca :=
  High.covered (i := 0x3ec2) (b := 0x3eca) (f := RegMove.form) (bytes := [0x4c,0x8d,0x34,0x85,0x2c,0xfe,0xff,0xff]) p rules.move
    (move (.lea_r64 0x4c (by decide) 6 (.abs (some 0) 2 0xfffffe2c) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3eca (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3eca 0x3ecd :=
  High.covered (i := 0x3eca) (b := 0x3ecd) (f := regAluForm) (bytes := [0x49,0x01,0xee]) p rules.alu
    (arithmetic (.add_r64_r64 0x49 0xee (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ecd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ecd 0x3ed1 :=
  High.covered (i := 0x3ecd) (b := 0x3ed1) (f := loadForm) (bytes := [0x41,0x8a,0x46,0x08]) p rules.load
    (load (.r8Rex 0x41 (by decide) 0 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ed1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ed1 0x3ed5 :=
  High.covered (i := 0x3ed1) (b := 0x3ed5) (f := RegMove.form) (bytes := [0x49,0x8d,0x7f,0x02]) p rules.move
    (move (.lea_r64 0x49 (by decide) 7 (.base 15 (.d8 0x2)) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ed5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ed5 0x3ed9 :=
  High.covered (i := 0x3ed5) (b := 0x3ed9) (f := storeForm) (bytes := [0x41,0x88,0x47,0x01]) p rules.store
    (store (.mov_m8_r8_rex 0x41 (by decide) 0 (.base 15 (.d8 0x1)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ed9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ed9 0x3edc :=
  High.covered (i := 0x3ed9) (b := 0x3edc) (f := loadForm) (bytes := [0x41,0x8b,0x06]) p rules.load
    (load (.r32Rex 0x41 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3edc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3edc 0x3ee0 :=
  High.covered (i := 0x3edc) (b := 0x3ee0) (f := RegMove.form) (bytes := [0x48,0x8d,0x04,0x80]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ee0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ee0 0x3ee5 :=
  High.covered (i := 0x3ee0) (b := 0x3ee5) (f := loadForm) (bytes := [0x41,0x8b,0x74,0x84,0x0c]) p rules.load
    (load (.r32Rex 0x41 (by decide) 6 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ee5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ee5 0x3eec :=
  High.covered (i := 0x3ee5) (b := 0x3eec) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0x84, 0x38, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3884) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3eec (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3eec 0x3eef :=
  High.covered (i := 0x3eec) (b := 0x3eef) (f := regAluForm) (bytes := [0x48,0x01,0xc6]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc6 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3eef (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3eef 0x3ef3 :=
  High.covered (i := 0x3eef) (b := 0x3ef3) (f := loadForm) (bytes := [0x41,0x8b,0x56,0x08]) p rules.load
    (load (.r32Rex 0x41 (by decide) 2 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ef3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ef3 0x3ef8 :=
  High.covered (i := 0x3ef3) (b := 0x3ef8) (f := callForm) (bytes := [0xe8,0x27,0xc1,0xff,0xff]) p rules.call
    (call 0xffffc127 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ef8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ef8 0x3efc :=
  High.covered (i := 0x3ef8) (b := 0x3efc) (f := loadForm) (bytes := [0x41,0x8b,0x46,0x08]) p rules.load
    (load (.r32Rex 0x41 (by decide) 0 (.base 14 (.d8 0x8)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3efc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3efc 0x3eff :=
  High.covered (i := 0x3efc) (b := 0x3eff) (f := regAluForm) (bytes := [0x49,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x49 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3eff (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3eff 0x3f03 :=
  High.covered (i := 0x3eff) (b := 0x3f03) (f := regAluForm) (bytes := [0x49,0x83,0xc7,0x02]) p rules.alu
    (arithmetic (.add_r64_imm8 0x49 0xc7 0x2 (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f03 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f03 0x3f05 :=
  High.covered (i := 0x3f03) (b := 0x3f05) (f := jumpForm) (bytes := [0xeb,0x03]) p rules.branch
    (branch (fun _ ip => .jmp8 0x3 (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3f05 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3f05 0x3f08 :=
  High.covered (i := 0x3f05) (b := 0x3f08) (f := regAluForm) (bytes := [0x49,0xff,0xc7]) p rules.alu
    (arithmetic (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem emission (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ddc 0x3f08 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3ddc p rules) (site3de3 p rules))
            (SiteRange.join (site3dea p rules) (site3def p rules)))
          (SiteRange.join
            (SiteRange.join (site3df1 p rules) (site3df3 p rules))
            (SiteRange.join
              (site3df5 p rules)
              (SiteRange.join (site3df8 p rules) (site3dfa p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3dfc p rules) (site3dfe p rules))
            (SiteRange.join (site3e03 p rules) (site3e05 p rules)))
          (SiteRange.join
            (SiteRange.join (site3e0a p rules) (site3e0c p rules))
            (SiteRange.join
              (site3e11 p rules)
              (SiteRange.join (site3e13 p rules) (site3e18 p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3e1a p rules) (site3e1f p rules))
            (SiteRange.join (site3e26 p rules) (site3e2a p rules)))
          (SiteRange.join
            (SiteRange.join (site3e31 p rules) (site3e36 p rules))
            (SiteRange.join
              (site3e38 p rules)
              (SiteRange.join (site3e3e p rules) (site3e42 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3e45 p rules) (site3e48 p rules))
            (SiteRange.join
              (site3e4b p rules)
              (SiteRange.join (site3e4f p rules) (site3e52 p rules))))
          (SiteRange.join
            (SiteRange.join (site3e55 p rules) (site3e58 p rules))
            (SiteRange.join
              (site3e5d p rules)
              (SiteRange.join (site3e62 p rules) (site3e65 p rules)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3e6a p rules) (site3e6e p rules))
            (SiteRange.join (site3e75 p rules) (site3e78 p rules)))
          (SiteRange.join
            (SiteRange.join (site3e7a p rules) (site3e80 p rules))
            (SiteRange.join
              (site3e86 p rules)
              (SiteRange.join (site3e88 p rules) (site3e8e p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3e92 p rules) (site3e95 p rules))
            (SiteRange.join (site3e98 p rules) (site3e9b p rules)))
          (SiteRange.join
            (SiteRange.join (site3ea3 p rules) (site3ea6 p rules))
            (SiteRange.join
              (site3ead p rules)
              (SiteRange.join (site3eb0 p rules) (site3eb4 p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3ebc p rules) (site3ebe p rules))
            (SiteRange.join (site3ec2 p rules) (site3eca p rules)))
          (SiteRange.join
            (SiteRange.join (site3ecd p rules) (site3ed1 p rules))
            (SiteRange.join
              (site3ed5 p rules)
              (SiteRange.join (site3ed9 p rules) (site3edc p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3ee0 p rules) (site3ee5 p rules))
            (SiteRange.join
              (site3eec p rules)
              (SiteRange.join (site3eef p rules) (site3ef3 p rules))))
          (SiteRange.join
            (SiteRange.join (site3ef8 p rules) (site3efc p rules))
            (SiteRange.join
              (site3eff p rules)
              (SiteRange.join (site3f03 p rules) (site3f05 p rules)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3c80
