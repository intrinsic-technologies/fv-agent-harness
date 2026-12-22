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

private theorem site3c82 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c82 0x3c86 :=
  High.covered (i := 0x3c82) (b := 0x3c86) (f := RegMove.form) (bytes := [0x4f,0x8d,0x34,0xb4]) p rules.move
    (move (.lea_r64 0x4f (by decide) 6 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3c86 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c86 0x3c8a :=
  High.covered (i := 0x3c86) (b := 0x3c8a) (f := regAluForm) (bytes := [0x49,0x83,0xc6,0x0c]) p rules.alu
    (arithmetic (.add_r64_imm8 0x49 0xc6 0xc (by decide) (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3c8a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c8a 0x3c8d :=
  High.covered (i := 0x3c8a) (b := 0x3c8d) (f := loadForm) (bytes := [0x41,0x8b,0x3e]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3c8d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c8d 0x3c94 :=
  High.covered (i := 0x3c8d) (b := 0x3c94) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0xdc, 0x3a, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3adc) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3c94 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c94 0x3c97 :=
  High.covered (i := 0x3c94) (b := 0x3c97) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3c97 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c97 0x3c9e :=
  High.covered (i := 0x3c97) (b := 0x3c9e) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x60,0x38,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23860) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3c9e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c9e 0x3ca3 :=
  High.covered (i := 0x3c9e) (b := 0x3ca3) (f := callForm) (bytes := [0xe8,0x3d,0xc4,0xff,0xff]) p rules.call
    (call 0xffffc43d rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ca3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ca3 0x3ca5 :=
  High.covered (i := 0x3ca3) (b := 0x3ca5) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3ca3)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ca5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ca5 0x3cab :=
  High.covered (i := 0x3ca5) (b := 0x3cab) (f := jumpForm) (bytes := [0x0f,0x84,0x53,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0x153 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cab (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cab 0x3cb0 :=
  High.covered (i := 0x3cab) (b := 0x3cb0) (f := ReadAlu.Form) (bytes := [0x41,0x83,0x7d,0x00,0x03]) p rules.read
    (read (am := (.base 13 (.d8 0x0))) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cb0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cb0 0x3cb6 :=
  High.covered (i := 0x3cb0) (b := 0x3cb6) (f := jumpForm) (bytes := [0x0f,0x85,0xf3,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x2f3 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cb6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cb6 0x3cb9 :=
  High.covered (i := 0x3cb6) (b := 0x3cb9) (f := loadForm) (bytes := [0x41,0x8b,0x3e]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cb9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cb9 0x3cc0 :=
  High.covered (i := 0x3cb9) (b := 0x3cc0) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0xb0, 0x3a, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3ab0) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cc0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cc0 0x3cc3 :=
  High.covered (i := 0x3cc0) (b := 0x3cc3) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cc3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cc3 0x3cca :=
  High.covered (i := 0x3cc3) (b := 0x3cca) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x1e,0x39,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2391e) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cca (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cca 0x3ccf :=
  High.covered (i := 0x3cca) (b := 0x3ccf) (f := callForm) (bytes := [0xe8,0x11,0xc4,0xff,0xff]) p rules.call
    (call 0xffffc411 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ccf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ccf 0x3cd1 :=
  High.covered (i := 0x3ccf) (b := 0x3cd1) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3ccf)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cd1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cd1 0x3cd7 :=
  High.covered (i := 0x3cd1) (b := 0x3cd7) (f := jumpForm) (bytes := [0x0f,0x84,0x2e,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0x12e (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cd7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cd7 0x3cdc :=
  High.covered (i := 0x3cd7) (b := 0x3cdc) (f := ReadAlu.Form) (bytes := [0x41,0x83,0x7d,0x00,0x03]) p rules.read
    (read (am := (.base 13 (.d8 0x0))) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cdc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cdc 0x3ce2 :=
  High.covered (i := 0x3cdc) (b := 0x3ce2) (f := jumpForm) (bytes := [0x0f,0x85,0xc7,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x2c7 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ce2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ce2 0x3ce5 :=
  High.covered (i := 0x3ce2) (b := 0x3ce5) (f := loadForm) (bytes := [0x41,0x8b,0x3e]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3ce5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3ce5 0x3cec :=
  High.covered (i := 0x3ce5) (b := 0x3cec) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0x84, 0x3a, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3a84) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cec (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cec 0x3cef :=
  High.covered (i := 0x3cec) (b := 0x3cef) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cef (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cef 0x3cf6 :=
  High.covered (i := 0x3cef) (b := 0x3cf6) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x22,0x3a,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23a22) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cf6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cf6 0x3cfb :=
  High.covered (i := 0x3cf6) (b := 0x3cfb) (f := callForm) (bytes := [0xe8,0xe5,0xc3,0xff,0xff]) p rules.call
    (call 0xffffc3e5 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cfb (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cfb 0x3cfd :=
  High.covered (i := 0x3cfb) (b := 0x3cfd) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3cfb)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3cfd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3cfd 0x3d03 :=
  High.covered (i := 0x3cfd) (b := 0x3d03) (f := jumpForm) (bytes := [0x0f,0x84,0x09,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0x109 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d03 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d03 0x3d08 :=
  High.covered (i := 0x3d03) (b := 0x3d08) (f := ReadAlu.Form) (bytes := [0x41,0x83,0x7d,0x00,0x03]) p rules.read
    (read (am := (.base 13 (.d8 0x0))) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d08 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d08 0x3d0e :=
  High.covered (i := 0x3d08) (b := 0x3d0e) (f := jumpForm) (bytes := [0x0f,0x85,0x9b,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x29b (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d0e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d0e 0x3d11 :=
  High.covered (i := 0x3d0e) (b := 0x3d11) (f := loadForm) (bytes := [0x41,0x8b,0x3e]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d11 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d11 0x3d18 :=
  High.covered (i := 0x3d11) (b := 0x3d18) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0x58, 0x3a, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3a58) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d18 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d18 0x3d1b :=
  High.covered (i := 0x3d18) (b := 0x3d1b) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d1b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d1b 0x3d22 :=
  High.covered (i := 0x3d1b) (b := 0x3d22) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0xde,0x32,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x232de) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d22 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d22 0x3d27 :=
  High.covered (i := 0x3d22) (b := 0x3d27) (f := callForm) (bytes := [0xe8,0xb9,0xc3,0xff,0xff]) p rules.call
    (call 0xffffc3b9 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d27 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d27 0x3d29 :=
  High.covered (i := 0x3d27) (b := 0x3d29) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3d27)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d29 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d29 0x3d2f :=
  High.covered (i := 0x3d29) (b := 0x3d2f) (f := jumpForm) (bytes := [0x0f,0x84,0xe4,0x00,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0xe4 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d2f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d2f 0x3d34 :=
  High.covered (i := 0x3d2f) (b := 0x3d34) (f := ReadAlu.Form) (bytes := [0x41,0x83,0x7d,0x00,0x03]) p rules.read
    (read (am := (.base 13 (.d8 0x0))) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d34 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d34 0x3d3a :=
  High.covered (i := 0x3d34) (b := 0x3d3a) (f := jumpForm) (bytes := [0x0f,0x85,0x6f,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x26f (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d3a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d3a 0x3d3d :=
  High.covered (i := 0x3d3a) (b := 0x3d3d) (f := loadForm) (bytes := [0x41,0x8b,0x3e]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d3d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d3d 0x3d44 :=
  High.covered (i := 0x3d3d) (b := 0x3d44) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0x2c, 0x3a, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3a2c) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d44 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d44 0x3d47 :=
  High.covered (i := 0x3d44) (b := 0x3d47) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d47 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d47 0x3d4e :=
  High.covered (i := 0x3d47) (b := 0x3d4e) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x17,0x34,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23417) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d4e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d4e 0x3d53 :=
  High.covered (i := 0x3d4e) (b := 0x3d53) (f := callForm) (bytes := [0xe8,0x8d,0xc3,0xff,0xff]) p rules.call
    (call 0xffffc38d rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d53 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d53 0x3d55 :=
  High.covered (i := 0x3d53) (b := 0x3d55) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3d53)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d55 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d55 0x3d5b :=
  High.covered (i := 0x3d55) (b := 0x3d5b) (f := jumpForm) (bytes := [0x0f,0x84,0xbf,0x00,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0xbf (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d5b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d5b 0x3d60 :=
  High.covered (i := 0x3d5b) (b := 0x3d60) (f := ReadAlu.Form) (bytes := [0x41,0x83,0x7d,0x00,0x03]) p rules.read
    (read (am := (.base 13 (.d8 0x0))) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d60 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d60 0x3d66 :=
  High.covered (i := 0x3d60) (b := 0x3d66) (f := jumpForm) (bytes := [0x0f,0x85,0x43,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x243 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d66 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d66 0x3d69 :=
  High.covered (i := 0x3d66) (b := 0x3d69) (f := loadForm) (bytes := [0x41,0x8b,0x3e]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.base 14 .none) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d69 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d69 0x3d70 :=
  High.covered (i := 0x3d69) (b := 0x3d70) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0x00, 0x3a, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3a00) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d70 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d70 0x3d73 :=
  High.covered (i := 0x3d70) (b := 0x3d73) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d73 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d73 0x3d7a :=
  High.covered (i := 0x3d73) (b := 0x3d7a) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x18,0x37,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23718) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d7a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d7a 0x3d7f :=
  High.covered (i := 0x3d7a) (b := 0x3d7f) (f := callForm) (bytes := [0xe8,0x61,0xc3,0xff,0xff]) p rules.call
    (call 0xffffc361 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d7f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d7f 0x3d84 :=
  High.covered (i := 0x3d7f) (b := 0x3d84) (f := RegMove.form) (bytes := [0xbe,0x06,0x00,0x00,0x00]) p rules.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x6) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d84 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d84 0x3d86 :=
  High.covered (i := 0x3d84) (b := 0x3d86) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3d84)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d86 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d86 0x3d8c :=
  High.covered (i := 0x3d86) (b := 0x3d8c) (f := jumpForm) (bytes := [0x0f,0x84,0x93,0x00,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 4 0x93 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d8c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d8c 0x3d91 :=
  High.covered (i := 0x3d8c) (b := 0x3d91) (f := jumpForm) (bytes := [0xe9,0x18,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jmp32 0x218 (by rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d91 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d91 0x3d98 :=
  High.covered (i := 0x3d91) (b := 0x3d98) (f := regAluForm) (bytes := [0x41,0x81,0xfe,0x00,0x0c,0x00,0x00]) p rules.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0xc00 (by decide) (by decide) (by decide)) (FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d98 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d98 0x3d9e :=
  High.covered (i := 0x3d98) (b := 0x3d9e) (f := jumpForm) (bytes := [0x0f,0x85,0x0b,0x02,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x20b (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3d9e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3d9e 0x3da4 :=
  High.covered (i := 0x3d9e) (b := 0x3da4) (f := loadForm) (bytes := [0x8b,0x85,0x48,0xff,0xff,0xff]) p rules.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff48)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3da4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3da4 0x3da8 :=
  High.covered (i := 0x3da4) (b := 0x3da8) (f := RegMove.form) (bytes := [0x48,0x8d,0x04,0x80]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3da8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3da8 0x3dad :=
  High.covered (i := 0x3da8) (b := 0x3dad) (f := ReadAlu.Form) (bytes := [0x41,0x83,0x3c,0x84,0x03]) p rules.read
    (read (am := (.sib 12 (some 0) 2 .none)) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3,
        FlagSet.zf rfl⟩) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dad (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dad 0x3db3 :=
  High.covered (i := 0x3dad) (b := 0x3db3) (f := jumpForm) (bytes := [0x0f,0x85,0xf6,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x1f6 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3db3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3db3 0x3db8 :=
  High.covered (i := 0x3db3) (b := 0x3db8) (f := loadForm) (bytes := [0x41,0x8b,0x7c,0x84,0x0c]) p rules.load
    (load (.r32Rex 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3db8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3db8 0x3dbf :=
  High.covered (i := 0x3db8) (b := 0x3dbf) (f := RegMove.form) (bytes := [0x48, 0x8d, 0x05, 0xb1, 0x39, 0x9e, 0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e39b1) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dbf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dbf 0x3dc2 :=
  High.covered (i := 0x3dbf) (b := 0x3dc2) (f := regAluForm) (bytes := [0x48,0x01,0xc7]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) (FlagSet.empty _))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dc2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dc2 0x3dc9 :=
  High.covered (i := 0x3dc2) (b := 0x3dc9) (f := RegMove.form) (bytes := [0x48,0x8d,0x35,0x1a,0x39,0x02,0x00]) p rules.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2391a) (by decide) (by decide) (by decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dc9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dc9 0x3dce :=
  High.covered (i := 0x3dc9) (b := 0x3dce) (f := callForm) (bytes := [0xe8,0x12,0xc3,0xff,0xff]) p rules.call
    (call 0xffffc312 rfl (by decide) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dce (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dce 0x3dd0 :=
  High.covered (i := 0x3dce) (b := 0x3dd0) (f := regLogicForm) (bytes := [0x85,0xc0]) p rules.logic
    (logic (out := fun _ => logicKnown (knownAt (pcAt 0x3dce)))
      (fun _ => .test_r32_r32 0xc0 (by decide)) (fun _ => FlagSet.zf rfl))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dd0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dd0 0x3dd6 :=
  High.covered (i := 0x3dd0) (b := 0x3dd6) (f := jumpForm) (bytes := [0x0f,0x85,0xd3,0x01,0x00,0x00]) p rules.branch
    (branch (fun _ ip => .jcc32 5 0x1d3 (by unfold KnownCondition; decide)
      (by intro _; rw [ip]; decide)) (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3dd6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3dd6 0x3ddc :=
  High.covered (i := 0x3dd6) (b := 0x3ddc) (f := loadForm) (bytes := [0x8b,0xbd,0x4c,0xff,0xff,0xff]) p rules.load
    (load (.r32Low 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide)) rfl rfl (by decide))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem comparisons (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3c82 0x3ddc :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3c82 p rules) (site3c86 p rules))
            (SiteRange.join (site3c8a p rules) (site3c8d p rules)))
          (SiteRange.join
            (SiteRange.join (site3c94 p rules) (site3c97 p rules))
            (SiteRange.join (site3c9e p rules) (site3ca3 p rules))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3ca5 p rules) (site3cab p rules))
            (SiteRange.join (site3cb0 p rules) (site3cb6 p rules)))
          (SiteRange.join
            (SiteRange.join (site3cb9 p rules) (site3cc0 p rules))
            (SiteRange.join
              (site3cc3 p rules)
              (SiteRange.join (site3cca p rules) (site3ccf p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3cd1 p rules) (site3cd7 p rules))
            (SiteRange.join (site3cdc p rules) (site3ce2 p rules)))
          (SiteRange.join
            (SiteRange.join (site3ce5 p rules) (site3cec p rules))
            (SiteRange.join
              (site3cef p rules)
              (SiteRange.join (site3cf6 p rules) (site3cfb p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3cfd p rules) (site3d03 p rules))
            (SiteRange.join (site3d08 p rules) (site3d0e p rules)))
          (SiteRange.join
            (SiteRange.join (site3d11 p rules) (site3d18 p rules))
            (SiteRange.join
              (site3d1b p rules)
              (SiteRange.join (site3d22 p rules) (site3d27 p rules)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3d29 p rules) (site3d2f p rules))
            (SiteRange.join (site3d34 p rules) (site3d3a p rules)))
          (SiteRange.join
            (SiteRange.join (site3d3d p rules) (site3d44 p rules))
            (SiteRange.join (site3d47 p rules) (site3d4e p rules))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3d53 p rules) (site3d55 p rules))
            (SiteRange.join (site3d5b p rules) (site3d60 p rules)))
          (SiteRange.join
            (SiteRange.join (site3d66 p rules) (site3d69 p rules))
            (SiteRange.join
              (site3d70 p rules)
              (SiteRange.join (site3d73 p rules) (site3d7a p rules))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3d7f p rules) (site3d84 p rules))
            (SiteRange.join (site3d86 p rules) (site3d8c p rules)))
          (SiteRange.join
            (SiteRange.join (site3d91 p rules) (site3d98 p rules))
            (SiteRange.join
              (site3d9e p rules)
              (SiteRange.join (site3da4 p rules) (site3da8 p rules)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.join (site3dad p rules) (site3db3 p rules))
            (SiteRange.join (site3db8 p rules) (site3dbf p rules)))
          (SiteRange.join
            (SiteRange.join (site3dc2 p rules) (site3dc9 p rules))
            (SiteRange.join
              (site3dce p rules)
              (SiteRange.join (site3dd0 p rules) (site3dd6 p rules)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3c80
