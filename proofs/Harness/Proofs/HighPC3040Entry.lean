import Harness.Proofs.HighPC3040Memory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
open JobChannel.Startup
open _root_.Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem site3040 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3040 0x3041 :=
  High.covered (i := 0x3040) (b := 0x3041) (f := stackForm)
    (bytes := [0x55]) p rules.stack
    (preserves (by
      intro s _ _ access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨.push 0x55 (by decide) op.perms.2,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3041 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3041 0x3044 :=
  High.covered (i := 0x3041) (b := 0x3044) (f := RegMove.form)
    (bytes := [0x48,0x89,0xe5]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3044 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3044 0x3046 :=
  High.covered (i := 0x3044) (b := 0x3046) (f := stackForm)
    (bytes := [0x41,0x57]) p rules.stack
    (preserves (by
      intro s _ _ access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨.pushRex 0x41 0x57 (by decide) (by decide) op.perms.2,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3046 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3046 0x3048 :=
  High.covered (i := 0x3046) (b := 0x3048) (f := stackForm)
    (bytes := [0x41,0x56]) p rules.stack
    (preserves (by
      intro s _ _ access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨.pushRex 0x41 0x56 (by decide) (by decide) op.perms.2,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3048 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3048 0x304a :=
  High.covered (i := 0x3048) (b := 0x304a) (f := stackForm)
    (bytes := [0x41,0x55]) p rules.stack
    (preserves (by
      intro s _ _ access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨.pushRex 0x41 0x55 (by decide) (by decide) op.perms.2,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site304a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x304a 0x304c :=
  High.covered (i := 0x304a) (b := 0x304c) (f := stackForm)
    (bytes := [0x41,0x54]) p rules.stack
    (preserves (by
      intro s _ _ access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨.pushRex 0x41 0x54 (by decide) (by decide) op.perms.2,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site304c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x304c 0x304d :=
  High.covered (i := 0x304c) (b := 0x304d) (f := stackForm)
    (bytes := [0x53]) p rules.stack
    (preserves (by
      intro s _ _ access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨.push 0x53 (by decide) op.perms.2,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site304d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x304d 0x3054 :=
  High.covered (i := 0x304d) (b := 0x3054) (f := regAluForm)
    (bytes := [0x48,0x81,0xec,0xb8,0x01,0x00,0x00]) p rules.alu
    (arithmetic (.sub_r64_imm32 0x48 0xec 0x1b8 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3054 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3054 0x3056 :=
  High.covered (i := 0x3054) (b := 0x3056) (f := RegMove.form)
    (bytes := [0x89,0xf3]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_r32 0xf3 (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3056 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3056 0x3059 :=
  High.covered (i := 0x3056) (b := 0x3059) (f := regLogicForm)
    (bytes := [0x45,0x31,0xff]) p rules.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3059 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3059 0x3060 :=
  High.covered (i := 0x3059) (b := 0x3060) (f := storeForm)
    (bytes := [0x44, 0x89, 0x3d, 0xe4, 0x46, 0x8a, 0x00]) p rules.store
    (writeData (.mov_m32_r32 0x44 (by decide) 7 (.rip 0x8a46e4) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3060 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3060 0x3067 :=
  High.covered (i := 0x3060) (b := 0x3067) (f := storeForm)
    (bytes := [0x44, 0x89, 0x3d, 0xe1, 0x46, 0x8a, 0x00]) p rules.store
    (writeData (.mov_m32_r32 0x44 (by decide) 7 (.rip 0x8a46e1) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3067 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3067 0x306a :=
  High.covered (i := 0x3067) (b := 0x306a) (f := RegMove.form)
    (bytes := [0x8d,0x43,0xff]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r32 0 (.base 3 (.d8 0xff)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site306a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x306a 0x306f :=
  High.covered (i := 0x306a) (b := 0x306f) (f := regAluForm)
    (bytes := [0x3d,0xff,0xff,0x3f,0x00]) p rules.alu
    (arithmetic (.cmp_eax_imm32 0x3fffff) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site306f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x306f 0x3075 :=
  High.covered (i := 0x306f) (b := 0x3075) (f := jumpForm)
    (bytes := [0x0f,0x87,0x34,0x0f,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 7 0xf34 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3075 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3075 0x3078 :=
  High.covered (i := 0x3075) (b := 0x3078) (f := RegMove.form)
    (bytes := [0x49,0x89,0xfe]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x49 0xfe (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3078 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3078 0x307b :=
  High.covered (i := 0x3078) (b := 0x307b) (f := regLogicForm)
    (bytes := [0x48,0x85,0xff]) p rules.logic
    (logical (fun _ => .test_r64_r64 0x48 0xff (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site307b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x307b 0x3081 :=
  High.covered (i := 0x307b) (b := 0x3081) (f := jumpForm)
    (bytes := [0x0f,0x84,0x28,0x0f,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xf28 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3081 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3081 0x3084 :=
  High.covered (i := 0x3081) (b := 0x3084) (f := RegMove.form)
    (bytes := [0x49,0x89,0xd5]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x49 0xd5 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3084 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3084 0x3087 :=
  High.covered (i := 0x3084) (b := 0x3087) (f := regLogicForm)
    (bytes := [0x48,0x85,0xd2]) p rules.logic
    (logical (fun _ => .test_r64_r64 0x48 0xd2 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3087 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3087 0x308d :=
  High.covered (i := 0x3087) (b := 0x308d) (f := jumpForm)
    (bytes := [0x0f,0x84,0x1c,0x0f,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xf1c (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site308d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x308d 0x3090 :=
  High.covered (i := 0x308d) (b := 0x3090) (f := regLogicForm)
    (bytes := [0x48,0x85,0xc9]) p rules.logic
    (logical (fun _ => .test_r64_r64 0x48 0xc9 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3090 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3090 0x3096 :=
  High.covered (i := 0x3090) (b := 0x3096) (f := jumpForm)
    (bytes := [0x0f,0x84,0x13,0x0f,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xf13 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3096 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3096 0x3099 :=
  High.covered (i := 0x3096) (b := 0x3099) (f := RegMove.form)
    (bytes := [0x41,0x89,0xdb]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x41 0xdb (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3099 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3099 0x309e :=
  High.covered (i := 0x3099) (b := 0x309e) (f := RegMove.form)
    (bytes := [0xb8,0x01,0x00,0x00,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_imm32 0xb8 (by decide) 0x1,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site309e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x309e 0x30a1 :=
  High.covered (i := 0x309e) (b := 0x30a1) (f := regLogicForm)
    (bytes := [0x45,0x31,0xff]) p rules.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30a1 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30a1 0x30a4 :=
  High.covered (i := 0x30a1) (b := 0x30a4) (f := RegMove.form)
    (bytes := [0x4c,0x89,0xf6]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xf6 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30a4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30a4 0x30a7 :=
  High.covered (i := 0x30a4) (b := 0x30a7) (f := RegMove.form)
    (bytes := [0x41,0x89,0xda]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x41 0xda (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30a7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30a7 0x30aa :=
  High.covered (i := 0x30a7) (b := 0x30aa) (f := extendForm)
    (bytes := [0x0f,0xb6,0x3e]) p rules.extend
    (byteLoad 7 (.base 6 .none) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30aa (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30aa 0x30ac :=
  High.covered (i := 0x30aa) (b := 0x30ac) (f := regLogicForm)
    (bytes := [0x85,0xff]) p rules.logic
    (logical (fun _ => .test_r32_r32 0xff (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30ac (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30ac 0x30b2 :=
  High.covered (i := 0x30ac) (b := 0x30b2) (f := jumpForm)
    (bytes := [0x0f,0x84,0xf7,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xef7 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30b2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30b2 0x30b6 :=
  High.covered (i := 0x30b2) (b := 0x30b6) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x56,0x01]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 2 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30b6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30b6 0x30b9 :=
  High.covered (i := 0x30b6) (b := 0x30b9) (f := regAluForm)
    (bytes := [0x41,0xff,0xca]) p rules.alu
    (arithmetic (.dec_r32_rex 0x41 0xca (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30b9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30b9 0x30bc :=
  High.covered (i := 0x30b9) (b := 0x30bc) (f := regLogicForm)
    (bytes := [0x40,0x84,0xff]) p rules.logic
    (logical (fun _ => .test_r8_r8_rex 0x40 0xff (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30bc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30bc 0x30c2 :=
  High.covered (i := 0x30bc) (b := 0x30c2) (f := jumpForm)
    (bytes := [0x0f,0x89,0xa5,0x00,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 9 0xa5 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30c2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30c2 0x30c6 :=
  High.covered (i := 0x30c2) (b := 0x30c6) (f := RegMove.form)
    (bytes := [0x44,0x8d,0x47,0x0b]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r32_rex 0x44 (by decide) 0 (.base 7 (.d8 0xb)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30c6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30c6 0x30ca :=
  High.covered (i := 0x30c6) (b := 0x30ca) (f := regAluForm)
    (bytes := [0x41,0x80,0xf8,0xcd]) p rules.alu
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xf8 0xcd (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30ca (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30ca 0x30d0 :=
  High.covered (i := 0x30ca) (b := 0x30d0) (f := jumpForm)
    (bytes := [0x0f,0x82,0xd9,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 2 0xed9 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30d0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30d0 0x30d4 :=
  High.covered (i := 0x30d0) (b := 0x30d4) (f := regAluForm)
    (bytes := [0x40,0x80,0xff,0xf0]) p rules.alu
    (arithmetic (.cmp_r8_imm8_rex 0x40 0xff 0xf0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30d4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30d4 0x30da :=
  High.covered (i := 0x30d4) (b := 0x30da) (f := RegMove.form)
    (bytes := [0x41,0xb8,0x03,0x00,0x00,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_imm32_rex 0x41 0xb8 (by decide) (by decide) 0x3,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30da (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30da 0x30de :=
  High.covered (i := 0x30da) (b := 0x30de) (f := regSbbForm)
    (bytes := [0x41,0x83,0xd8,0x00]) p rules.sbb
    (fun _ _ _ _ => ⟨regAluFlags false (knownAt (pcAt 0x30da)),
      ⟨rfl,.sbb_r32_imm8_rex 0x41 0xd8 0 (by decide) (by decide) (by decide),fun _ h => h.2⟩,
      compared (by decide +kernel) rfl rfl⟩)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30de (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30de 0x30e2 :=
  High.covered (i := 0x30de) (b := 0x30e2) (f := regAluForm)
    (bytes := [0x40,0x80,0xff,0xe0]) p rules.alu
    (arithmetic (.cmp_r8_imm8_rex 0x40 0xff 0xe0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30e2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30e2 0x30e6 :=
  High.covered (i := 0x30e2) (b := 0x30e6) (f := condForm)
    (bytes := [0x44,0x0f,0x42,0xc0]) p rules.cond
    (preserves (fun _ _ _ _ => ⟨2,.cmov32Rex 0x44 0xc0 (by decide) (by decide),
      condition (by decide +kernel),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30e6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30e6 0x30e9 :=
  High.covered (i := 0x30e6) (b := 0x30e9) (f := regAluForm)
    (bytes := [0x45,0x29,0xc2]) p rules.alu
    (arithmetic (.sub_r32_r32_rex 0x45 0xc2 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30e9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30e9 0x30ef :=
  High.covered (i := 0x30e9) (b := 0x30ef) (f := jumpForm)
    (bytes := [0x0f,0x82,0xba,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 2 0xeba (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30ef (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30ef 0x30f5 :=
  High.covered (i := 0x30ef) (b := 0x30f5) (f := regAluForm)
    (bytes := [0x81,0xff,0xef,0x00,0x00,0x00]) p rules.alu
    (arithmetic (.cmp_r32_imm32 0xff 0xef (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30f5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30f5 0x30f7 :=
  High.covered (i := 0x30f5) (b := 0x30f7) (f := jumpForm)
    (bytes := [0x7f,0x1a]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 15 0x1a (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30f7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30f7 0x30fd :=
  High.covered (i := 0x30f7) (b := 0x30fd) (f := regAluForm)
    (bytes := [0x81,0xff,0xe0,0x00,0x00,0x00]) p rules.alu
    (arithmetic (.cmp_r32_imm32 0xff 0xe0 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30fd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30fd 0x30ff :=
  High.covered (i := 0x30fd) (b := 0x30ff) (f := jumpForm)
    (bytes := [0x74,0x2c]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 4 0x2c (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site30ff (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x30ff 0x3105 :=
  High.covered (i := 0x30ff) (b := 0x3105) (f := regAluForm)
    (bytes := [0x81,0xff,0xed,0x00,0x00,0x00]) p rules.alu
    (arithmetic (.cmp_r32_imm32 0xff 0xed (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3105 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3105 0x3107 :=
  High.covered (i := 0x3105) (b := 0x3107) (f := jumpForm)
    (bytes := [0x75,0x37]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 5 0x37 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3107 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3107 0x310a :=
  High.covered (i := 0x3107) (b := 0x310a) (f := ReadAlu.Form)
    (bytes := [0x80,0x3a,0x9f]) p rules.read
    (compareMemory (am := (.base 2 .none)) (n := 1) (len := 3)
      (fun _ => ⟨_,.cmp_m8_imm8 (.base 2 .none) (by decide) (by decide) (by decide) 0x9f,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site310a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x310a 0x310c :=
  High.covered (i := 0x310a) (b := 0x310c) (f := jumpForm)
    (bytes := [0x76,0x32]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 6 0x32 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site310c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x310c 0x3111 :=
  High.covered (i := 0x310c) (b := 0x3111) (f := jumpForm)
    (bytes := [0xe9,0x98,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jmp32 0xe98 (by rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3111 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3111 0x3117 :=
  High.covered (i := 0x3111) (b := 0x3117) (f := regAluForm)
    (bytes := [0x81,0xff,0xf0,0x00,0x00,0x00]) p rules.alu
    (arithmetic (.cmp_r32_imm32 0xff 0xf0 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3117 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3117 0x3119 :=
  High.covered (i := 0x3117) (b := 0x3119) (f := jumpForm)
    (bytes := [0x74,0x1c]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 4 0x1c (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3119 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3119 0x311f :=
  High.covered (i := 0x3119) (b := 0x311f) (f := regAluForm)
    (bytes := [0x81,0xff,0xf4,0x00,0x00,0x00]) p rules.alu
    (arithmetic (.cmp_r32_imm32 0xff 0xf4 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site311f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x311f 0x3121 :=
  High.covered (i := 0x311f) (b := 0x3121) (f := jumpForm)
    (bytes := [0x75,0x1d]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 5 0x1d (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3121 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3121 0x3124 :=
  High.covered (i := 0x3121) (b := 0x3124) (f := ReadAlu.Form)
    (bytes := [0x80,0x3a,0x8f]) p rules.read
    (compareMemory (am := (.base 2 .none)) (n := 1) (len := 3)
      (fun _ => ⟨_,.cmp_m8_imm8 (.base 2 .none) (by decide) (by decide) (by decide) 0x8f,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3124 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3124 0x3126 :=
  High.covered (i := 0x3124) (b := 0x3126) (f := jumpForm)
    (bytes := [0x76,0x18]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 6 0x18 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3126 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3126 0x312b :=
  High.covered (i := 0x3126) (b := 0x312b) (f := jumpForm)
    (bytes := [0xe9,0x7e,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jmp32 0xe7e (by rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site312b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x312b 0x312e :=
  High.covered (i := 0x312b) (b := 0x312e) (f := ReadAlu.Form)
    (bytes := [0x80,0x3a,0xa0]) p rules.read
    (compareMemory (am := (.base 2 .none)) (n := 1) (len := 3)
      (fun _ => ⟨_,.cmp_m8_imm8 (.base 2 .none) (by decide) (by decide) (by decide) 0xa0,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site312e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x312e 0x3130 :=
  High.covered (i := 0x312e) (b := 0x3130) (f := jumpForm)
    (bytes := [0x73,0x0e]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 3 0xe (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3130 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3130 0x3135 :=
  High.covered (i := 0x3130) (b := 0x3135) (f := jumpForm)
    (bytes := [0xe9,0x74,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jmp32 0xe74 (by rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3135 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3135 0x3138 :=
  High.covered (i := 0x3135) (b := 0x3138) (f := ReadAlu.Form)
    (bytes := [0x80,0x3a,0x90]) p rules.read
    (compareMemory (am := (.base 2 .none)) (n := 1) (len := 3)
      (fun _ => ⟨_,.cmp_m8_imm8 (.base 2 .none) (by decide) (by decide) (by decide) 0x90,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3138 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3138 0x313e :=
  High.covered (i := 0x3138) (b := 0x313e) (f := jumpForm)
    (bytes := [0x0f,0x82,0x6b,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 2 0xe6b (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site313e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x313e 0x3141 :=
  High.covered (i := 0x313e) (b := 0x3141) (f := RegMove.form)
    (bytes := [0x44,0x89,0xc7]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x44 0xc7 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3141 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3141 0x3144 :=
  High.covered (i := 0x3141) (b := 0x3144) (f := regAluForm)
    (bytes := [0x48,0x01,0xfe]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xfe (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3144 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3144 0x3147 :=
  High.covered (i := 0x3144) (b := 0x3147) (f := regAluForm)
    (bytes := [0x48,0xff,0xc6]) p rules.alu
    (arithmetic (.inc_r64 0x48 0xc6 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3147 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3147 0x314a :=
  High.covered (i := 0x3147) (b := 0x314a) (f := regLogicForm)
    (bytes := [0x45,0x31,0xc0]) p rules.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site314a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x314a 0x314e :=
  High.covered (i := 0x314a) (b := 0x314e) (f := loadForm)
    (bytes := [0x46,0x8a,0x0c,0x02]) p rules.load
    (readData (.r8Rex 0x46 (by decide) 1 (.sib 2 (some 8) 0 .none) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site314e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x314e 0x3152 :=
  High.covered (i := 0x314e) (b := 0x3152) (f := regLogicForm)
    (bytes := [0x41,0x80,0xe1,0xc0]) p rules.logic
    (logical (fun _ => .and_r8_imm8_rex 0x41 0xe1 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3152 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3152 0x3156 :=
  High.covered (i := 0x3152) (b := 0x3156) (f := regAluForm)
    (bytes := [0x41,0x80,0xf9,0x80]) p rules.alu
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xf9 0x80 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3156 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3156 0x315c :=
  High.covered (i := 0x3156) (b := 0x315c) (f := jumpForm)
    (bytes := [0x0f,0x85,0x4d,0x0e,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 5 0xe4d (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site315c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x315c 0x315f :=
  High.covered (i := 0x315c) (b := 0x315f) (f := regAluForm)
    (bytes := [0x49,0xff,0xc0]) p rules.alu
    (arithmetic (.inc_r64 0x49 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site315f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x315f 0x3162 :=
  High.covered (i := 0x315f) (b := 0x3162) (f := regAluForm)
    (bytes := [0x44,0x39,0xc7]) p rules.alu
    (arithmetic (.cmp_r32_r32_rex 0x44 0xc7 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3162 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3162 0x3164 :=
  High.covered (i := 0x3162) (b := 0x3164) (f := jumpForm)
    (bytes := [0x75,0xe6]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 5 0xe6 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3164 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3164 0x3167 :=
  High.covered (i := 0x3164) (b := 0x3167) (f := RegMove.form)
    (bytes := [0x48,0x89,0xf2]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x48 0xf2 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3167 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3167 0x316a :=
  High.covered (i := 0x3167) (b := 0x316a) (f := RegMove.form)
    (bytes := [0x48,0x89,0xd6]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x48 0xd6 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site316a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x316a 0x316d :=
  High.covered (i := 0x316a) (b := 0x316d) (f := regLogicForm)
    (bytes := [0x45,0x85,0xd2]) p rules.logic
    (logical (fun _ => .test_r32_r32_rex 0x45 0xd2 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site316d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x316d 0x3173 :=
  High.covered (i := 0x316d) (b := 0x3173) (f := jumpForm)
    (bytes := [0x0f,0x85,0x34,0xff,0xff,0xff]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 5 0xffffff34 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem entryRange (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3040 0x3173 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site3040 p rules)
              (site3041 p rules))
            (SiteRange.join (site3044 p rules)
              (SiteRange.join (site3046 p rules)
                (site3048 p rules))))
          (SiteRange.join (SiteRange.join (site304a p rules)
              (site304c p rules))
            (SiteRange.join (site304d p rules)
              (SiteRange.join (site3054 p rules)
                (site3056 p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site3059 p rules)
              (site3060 p rules))
            (SiteRange.join (site3067 p rules)
              (SiteRange.join (site306a p rules)
                (site306f p rules))))
          (SiteRange.join (SiteRange.join (site3075 p rules)
              (site3078 p rules))
            (SiteRange.join (site307b p rules)
              (SiteRange.join (site3081 p rules)
                (site3084 p rules))))))
      (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site3087 p rules)
              (site308d p rules))
            (SiteRange.join (site3090 p rules)
              (SiteRange.join (site3096 p rules)
                (site3099 p rules))))
          (SiteRange.join (SiteRange.join (site309e p rules)
              (site30a1 p rules))
            (SiteRange.join (site30a4 p rules)
              (SiteRange.join (site30a7 p rules)
                (site30aa p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site30ac p rules)
              (site30b2 p rules))
            (SiteRange.join (site30b6 p rules)
              (SiteRange.join (site30b9 p rules)
                (site30bc p rules))))
          (SiteRange.join (SiteRange.join (site30c2 p rules)
              (site30c6 p rules))
            (SiteRange.join (site30ca p rules)
              (SiteRange.join (site30d0 p rules)
                (site30d4 p rules)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site30da p rules)
              (site30de p rules))
            (SiteRange.join (site30e2 p rules)
              (SiteRange.join (site30e6 p rules)
                (site30e9 p rules))))
          (SiteRange.join (SiteRange.join (site30ef p rules)
              (site30f5 p rules))
            (SiteRange.join (site30f7 p rules)
              (SiteRange.join (site30fd p rules)
                (site30ff p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site3105 p rules)
              (site3107 p rules))
            (SiteRange.join (site310a p rules)
              (SiteRange.join (site310c p rules)
                (site3111 p rules))))
          (SiteRange.join (SiteRange.join (site3117 p rules)
              (site3119 p rules))
            (SiteRange.join (site311f p rules)
              (SiteRange.join (site3121 p rules)
                (site3124 p rules))))))
      (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site3126 p rules)
              (site312b p rules))
            (SiteRange.join (site312e p rules)
              (SiteRange.join (site3130 p rules)
                (site3135 p rules))))
          (SiteRange.join (SiteRange.join (site3138 p rules)
              (site313e p rules))
            (SiteRange.join (site3141 p rules)
              (SiteRange.join (site3144 p rules)
                (site3147 p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site314a p rules)
              (site314e p rules))
            (SiteRange.join (site3152 p rules)
              (SiteRange.join (site3156 p rules)
                (site315c p rules))))
          (SiteRange.join (SiteRange.join (site315f p rules)
              (SiteRange.join (site3162 p rules)
                (site3164 p rules)))
            (SiteRange.join (site3167 p rules)
              (SiteRange.join (site316a p rules)
                (site316d p rules))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
