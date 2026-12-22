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

private theorem site3173 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3173 0x3177 :=
  High.covered (i := 0x3173) (b := 0x3177) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x45,0xa0]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 0 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3177 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3177 0x317a :=
  High.covered (i := 0x3177) (b := 0x317a) (f := movStoreForm)
    (bytes := [0x4c,0x89,0x30]) p rules.storeWord
    (storeWord 0x4c (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site317a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x317a 0x317e :=
  High.covered (i := 0x317a) (b := 0x317e) (f := movStoreForm)
    (bytes := [0x4c,0x89,0x70,0x08]) p rules.storeWord
    (storeWord 0x4c (by decide) 6 (.base 0 (.d8 0x8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site317e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x317e 0x3182 :=
  High.covered (i := 0x317e) (b := 0x3182) (f := RegMove.form)
    (bytes := [0x4f,0x8d,0x0c,0x1e]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x4f (by decide) 1 (.sib 14 (some 11) 0 .none) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3182 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3182 0x3186 :=
  High.covered (i := 0x3182) (b := 0x3186) (f := movStoreForm)
    (bytes := [0x4c,0x89,0x48,0x10]) p rules.storeWord
    (storeWord 0x4c (by decide) 1 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3186 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3186 0x3188 :=
  High.covered (i := 0x3186) (b := 0x3188) (f := regLogicForm)
    (bytes := [0x31,0xc0]) p rules.logic
    (logical (fun _ => .xor_r32_r32 0xc0 (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3188 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3188 0x318c :=
  High.covered (i := 0x3188) (b := 0x318c) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xb8]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site318c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x318c 0x3191 :=
  High.covered (i := 0x318c) (b := 0x3191) (f := RegMove.form)
    (bytes := [0xb8,0x01,0x00,0x00,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_imm32 0xb8 (by decide) 0x1,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3191 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3191 0x3195 :=
  High.covered (i := 0x3191) (b := 0x3195) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xd0]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3195 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3195 0x319c :=
  High.covered (i := 0x3195) (b := 0x319c) (f := RegMove.form)
    (bytes := [0x4c, 0x8d, 0x15, 0xb4, 0x45, 0x8a, 0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x4c (by decide) 2 (.rip 0x8a45b4) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site319c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x319c 0x319f :=
  High.covered (i := 0x319c) (b := 0x319f) (f := RegMove.form)
    (bytes := [0x4c,0x89,0xf0]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xf0 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site319f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x319f 0x31a2 :=
  High.covered (i := 0x319f) (b := 0x31a2) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31a2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31a2 0x31a4 :=
  High.covered (i := 0x31a2) (b := 0x31a4) (f := jumpForm)
    (bytes := [0x73,0x25]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 3 0x25 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31a4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31a4 0x31a8 :=
  High.covered (i := 0x31a4) (b := 0x31a8) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x7d,0xb8]) p rules.loadWord
    (loadWord 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31a8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31a8 0x31ab :=
  High.covered (i := 0x31a8) (b := 0x31ab) (f := extendForm)
    (bytes := [0x0f,0xb6,0x10]) p rules.extend
    (byteLoad 2 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31ab (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31ab 0x31b2 :=
  High.covered (i := 0x31ab) (b := 0x31b2) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x35,0x3e,0x60,0x02,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 6 (.rip 0x2603e) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31b2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31b2 0x31b6 :=
  High.covered (i := 0x31b2) (b := 0x31b6) (f := ReadAlu.Form)
    (bytes := [0x80,0x3c,0x32,0x00]) p rules.read
    (compareMemory (am := (.sib 2 (some 6) 0 .none)) (n := 1) (len := 4)
      (fun _ => ⟨_,.cmp_m8_imm8 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x00,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31b6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31b6 0x31b8 :=
  High.covered (i := 0x31b6) (b := 0x31b8) (f := jumpForm)
    (bytes := [0x74,0x15]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 4 0x15 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31b8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31b8 0x31bb :=
  High.covered (i := 0x31b8) (b := 0x31bb) (f := regAluForm)
    (bytes := [0x48,0xff,0xc0]) p rules.alu
    (arithmetic (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31bb (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31bb 0x31bf :=
  High.covered (i := 0x31bb) (b := 0x31bf) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xa8]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31bf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31bf 0x31c2 :=
  High.covered (i := 0x31bf) (b := 0x31c2) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31c2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31c2 0x31c4 :=
  High.covered (i := 0x31c2) (b := 0x31c4) (f := jumpForm)
    (bytes := [0x75,0xe4]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 5 0xe4 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31c4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31c4 0x31c7 :=
  High.covered (i := 0x31c4) (b := 0x31c7) (f := RegMove.form)
    (bytes := [0x4c,0x89,0xc8]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xc8 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31c7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31c7 0x31c9 :=
  High.covered (i := 0x31c7) (b := 0x31c9) (f := jumpForm)
    (bytes := [0xeb,0x04]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jmp8 0x4 (by rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31c9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31c9 0x31cd :=
  High.covered (i := 0x31c9) (b := 0x31cd) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x7d,0xb8]) p rules.loadWord
    (loadWord 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31cd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31cd 0x31cf :=
  High.covered (i := 0x31cd) (b := 0x31cf) (f := regLogicForm)
    (bytes := [0x85,0xff]) p rules.logic
    (logical (fun _ => .test_r32_r32 0xff (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31cf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31cf 0x31d5 :=
  High.covered (i := 0x31cf) (b := 0x31d5) (f := jumpForm)
    (bytes := [0x0f,0x84,0x60,0x01,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0x160 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31d5 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31d5 0x31d8 :=
  High.covered (i := 0x31d5) (b := 0x31d8) (f := RegMove.form)
    (bytes := [0x8d,0x57,0xff]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r32 2 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31d8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31d8 0x31e0 :=
  High.covered (i := 0x31d8) (b := 0x31e0) (f := loadForm)
    (bytes := [0x44,0x8b,0xa4,0x95,0x20,0xfe,0xff,0xff]) p rules.load
    (readData (.r32Rex 0x44 (by decide) 4 (.sib 5 (some 2) 2 (.d32 0xfffffe20)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31e0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31e0 0x31e4 :=
  High.covered (i := 0x31e0) (b := 0x31e4) (f := RegMove.form)
    (bytes := [0x4b,0x8d,0x14,0xa4]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x4b (by decide) 2 (.sib 12 (some 12) 2 .none) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31e4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31e4 0x31e9 :=
  High.covered (i := 0x31e4) (b := 0x31e9) (f := ReadAlu.Form)
    (bytes := [0x41,0x83,0x3c,0x92,0x01]) p rules.read
    (compareMemory (am := (.sib 10 (some 2) 2 .none)) (n := 4) (len := 5)
      (fun _ => ⟨_,.cmp_m32_imm8_rex 0x41 (by decide) (.sib 10 (some 2) 2 .none) (by decide) (by decide) (by decide) 0x01,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31e9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31e9 0x31ef :=
  High.covered (i := 0x31e9) (b := 0x31ef) (f := jumpForm)
    (bytes := [0x0f,0x85,0x46,0x01,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 5 0x146 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31ef (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31ef 0x31f3 :=
  High.covered (i := 0x31ef) (b := 0x31f3) (f := movStoreForm)
    (bytes := [0x4c,0x89,0x6d,0xc8]) p rules.storeWord
    (storeWord 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31f3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31f3 0x31f7 :=
  High.covered (i := 0x31f3) (b := 0x31f7) (f := movStoreForm)
    (bytes := [0x48,0x89,0x4d,0x88]) p rules.storeWord
    (storeWord 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31f7 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31f7 0x31fb :=
  High.covered (i := 0x31f7) (b := 0x31fb) (f := movStoreForm)
    (bytes := [0x4c,0x89,0x5d,0x98]) p rules.storeWord
    (storeWord 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31fb (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31fb 0x31ff :=
  High.covered (i := 0x31fb) (b := 0x31ff) (f := movStoreForm)
    (bytes := [0x4c,0x89,0x75,0x90]) p rules.storeWord
    (storeWord 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site31ff (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x31ff 0x3203 :=
  High.covered (i := 0x31ff) (b := 0x3203) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x7d,0xa0]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3203 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3203 0x320a :=
  High.covered (i := 0x3203) (b := 0x320a) (f := RegMove.form)
    (bytes := [0x48,0x8d,0xb5,0x20,0xff,0xff,0xff]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 6 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site320a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x320a 0x320d :=
  High.covered (i := 0x320a) (b := 0x320d) (f := RegMove.form)
    (bytes := [0x4d,0x89,0xd5]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4d 0xd5 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site320d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x320d 0x3212 :=
  High.covered (i := 0x320d) (b := 0x3212) (f := callForm)
    (bytes := [0xe8,0x90,0x0e,0x00,0x00]) p rules.call
    (preserves (by
      intro s _ ip access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨rfl, .inl ⟨0xe90,rfl,(by rw [ip]; decide),⟨rfl,op.perms.2⟩⟩⟩)
      (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3212 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3212 0x3214 :=
  High.covered (i := 0x3212) (b := 0x3214) (f := regLogicForm)
    (bytes := [0x85,0xc0]) p rules.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3214 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3214 0x321a :=
  High.covered (i := 0x3214) (b := 0x321a) (f := jumpForm)
    (bytes := [0x0f,0x84,0x8c,0x0d,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xd8c (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site321a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x321a 0x321d :=
  High.covered (i := 0x321a) (b := 0x321d) (f := RegMove.form)
    (bytes := [0x4d,0x89,0xea]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4d 0xea (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site321d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x321d 0x3220 :=
  High.covered (i := 0x321d) (b := 0x3220) (f := regAluForm)
    (bytes := [0x41,0xff,0xc4]) p rules.alu
    (arithmetic (.inc_r32_rex 0x41 0xc4 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3220 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3220 0x3226 :=
  High.covered (i := 0x3220) (b := 0x3226) (f := loadForm)
    (bytes := [0x8b,0x85,0x20,0xff,0xff,0xff]) p rules.load
    (readData (.r32Low 0 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3226 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3226 0x322a :=
  High.covered (i := 0x3226) (b := 0x322a) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xc0]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site322a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x322a 0x322e :=
  High.covered (i := 0x322a) (b := 0x322e) (f := ReadAlu.Form)
    (bytes := [0x4c,0x39,0x65,0xd0]) p rules.read
    (compareMemory (am := (.base 5 (.d8 0xd0))) (n := 8) (len := 4)
      (fun _ => ⟨_,.cmp_m64_r64 0x4c (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide),rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site322e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x322e 0x3230 :=
  High.covered (i := 0x322e) (b := 0x3230) (f := jumpForm)
    (bytes := [0x76,0x52]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 6 0x52 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3230 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3230 0x3237 :=
  High.covered (i := 0x3230) (b := 0x3237) (f := RegMove.form)
    (bytes := [0x48, 0x8d, 0x05, 0x39, 0x45, 0x9e, 0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 0 (.rip 0x9e4539) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3237 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3237 0x323b :=
  High.covered (i := 0x3237) (b := 0x323b) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x4d,0xc0]) p rules.loadWord
    (loadWord 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site323b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x323b 0x323f :=
  High.covered (i := 0x323b) (b := 0x323f) (f := RegMove.form)
    (bytes := [0x4c,0x8d,0x3c,0x08]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x4c (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site323f (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x323f 0x3245 :=
  High.covered (i := 0x323f) (b := 0x3245) (f := RegMove.form)
    (bytes := [0x41,0xbe,0x80,0x00,0x00,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x80,rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3245 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3245 0x3248 :=
  High.covered (i := 0x3245) (b := 0x3248) (f := regAluForm)
    (bytes := [0x41,0xff,0xce]) p rules.alu
    (arithmetic (.dec_r32_rex 0x41 0xce (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3248 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3248 0x324e :=
  High.covered (i := 0x3248) (b := 0x324e) (f := jumpForm)
    (bytes := [0x0f,0x84,0x58,0x0d,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xd58 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site324e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x324e 0x3251 :=
  High.covered (i := 0x324e) (b := 0x3251) (f := RegMove.form)
    (bytes := [0x44,0x89,0xe0]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3251 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3251 0x3255 :=
  High.covered (i := 0x3251) (b := 0x3255) (f := RegMove.form)
    (bytes := [0x4c,0x8d,0x24,0x80]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x4c (by decide) 4 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3255 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3255 0x325a :=
  High.covered (i := 0x3255) (b := 0x325a) (f := loadForm)
    (bytes := [0x43,0x8b,0x74,0xa2,0x08]) p rules.load
    (readData (.r32Rex 0x43 (by decide) 6 (.sib 10 (some 12) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site325a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x325a 0x3261 :=
  High.covered (i := 0x325a) (b := 0x3261) (f := RegMove.form)
    (bytes := [0x48, 0x8d, 0x05, 0x0f, 0x45, 0x9e, 0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 0 (.rip 0x9e450f) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3261 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3261 0x3264 :=
  High.covered (i := 0x3261) (b := 0x3264) (f := regAluForm)
    (bytes := [0x48,0x01,0xc6]) p rules.alu
    (arithmetic (.add_r64_r64 0x48 0xc6 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3264 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3264 0x3267 :=
  High.covered (i := 0x3264) (b := 0x3267) (f := RegMove.form)
    (bytes := [0x4c,0x89,0xff]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xff (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3267 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3267 0x326c :=
  High.covered (i := 0x3267) (b := 0x326c) (f := callForm)
    (bytes := [0xe8,0x74,0xce,0xff,0xff]) p rules.call
    (preserves (by
      intro s _ ip access
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (pushAddr s) 8 := access
      exact ⟨rfl, .inl ⟨0xffffce74,rfl,(by rw [ip]; decide),⟨rfl,op.perms.2⟩⟩⟩)
      (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site326c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x326c 0x326e :=
  High.covered (i := 0x326c) (b := 0x326e) (f := regLogicForm)
    (bytes := [0x85,0xc0]) p rules.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site326e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x326e 0x3274 :=
  High.covered (i := 0x326e) (b := 0x3274) (f := jumpForm)
    (bytes := [0x0f,0x84,0x32,0x0d,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xd32 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3274 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3274 0x3277 :=
  High.covered (i := 0x3274) (b := 0x3277) (f := RegMove.form)
    (bytes := [0x4d,0x89,0xea]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4d 0xea (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3277 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3277 0x327c :=
  High.covered (i := 0x3277) (b := 0x327c) (f := loadForm)
    (bytes := [0x47,0x8b,0x64,0xa5,0x04]) p rules.load
    (readData (.r32Rex 0x47 (by decide) 4 (.sib 13 (some 12) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site327c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x327c 0x3280 :=
  High.covered (i := 0x327c) (b := 0x3280) (f := ReadAlu.Form)
    (bytes := [0x44,0x3b,0x65,0xd0]) p rules.read
    (compareMemory (am := (.base 5 (.d8 0xd0))) (n := 4) (len := 4)
      (fun _ => ⟨_,.cmp_r32_m32_rex 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide),rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3280 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3280 0x3282 :=
  High.covered (i := 0x3280) (b := 0x3282) (f := jumpForm)
    (bytes := [0x72,0xc3]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 2 0xc3 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3282 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3282 0x3286 :=
  High.covered (i := 0x3282) (b := 0x3286) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x45,0xd0]) p rules.loadWord
    (loadWord 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3286 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3286 0x328a :=
  High.covered (i := 0x3286) (b := 0x328a) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x04,0x80]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site328a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x328a 0x328e :=
  High.covered (i := 0x328a) (b := 0x328e) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x4d,0xc0]) p rules.loadWord
    (loadWord 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site328e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x328e 0x3293 :=
  High.covered (i := 0x328e) (b := 0x3293) (f := storeForm)
    (bytes := [0x41,0x89,0x4c,0x82,0x08]) p rules.store
    (writeData (.mov_m32_r32 0x41 (by decide) 1 (.sib 10 (some 0) 2 (.d8 0x8)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3293 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3293 0x3297 :=
  High.covered (i := 0x3293) (b := 0x3297) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x45,0xa8]) p rules.loadWord
    (loadWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3297 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3297 0x329b :=
  High.covered (i := 0x3297) (b := 0x329b) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x4d,0xb0]) p rules.loadWord
    (loadWord 0x4c (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem memberRange (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3173 0x329b :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site3173 p rules)
              (site3177 p rules))
            (SiteRange.join (site317a p rules)
              (site317e p rules)))
          (SiteRange.join (SiteRange.join (site3182 p rules)
              (site3186 p rules))
            (SiteRange.join (site3188 p rules)
              (SiteRange.join (site318c p rules)
                (site3191 p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site3195 p rules)
              (site319c p rules))
            (SiteRange.join (site319f p rules)
              (site31a2 p rules)))
          (SiteRange.join (SiteRange.join (site31a4 p rules)
              (site31a8 p rules))
            (SiteRange.join (site31ab p rules)
              (SiteRange.join (site31b2 p rules)
                (site31b6 p rules))))))
      (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site31b8 p rules)
              (site31bb p rules))
            (SiteRange.join (site31bf p rules)
              (site31c2 p rules)))
          (SiteRange.join (SiteRange.join (site31c4 p rules)
              (site31c7 p rules))
            (SiteRange.join (site31c9 p rules)
              (SiteRange.join (site31cd p rules)
                (site31cf p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site31d5 p rules)
              (site31d8 p rules))
            (SiteRange.join (site31e0 p rules)
              (site31e4 p rules)))
          (SiteRange.join (SiteRange.join (site31e9 p rules)
              (site31ef p rules))
            (SiteRange.join (site31f3 p rules)
              (SiteRange.join (site31f7 p rules)
                (site31fb p rules)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site31ff p rules)
              (site3203 p rules))
            (SiteRange.join (site320a p rules)
              (site320d p rules)))
          (SiteRange.join (SiteRange.join (site3212 p rules)
              (site3214 p rules))
            (SiteRange.join (site321a p rules)
              (SiteRange.join (site321d p rules)
                (site3220 p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site3226 p rules)
              (site322a p rules))
            (SiteRange.join (site322e p rules)
              (site3230 p rules)))
          (SiteRange.join (SiteRange.join (site3237 p rules)
              (site323b p rules))
            (SiteRange.join (site323f p rules)
              (SiteRange.join (site3245 p rules)
                (site3248 p rules))))))
      (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site324e p rules)
              (site3251 p rules))
            (SiteRange.join (site3255 p rules)
              (site325a p rules)))
          (SiteRange.join (SiteRange.join (site3261 p rules)
              (site3264 p rules))
            (SiteRange.join (site3267 p rules)
              (SiteRange.join (site326c p rules)
                (site326e p rules)))))
        (SiteRange.join (SiteRange.join (SiteRange.join (site3274 p rules)
              (site3277 p rules))
            (SiteRange.join (site327c p rules)
              (SiteRange.join (site3280 p rules)
                (site3282 p rules))))
          (SiteRange.join (SiteRange.join (site3286 p rules)
              (site328a p rules))
            (SiteRange.join (site328e p rules)
              (SiteRange.join (site3293 p rules)
                (site3297 p rules))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
