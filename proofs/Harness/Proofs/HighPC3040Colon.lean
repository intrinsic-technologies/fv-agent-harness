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

private theorem site329b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x329b 0x329e :=
  High.covered (i := 0x329b) (b := 0x329e) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site329e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x329e 0x32a0 :=
  High.covered (i := 0x329e) (b := 0x32a0) (f := jumpForm)
    (bytes := [0x73,0x36]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 3 0x36 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32a0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32a0 0x32a3 :=
  High.covered (i := 0x32a0) (b := 0x32a3) (f := extendForm)
    (bytes := [0x0f,0xb6,0x10]) p rules.extend
    (byteLoad 2 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32a3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32a3 0x32aa :=
  High.covered (i := 0x32a3) (b := 0x32aa) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x0d,0x46,0x5f,0x02,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 1 (.rip 0x25f46) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32aa (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32aa 0x32ae :=
  High.covered (i := 0x32aa) (b := 0x32ae) (f := ReadAlu.Form)
    (bytes := [0x80,0x3c,0x0a,0x00]) p rules.read
    (compareMemory (am := (.sib 2 (some 1) 0 .none)) (n := 1) (len := 4)
      (fun _ => ⟨_,.cmp_m8_imm8 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x00,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32ae (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32ae 0x32b0 :=
  High.covered (i := 0x32ae) (b := 0x32b0) (f := jumpForm)
    (bytes := [0x74,0x22]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 4 0x22 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32b0 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32b0 0x32b3 :=
  High.covered (i := 0x32b0) (b := 0x32b3) (f := regAluForm)
    (bytes := [0x48,0xff,0xc0]) p rules.alu
    (arithmetic (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32b3 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32b3 0x32b6 :=
  High.covered (i := 0x32b3) (b := 0x32b6) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32b6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32b6 0x32bc :=
  High.covered (i := 0x32b6) (b := 0x32bc) (f := jumpForm)
    (bytes := [0x0f,0x84,0xea,0x0c,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xcea (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32bc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32bc 0x32bf :=
  High.covered (i := 0x32bc) (b := 0x32bf) (f := extendForm)
    (bytes := [0x0f,0xb6,0x10]) p rules.extend
    (byteLoad 2 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32bf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32bf 0x32c2 :=
  High.covered (i := 0x32bf) (b := 0x32c2) (f := regAluForm)
    (bytes := [0x48,0xff,0xc0]) p rules.alu
    (arithmetic (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32c2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32c2 0x32c9 :=
  High.covered (i := 0x32c2) (b := 0x32c9) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x0d,0x27,0x5f,0x02,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 1 (.rip 0x25f27) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32c9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32c9 0x32cd :=
  High.covered (i := 0x32c9) (b := 0x32cd) (f := ReadAlu.Form)
    (bytes := [0x80,0x3c,0x0a,0x00]) p rules.read
    (compareMemory (am := (.sib 2 (some 1) 0 .none)) (n := 1) (len := 4)
      (fun _ => ⟨_,.cmp_m8_imm8 (.sib 2 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x00,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32cd (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32cd 0x32cf :=
  High.covered (i := 0x32cd) (b := 0x32cf) (f := jumpForm)
    (bytes := [0x75,0xe4]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 5 0xe4 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32cf (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32cf 0x32d2 :=
  High.covered (i := 0x32cf) (b := 0x32d2) (f := regAluForm)
    (bytes := [0x48,0xff,0xc8]) p rules.alu
    (arithmetic (.dec_r64 0x48 0xc8 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32d2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32d2 0x32d6 :=
  High.covered (i := 0x32d2) (b := 0x32d6) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xa8]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32d6 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32d6 0x32d9 :=
  High.covered (i := 0x32d6) (b := 0x32d9) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32d9 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32d9 0x32df :=
  High.covered (i := 0x32d9) (b := 0x32df) (f := jumpForm)
    (bytes := [0x0f,0x84,0xc7,0x0c,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xcc7 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32df (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32df 0x32e2 :=
  High.covered (i := 0x32df) (b := 0x32e2) (f := ReadAlu.Form)
    (bytes := [0x80,0x38,0x3a]) p rules.read
    (compareMemory (am := (.base 0 .none)) (n := 1) (len := 3)
      (fun _ => ⟨_,.cmp_m8_imm8 (.base 0 .none) (by decide) (by decide) (by decide) 0x3a,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32e2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32e2 0x32e8 :=
  High.covered (i := 0x32e2) (b := 0x32e8) (f := jumpForm)
    (bytes := [0x0f,0x85,0xbe,0x0c,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 5 0xcbe (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32e8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32e8 0x32eb :=
  High.covered (i := 0x32e8) (b := 0x32eb) (f := regAluForm)
    (bytes := [0x48,0xff,0xc0]) p rules.alu
    (arithmetic (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32eb (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32eb 0x32ef :=
  High.covered (i := 0x32eb) (b := 0x32ef) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xa8]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32ef (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32ef 0x32f2 :=
  High.covered (i := 0x32ef) (b := 0x32f2) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32f2 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32f2 0x32f4 :=
  High.covered (i := 0x32f2) (b := 0x32f4) (f := jumpForm)
    (bytes := [0x73,0x31]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 3 0x31 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32f4 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32f4 0x32f8 :=
  High.covered (i := 0x32f4) (b := 0x32f8) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x75,0x90]) p rules.loadWord
    (loadWord 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32f8 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32f8 0x32fc :=
  High.covered (i := 0x32f8) (b := 0x32fc) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x5d,0x98]) p rules.loadWord
    (loadWord 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site32fc (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x32fc 0x3300 :=
  High.covered (i := 0x32fc) (b := 0x3300) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x4d,0x88]) p rules.loadWord
    (loadWord 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3300 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3300 0x3304 :=
  High.covered (i := 0x3300) (b := 0x3304) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x6d,0xc8]) p rules.loadWord
    (loadWord 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3304 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3304 0x3307 :=
  High.covered (i := 0x3304) (b := 0x3307) (f := extendForm)
    (bytes := [0x0f,0xb6,0x10]) p rules.extend
    (byteLoad 2 (.base 0 .none) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3307 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3307 0x330e :=
  High.covered (i := 0x3307) (b := 0x330e) (f := RegMove.form)
    (bytes := [0x48,0x8d,0x35,0xe2,0x5e,0x02,0x00]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 6 (.rip 0x25ee2) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site330e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x330e 0x3312 :=
  High.covered (i := 0x330e) (b := 0x3312) (f := ReadAlu.Form)
    (bytes := [0x80,0x3c,0x32,0x00]) p rules.read
    (compareMemory (am := (.sib 2 (some 6) 0 .none)) (n := 1) (len := 4)
      (fun _ => ⟨_,.cmp_m8_imm8 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x00,rfl,rfl⟩)
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3312 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3312 0x3314 :=
  High.covered (i := 0x3312) (b := 0x3314) (f := jumpForm)
    (bytes := [0x74,0x21]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 4 0x21 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3314 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3314 0x3317 :=
  High.covered (i := 0x3314) (b := 0x3317) (f := regAluForm)
    (bytes := [0x48,0xff,0xc0]) p rules.alu
    (arithmetic (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3317 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3317 0x331b :=
  High.covered (i := 0x3317) (b := 0x331b) (f := movStoreForm)
    (bytes := [0x48,0x89,0x45,0xa8]) p rules.storeWord
    (storeWord 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site331b (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x331b 0x331e :=
  High.covered (i := 0x331b) (b := 0x331e) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site331e (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x331e 0x3320 :=
  High.covered (i := 0x331e) (b := 0x3320) (f := jumpForm)
    (bytes := [0x75,0xe4]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc8 5 0xe4 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3320 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3320 0x3323 :=
  High.covered (i := 0x3320) (b := 0x3323) (f := RegMove.form)
    (bytes := [0x4c,0x89,0xc8]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xc8 (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3323 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3323 0x3325 :=
  High.covered (i := 0x3323) (b := 0x3325) (f := jumpForm)
    (bytes := [0xeb,0x10]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jmp8 0x10 (by rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3325 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3325 0x3329 :=
  High.covered (i := 0x3325) (b := 0x3329) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x75,0x90]) p rules.loadWord
    (loadWord 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3329 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3329 0x332d :=
  High.covered (i := 0x3329) (b := 0x332d) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x5d,0x98]) p rules.loadWord
    (loadWord 0x4c (by decide) 3 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site332d (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x332d 0x3331 :=
  High.covered (i := 0x332d) (b := 0x3331) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x4d,0x88]) p rules.loadWord
    (loadWord 0x48 (by decide) 1 (.base 5 (.d8 0x88)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3331 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3331 0x3335 :=
  High.covered (i := 0x3331) (b := 0x3335) (f := movLoadForm)
    (bytes := [0x4c,0x8b,0x6d,0xc8]) p rules.loadWord
    (loadWord 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3335 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3335 0x3338 :=
  High.covered (i := 0x3335) (b := 0x3338) (f := loadForm)
    (bytes := [0x8b,0x55,0xa0]) p rules.load
    (readData (.r32Low 2 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3338 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3338 0x333a :=
  High.covered (i := 0x3338) (b := 0x333a) (f := RegMove.form)
    (bytes := [0x89,0xc6]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.mov_r32_r32 0xc6 (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site333a (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x333a 0x333c :=
  High.covered (i := 0x333a) (b := 0x333c) (f := regAluForm)
    (bytes := [0x29,0xd6]) p rules.alu
    (arithmetic (.sub_r32_r32 0xd6 (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site333c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x333c 0x3340 :=
  High.covered (i := 0x333c) (b := 0x3340) (f := movLoadForm)
    (bytes := [0x48,0x8b,0x55,0xd0]) p rules.loadWord
    (loadWord 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3340 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3340 0x3344 :=
  High.covered (i := 0x3340) (b := 0x3344) (f := RegMove.form)
    (bytes := [0x4c,0x8d,0x3c,0x92]) p rules.move
    (preserves (fun _ _ _ _ => ⟨.lea_r64 0x4c (by decide) 7 (.sib 2 (some 2) 2 .none) (by decide) (by decide) (by decide),rfl⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3344 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3344 0x3349 :=
  High.covered (i := 0x3344) (b := 0x3349) (f := storeForm)
    (bytes := [0x43,0x89,0x74,0xba,0x0c]) p rules.store
    (writeData (.mov_m32_r32 0x43 (by decide) 6 (.sib 10 (some 15) 2 (.d8 0xc)) (by decide) (by decide) (by decide))
      rfl rfl (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site3349 (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x3349 0x334c :=
  High.covered (i := 0x3349) (b := 0x334c) (f := regAluForm)
    (bytes := [0x4c,0x39,0xc8]) p rules.alu
    (arithmetic (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide)) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem site334c (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x334c 0x3350 :=
  High.covered (i := 0x334c) (b := 0x3350) (f := jumpForm)
    (bytes := [0x0f,0x84,0x54,0x0c,0x00,0x00]) p rules.branch
    (preserves (fun _ _ ip _ =>
      ⟨.jcc32 4 0xc54 (condition (by decide +kernel))
        (by intro _; rw [ip]; decide),fun _ h => h⟩) (by decide +kernel))
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem colonRange (p : Horizon r k t) (rules : Rules) : SiteRange r t 0x329b 0x3350 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site329b p rules)
            (SiteRange.join (site329e p rules)
              (site32a0 p rules)))
          (SiteRange.join (site32a3 p rules)
            (SiteRange.join (site32aa p rules)
              (site32ae p rules))))
        (SiteRange.join (SiteRange.join (site32b0 p rules)
            (SiteRange.join (site32b3 p rules)
              (site32b6 p rules)))
          (SiteRange.join (site32bc p rules)
            (SiteRange.join (site32bf p rules)
              (site32c2 p rules)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (site32c9 p rules)
            (SiteRange.join (site32cd p rules)
              (site32cf p rules)))
          (SiteRange.join (site32d2 p rules)
            (SiteRange.join (site32d6 p rules)
              (site32d9 p rules))))
        (SiteRange.join (SiteRange.join (site32df p rules)
            (SiteRange.join (site32e2 p rules)
              (site32e8 p rules)))
          (SiteRange.join (SiteRange.join (site32eb p rules)
              (site32ef p rules))
            (SiteRange.join (site32f2 p rules)
              (site32f4 p rules))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (site32f8 p rules)
            (SiteRange.join (site32fc p rules)
              (site3300 p rules)))
          (SiteRange.join (site3304 p rules)
            (SiteRange.join (site3307 p rules)
              (site330e p rules))))
        (SiteRange.join (SiteRange.join (site3312 p rules)
            (SiteRange.join (site3314 p rules)
              (site3317 p rules)))
          (SiteRange.join (site331b p rules)
            (SiteRange.join (site331e p rules)
              (site3320 p rules)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (site3323 p rules)
            (SiteRange.join (site3325 p rules)
              (site3329 p rules)))
          (SiteRange.join (site332d p rules)
            (SiteRange.join (site3331 p rules)
              (site3335 p rules))))
        (SiteRange.join (SiteRange.join (site3338 p rules)
            (SiteRange.join (site333a p rules)
              (site333c p rules)))
          (SiteRange.join (SiteRange.join (site3340 p rules)
              (site3344 p rules))
            (SiteRange.join (site3349 p rules)
              (site334c p rules)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
