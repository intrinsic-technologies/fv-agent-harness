import Harness.Proofs.HighPC2100Forms

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem part21ee (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x21ee 0x2201 := by
  have s21ee := High.covered (i := 0x21ee) (b := 0x21ef) (f := stackForm)
    (bytes := [0x55]) p rules.stack
    (Cert.push (fun _ h => .push 0x55 (by decide) h))
    (Ops.pinned21ee (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21ef := High.covered (i := 0x21ef) (b := 0x21f2) (f := RegMove.form)
    (bytes := [0x48, 0x89, 0xe5]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
    (Ops.pinned21ef (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21f2 := High.covered (i := 0x21f2) (b := 0x21f4) (f := stackForm)
    (bytes := [0x41, 0x57]) p rules.stack
    (Cert.push (fun _ h => .pushRex 0x41 0x57 (by decide) (by decide) h))
    (Ops.pinned21f2 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21f4 := High.covered (i := 0x21f4) (b := 0x21f6) (f := stackForm)
    (bytes := [0x41, 0x56]) p rules.stack
    (Cert.push (fun _ h => .pushRex 0x41 0x56 (by decide) (by decide) h))
    (Ops.pinned21f4 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21f6 := High.covered (i := 0x21f6) (b := 0x21f7) (f := stackForm)
    (bytes := [0x53]) p rules.stack
    (Cert.push (fun _ h => .push 0x53 (by decide) h))
    (Ops.pinned21f6 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21f7 := High.covered (i := 0x21f7) (b := 0x21f8) (f := stackForm)
    (bytes := [0x50]) p rules.stack
    (Cert.push (fun _ h => .push 0x50 (by decide) h))
    (Ops.pinned21f7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21f8 := High.covered (i := 0x21f8) (b := 0x21fa) (f := regLogicForm)
    (bytes := [0x31, 0xdb]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xdb (by decide)))
    (Ops.pinned21f8 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21fa := High.covered (i := 0x21fa) (b := 0x2201) (f := RegMove.form)
    (bytes := [0x4c, 0x8d, 0x35, 0x8f, 0x24, 0x16, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x4c (by decide) 6 (.rip 0x16248f) (by decide) (by decide) (by decide)))
    (Ops.pinned21fa (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s21ee s21ef) (SiteRange.join s21f2 s21f4)) (SiteRange.join (SiteRange.join s21f6 s21f7) (SiteRange.join s21f8 s21fa))

private theorem part2201 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2201 0x2221 := by
  have s2201 := High.covered (i := 0x2201) (b := 0x2204) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xff]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))
    (Ops.pinned2201 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2204 := High.covered (i := 0x2204) (b := 0x220a) (f := loadForm)
    (bytes := [0x8b, 0x05, 0x7a, 0x24, 0x16, 0x00]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x16247a).addr s (offsetBy (pcAt 0x2204) 6)) 4 := op
      exact ⟨_, ⟨_, _, _, _, _, .r32Low 0 (.rip 0x16247a) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x2204)⟩)
    (Ops.pinned2204 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s220a := High.covered (i := 0x220a) (b := 0x220c) (f := regAluForm)
    (bytes := [0xff, 0xc0]) p rules.alu
    (Cert.inc (.inc_r32 0xc0 (by decide) (by decide)))
    (Ops.pinned220a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s220c := High.covered (i := 0x220c) (b := 0x2212) (f := storeForm)
    (bytes := [0x89, 0x05, 0x72, 0x24, 0x16, 0x00]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x162472).addr s (offsetBy (pcAt 0x220c) 6)) 4 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m32_r32_low 0 (.rip 0x162472) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x220c)⟩)
    (Ops.pinned220c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2212 := High.covered (i := 0x2212) (b := 0x2217) (f := regAluForm)
    (bytes := [0x3d, 0x00, 0x00, 0x01, 0x00]) p rules.alu
    (Cert.alu (.cmp_eax_imm32 0x10000))
    (Ops.pinned2212 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2217 := High.covered (i := 0x2217) (b := 0x2219) (f := jumpForm)
    (bytes := [0x77, 0x3b]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 7 0x3b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2217 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2219 := High.covered (i := 0x2219) (b := 0x221e) (f := callForm)
    (bytes := [0xe8, 0x27, 0x01, 0x00, 0x00]) p rules.call
    (Cert.call 0x127)
    (Ops.pinned2219 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s221e := High.covered (i := 0x221e) (b := 0x2221) (f := regAluForm)
    (bytes := [0x83, 0xf8, 0x09]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0x9 (by decide) (by decide)))
    (Ops.pinned221e (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2201 s2204) (SiteRange.join s220a s220c)) (SiteRange.join (SiteRange.join s2212 s2217) (SiteRange.join s2219 s221e))

private theorem part2221 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2221 0x2237 := by
  have s2221 := High.covered (i := 0x2221) (b := 0x2223) (f := jumpForm)
    (bytes := [0x74, 0x0d]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0xd
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2221 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2223 := High.covered (i := 0x2223) (b := 0x2226) (f := regAluForm)
    (bytes := [0x83, 0xf8, 0x0d]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0xd (by decide) (by decide)))
    (Ops.pinned2223 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2226 := High.covered (i := 0x2226) (b := 0x2228) (f := jumpForm)
    (bytes := [0x74, 0x1a]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x1a
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2226 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2228 := High.covered (i := 0x2228) (b := 0x222b) (f := RegMove.form)
    (bytes := [0x8d, 0x48, 0x81]) p rules.move
    (Cert.move (.lea_r32 1 (.base 0 (.d8 0x81)) (by decide) (by decide) (by decide)))
    (Ops.pinned2228 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s222b := High.covered (i := 0x222b) (b := 0x222e) (f := regAluForm)
    (bytes := [0x83, 0xf9, 0xa1]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf9 0xa1 (by decide) (by decide)))
    (Ops.pinned222b (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s222e := High.covered (i := 0x222e) (b := 0x2230) (f := jumpForm)
    (bytes := [0x72, 0x24]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 2 0x24
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned222e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2230 := High.covered (i := 0x2230) (b := 0x2234) (f := storeForm)
    (bytes := [0x43, 0x88, 0x04, 0x37]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.sib 15 (some 14) 0 .none).addr s (offsetBy (pcAt 0x2230) 4)) 1 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m8_r8_rex 0x43 (by decide) 0 (.sib 15 (some 14) 0 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x2230)⟩)
    (Ops.pinned2230 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2234 := High.covered (i := 0x2234) (b := 0x2237) (f := regAluForm)
    (bytes := [0x49, 0xff, 0xc7]) p rules.alu
    (Cert.inc (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)))
    (Ops.pinned2234 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2221 s2223) (SiteRange.join s2226 s2228)) (SiteRange.join (SiteRange.join s222b s222e) (SiteRange.join s2230 s2234))

private theorem part2237 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2237 0x2254 := by
  have s2237 := High.covered (i := 0x2237) (b := 0x223e) (f := regAluForm)
    (bytes := [0x49, 0x81, 0xff, 0x01, 0x20, 0x00, 0x00]) p rules.alu
    (Cert.alu (.cmp_r64_imm32 0x49 0xff 0x2001 (by decide) (by decide) (by decide)))
    (Ops.pinned2237 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s223e := High.covered (i := 0x223e) (b := 0x2240) (f := jumpForm)
    (bytes := [0x75, 0xc4]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 5 0xc4
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned223e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2240 := High.covered (i := 0x2240) (b := 0x2242) (f := jumpForm)
    (bytes := [0xeb, 0x12]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x12 (by rw [ip]; decide)))
    (Ops.pinned2240 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2242 := High.covered (i := 0x2242) (b := 0x2247) (f := storeForm)
    (bytes := [0x43, 0xc6, 0x04, 0x37, 0x00]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.sib 15 (some 14) 0 .none).addr s (offsetBy (pcAt 0x2242) 5)) 1 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m8_imm8_rex 0x43 (by decide) (.sib 15 (some 14) 0 .none) (by decide) (by decide) (by decide) 0x0,
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x2242)⟩)
    (Ops.pinned2242 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2247 := High.covered (i := 0x2247) (b := 0x224c) (f := callForm)
    (bytes := [0xe8, 0xf9, 0x00, 0x00, 0x00]) p rules.call
    (Cert.call 0xf9)
    (Ops.pinned2247 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s224c := High.covered (i := 0x224c) (b := 0x224e) (f := regLogicForm)
    (bytes := [0x31, 0xdb]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xdb (by decide)))
    (Ops.pinned224c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s224e := High.covered (i := 0x224e) (b := 0x2251) (f := regAluForm)
    (bytes := [0x83, 0xf8, 0x0a]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0xa (by decide) (by decide)))
    (Ops.pinned224e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2251 := High.covered (i := 0x2251) (b := 0x2254) (f := condForm)
    (bytes := [0x0f, 0x94, 0xc3]) p rules.cond
    (Cert.cond 4 (.set8 0xc3 (by decide) (by decide)))
    (Ops.pinned2251 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2237 s223e) (SiteRange.join s2240 s2242)) (SiteRange.join (SiteRange.join s2247 s224c) (SiteRange.join s224e s2251))

private theorem part2254 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2254 0x2262 := by
  have s2254 := High.covered (i := 0x2254) (b := 0x2256) (f := RegMove.form)
    (bytes := [0x89, 0xd8]) p rules.move
    (Cert.move (.mov_r32_r32 0xd8 (by decide)))
    (Ops.pinned2254 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2256 := High.covered (i := 0x2256) (b := 0x225a) (f := regAluForm)
    (bytes := [0x48, 0x83, 0xc4, 0x08]) p rules.alu
    (Cert.alu (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))
    (Ops.pinned2256 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s225a := High.covered (i := 0x225a) (b := 0x225b) (f := stackForm)
    (bytes := [0x5b]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5b (by decide) h))
    (Ops.pinned225a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s225b := High.covered (i := 0x225b) (b := 0x225d) (f := stackForm)
    (bytes := [0x41, 0x5e]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) h))
    (Ops.pinned225b (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s225d := High.covered (i := 0x225d) (b := 0x225f) (f := stackForm)
    (bytes := [0x41, 0x5f]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) h))
    (Ops.pinned225d (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s225f := High.covered (i := 0x225f) (b := 0x2260) (f := stackForm)
    (bytes := [0x5d]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5d (by decide) h))
    (Ops.pinned225f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2260 := High.covered (i := 0x2260) (b := 0x2261) (f := retForm)
    (bytes := [0xc3]) p rules.ret
    (Cert.ret (i := 0x2260))
    (Ops.pinned2260 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2261 := High.covered (i := 0x2261) (b := 0x2262) (f := stackForm)
    (bytes := [0x55]) p rules.stack
    (Cert.push (fun _ h => .push 0x55 (by decide) h))
    (Ops.pinned2261 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2254 s2256) (SiteRange.join s225a s225b)) (SiteRange.join (SiteRange.join s225d s225f) (SiteRange.join s2260 s2261))

private theorem part2262 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2262 0x2277 := by
  have s2262 := High.covered (i := 0x2262) (b := 0x2265) (f := RegMove.form)
    (bytes := [0x48, 0x89, 0xe5]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
    (Ops.pinned2262 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2265 := High.covered (i := 0x2265) (b := 0x2267) (f := loadForm)
    (bytes := [0x8a, 0x07]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy (pcAt 0x2265) 2)) 1 := op
      exact ⟨_, ⟨_, _, _, _, _, .r8 0 (.base 7 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x2265)⟩)
    (Ops.pinned2265 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2267 := High.covered (i := 0x2267) (b := 0x2269) (f := regLogicForm)
    (bytes := [0x84, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))
    (Ops.pinned2267 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2269 := High.covered (i := 0x2269) (b := 0x226b) (f := jumpForm)
    (bytes := [0x74, 0x25]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x25
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2269 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s226b := High.covered (i := 0x226b) (b := 0x226e) (f := regAluForm)
    (bytes := [0x48, 0xff, 0xc7]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))
    (Ops.pinned226b (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s226e := High.covered (i := 0x226e) (b := 0x2271) (f := RegMove.form)
    (bytes := [0x0f, 0xbe, 0xc0]) p rules.move
    (Cert.move (.movsx_r32_r8 0xc0 (by decide) (by decide)))
    (Ops.pinned226e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2271 := High.covered (i := 0x2271) (b := 0x2274) (f := RegMove.form)
    (bytes := [0x8d, 0x48, 0xbf]) p rules.move
    (Cert.move (.lea_r32 1 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide)))
    (Ops.pinned2271 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2274 := High.covered (i := 0x2274) (b := 0x2277) (f := RegMove.form)
    (bytes := [0x8d, 0x50, 0x20]) p rules.move
    (Cert.move (.lea_r32 2 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide)))
    (Ops.pinned2274 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2262 s2265) (SiteRange.join s2267 s2269)) (SiteRange.join (SiteRange.join s226b s226e) (SiteRange.join s2271 s2274))

private theorem part2277 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2277 0x228c := by
  have s2277 := High.covered (i := 0x2277) (b := 0x227a) (f := regAluForm)
    (bytes := [0x83, 0xf9, 0x1a]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf9 0x1a (by decide) (by decide)))
    (Ops.pinned2277 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s227a := High.covered (i := 0x227a) (b := 0x227d) (f := condForm)
    (bytes := [0x0f, 0x43, 0xd0]) p rules.cond
    (Cert.cond 3 (.cmov32 0xd0 (by decide)))
    (Ops.pinned227a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s227d := High.covered (i := 0x227d) (b := 0x2280) (f := extendForm)
    (bytes := [0x0f, 0xbe, 0x06]) p rules.extend
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 6 .none).addr s (offsetBy (pcAt 0x227d) 3)) 1 := op
      exact ⟨knownAt (pcAt 0x227d), ⟨fun _ h => h, 0, (.base 6 .none), 1, by decide,
        .plain 0xbe 1 (by decide) rfl rfl, by rw [ip]; exact data.span⟩, Cert.preserve (i := 0x227d)⟩)
    (Ops.pinned227d (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2280 := High.covered (i := 0x2280) (b := 0x2282) (f := regAluForm)
    (bytes := [0x39, 0xc2]) p rules.alu
    (Cert.alu (.cmp_r32_r32 0xc2 (by decide)))
    (Ops.pinned2280 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2282 := High.covered (i := 0x2282) (b := 0x2284) (f := jumpForm)
    (bytes := [0x75, 0x16]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x16
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2282 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2284 := High.covered (i := 0x2284) (b := 0x2287) (f := regAluForm)
    (bytes := [0x48, 0xff, 0xc6]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc6 (by decide) (by decide) (by decide)))
    (Ops.pinned2284 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2287 := High.covered (i := 0x2287) (b := 0x2289) (f := loadForm)
    (bytes := [0x8a, 0x07]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy (pcAt 0x2287) 2)) 1 := op
      exact ⟨_, ⟨_, _, _, _, _, .r8 0 (.base 7 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x2287)⟩)
    (Ops.pinned2287 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2289 := High.covered (i := 0x2289) (b := 0x228c) (f := regAluForm)
    (bytes := [0x48, 0xff, 0xc7]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))
    (Ops.pinned2289 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2277 s227a) (SiteRange.join s227d s2280)) (SiteRange.join (SiteRange.join s2282 s2284) (SiteRange.join s2287 s2289))

private theorem part228c (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x228c 0x229d := by
  have s228c := High.covered (i := 0x228c) (b := 0x228e) (f := regLogicForm)
    (bytes := [0x84, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))
    (Ops.pinned228c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s228e := High.covered (i := 0x228e) (b := 0x2290) (f := jumpForm)
    (bytes := [0x75, 0xde]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 5 0xde
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned228e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2290 := High.covered (i := 0x2290) (b := 0x2292) (f := regLogicForm)
    (bytes := [0x31, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xc0 (by decide)))
    (Ops.pinned2290 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2292 := High.covered (i := 0x2292) (b := 0x2295) (f := ReadAlu.Form)
    (bytes := [0x80, 0x3e, 0x00]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 6 .none).addr s (offsetBy (pcAt 0x2292) 3)) 1 := op
      refine ⟨(liveOut 0x2292).getLsbD, ⟨_, _, _, _, .cmp_m8_imm8 (.base 6 .none) (by decide) (by decide) (by decide) 0x0,
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.zf rfl).project (by decide))
    (Ops.pinned2292 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2295 := High.covered (i := 0x2295) (b := 0x2298) (f := condForm)
    (bytes := [0x0f, 0x94, 0xc0]) p rules.cond
    (Cert.cond 4 (.set8 0xc0 (by decide) (by decide)))
    (Ops.pinned2295 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2298 := High.covered (i := 0x2298) (b := 0x229a) (f := jumpForm)
    (bytes := [0xeb, 0x02]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x2 (by rw [ip]; decide)))
    (Ops.pinned2298 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s229a := High.covered (i := 0x229a) (b := 0x229c) (f := regLogicForm)
    (bytes := [0x31, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xc0 (by decide)))
    (Ops.pinned229a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s229c := High.covered (i := 0x229c) (b := 0x229d) (f := stackForm)
    (bytes := [0x5d]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5d (by decide) h))
    (Ops.pinned229c (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s228c s228e) (SiteRange.join s2290 s2292)) (SiteRange.join (SiteRange.join s2295 s2298) (SiteRange.join s229a s229c))

private theorem part229d (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x229d 0x229e := by
  have s229d := High.covered (i := 0x229d) (b := 0x229e) (f := retForm)
    (bytes := [0xc3]) p rules.ret
    (Cert.ret (i := 0x229d))
    (Ops.pinned229d (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact s229d

theorem linesRange (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x21ee 0x229e :=
  SiteRange.join
    (SiteRange.join
    (SiteRange.join (part21ee rules p) (part2201 rules p))
    (SiteRange.join (part2221 rules p) (part2237 rules p)))
    (SiteRange.join
    (SiteRange.join (part2254 rules p) (part2262 rules p))
    (SiteRange.join (part2277 rules p)
    (SiteRange.join (part228c rules p) (part229d rules p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
