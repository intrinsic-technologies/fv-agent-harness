import Harness.Proofs.HighPC1bdaRules

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem cert1cb1 : High.Supports regLogicForm 0x1cb1 [0x45, 0x31, 0xFF] :=
  logic (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide)

private theorem cert1cb4 : High.Supports extendForm 0x1cb4 [0x41, 0x0F, 0xBE, 0x34, 0x17] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.sib 15 (some 2) 0 .none).addr s (offsetBy (pcAt 0x1cb4) 5)) 1 := access
  exact ⟨knownAt (pcAt 0x1cb4), ⟨fun _ h => h, 6, (.sib 15 (some 2) 0 .none), 1, by decide,
    .rex 0xbe 1 (by decide) 0x41 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1cb4) (by decide)⟩

private theorem cert1cb9 : High.Supports RegMove.form 0x1cb9 [0x8D, 0x4E, 0xBF] :=
  move (.lea_r32 1 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1cbc : High.Supports RegMove.form 0x1cbc [0x8D, 0x46, 0x20] :=
  move (.lea_r32 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1cbf : High.Supports regAluForm 0x1cbf [0x83, 0xF9, 0x1A] :=
  arithmetic (.cmp_r32_imm8 0xf9 0x1a (by decide) (by decide)) (by decide)

private theorem cert1cc2 : High.Supports condForm 0x1cc2 [0x0F, 0x43, 0xC6] :=
  cmov 3 (.cmov32 0xc6 (by decide))
    (by intro f h; cases f <;> revert h <;> decide) (by decide)

private theorem cert1cc5 : High.Supports regAluForm 0x1cc5 [0x83, 0xF8, 0x61] :=
  arithmetic (.cmp_r32_imm8 0xf8 0x61 (by decide) (by decide)) (by decide)

private theorem cert1cc8 : High.Supports jumpForm 0x1cc8 [0x7C, 0x0F] :=
  jump (fun _ ip => .jcc8 12 0xf
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1cca : High.Supports RegMove.form 0x1cca [0x8D, 0x4E, 0xD0] :=
  move (.lea_r32 1 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1ccd : High.Supports regAluForm 0x1ccd [0x80, 0xF9, 0x0A] :=
  arithmetic (.cmp_r8_imm8 0xf9 0xa (by decide) (by decide) (by decide)) (by decide)

private theorem range1cb1 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1cb1 0x1cd0 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1cb4) p rules.logic cert1cb1
      (Ops.pinned1cb1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cb9) p rules.extend cert1cb4
      (Ops.pinned1cb4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1cbc) p rules.move cert1cb9
      (Ops.pinned1cb9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1cbf) p rules.move cert1cbc
      (Ops.pinned1cbc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cc2) p rules.arithmetic cert1cbf
      (Ops.pinned1cbf (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1cc5) p rules.cond cert1cc2
      (Ops.pinned1cc2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cc8) p rules.arithmetic cert1cc5
      (Ops.pinned1cc5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1cca) p rules.jump cert1cc8
      (Ops.pinned1cc8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1ccd) p rules.move cert1cca
      (Ops.pinned1cca (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cd0) p rules.arithmetic cert1ccd
      (Ops.pinned1ccd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1cd0 : High.Supports jumpForm 0x1cd0 [0x72, 0x2A] :=
  jump (fun _ ip => .jcc8 2 0x2a
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1cd2 : High.Supports regAluForm 0x1cd2 [0x83, 0xF8, 0x7B] :=
  arithmetic (.cmp_r32_imm8 0xf8 0x7b (by decide) (by decide)) (by decide)

private theorem cert1cd5 : High.Supports jumpForm 0x1cd5 [0x73, 0x09] :=
  jump (fun _ ip => .jcc8 3 0x9
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1cd7 : High.Supports jumpForm 0x1cd7 [0xEB, 0x23] :=
  jump (fun _ ip => .jmp8 0x23 (by rw [ip]; decide)) (by decide)

private theorem cert1cd9 : High.Supports RegMove.form 0x1cd9 [0x8D, 0x46, 0xD0] :=
  move (.lea_r32 0 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1cdc : High.Supports regAluForm 0x1cdc [0x3C, 0x0A] :=
  arithmetic (.cmp_al_imm8 0xa) (by decide)

private theorem cert1cde : High.Supports jumpForm 0x1cde [0x72, 0x1C] :=
  jump (fun _ ip => .jcc8 2 0x1c
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1ce0 : High.Supports RegMove.form 0x1ce0 [0x48, 0x8D, 0x3D, 0xC7, 0x58, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 7 (.rip 0x258c7) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1ce7 : High.Supports relativeCall 0x1ce7 [0xE8, 0x51, 0xE4, 0xFF, 0xFF] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1ce7), ⟨rfl, 0xffffe451, rfl, (by rw [ip]; decide),
    ⟨rfl, m.perms.2⟩⟩, preserve (i := 0x1ce7) (by decide)⟩

private theorem cert1cec : High.Supports RegMove.form 0x1cec [0x48, 0x8D, 0x15, 0x9D, 0x29, 0x16, 0x00] :=
  move (.lea_r64 0x48 (by decide) 2 (.rip 0x16299d) (by decide) (by decide) (by decide)) (by decide)

private theorem range1cd0 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1cd0 0x1cf3 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1cd2) p rules.jump cert1cd0
      (Ops.pinned1cd0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cd5) p rules.arithmetic cert1cd2
      (Ops.pinned1cd2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1cd7) p rules.jump cert1cd5
      (Ops.pinned1cd5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1cd9) p rules.jump cert1cd7
      (Ops.pinned1cd7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cdc) p rules.move cert1cd9
      (Ops.pinned1cd9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1cde) p rules.arithmetic cert1cdc
      (Ops.pinned1cdc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1ce0) p rules.jump cert1cde
      (Ops.pinned1cde (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1ce7) p rules.move cert1ce0
      (Ops.pinned1ce0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1cec) p rules.call cert1ce7
      (Ops.pinned1ce7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cf3) p rules.move cert1cec
      (Ops.pinned1cec (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1cf3 : High.Supports regLogicForm 0x1cf3 [0x48, 0x85, 0xC0] :=
  logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide)

private theorem cert1cf6 : High.Supports jumpForm 0x1cf6 [0x0F, 0x84, 0x65, 0x04, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x465
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1cfc : High.Supports regAluForm 0x1cfc [0x49, 0xFF, 0xC7] :=
  count (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1cff : High.Supports regAluForm 0x1cff [0x4D, 0x39, 0xFD] :=
  arithmetic (.cmp_r64_r64 0x4d 0xfd (by decide) (by decide)) (by decide)

private theorem cert1d02 : High.Supports jumpForm 0x1d02 [0x75, 0xB0] :=
  jump (fun _ ip => .jcc8 5 0xb0
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d04 : High.Supports storeForm 0x1d04 [0x41, 0xC6, 0x04, 0x24, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.sib 12 none 0 .none).addr s (offsetBy (pcAt 0x1d04) 5)) 1 := access
  exact ⟨knownAt (pcAt 0x1d04), ⟨(.sib 12 none 0 .none), 5, 8, _,
    .mov_m8_imm8_rex 0x41 (by decide) (.sib 12 none 0 .none) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1d04) (by decide)⟩

private theorem cert1d09 : High.Supports RegMove.form 0x1d09 [0x4D, 0x89, 0xE5] :=
  move (.mov_r64_r64 0x4d 0xe5 (by decide) (by decide)) (by decide)

private theorem cert1d0c : High.Supports regAluForm 0x1d0c [0x49, 0xFF, 0xC4] :=
  count (.inc_r64 0x49 0xc4 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d0f : High.Supports extendForm 0x1d0f [0x41, 0x0F, 0xB6, 0x45, 0x01] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 13 (.d8 0x1)).addr s (offsetBy (pcAt 0x1d0f) 5)) 1 := access
  exact ⟨knownAt (pcAt 0x1d0f), ⟨fun _ h => h, 0, (.base 13 (.d8 0x1)), 1, by decide,
    .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1d0f) (by decide)⟩

private theorem cert1d14 : High.Supports regAluForm 0x1d14 [0x83, 0xF8, 0x09] :=
  arithmetic (.cmp_r32_imm8 0xf8 0x9 (by decide) (by decide)) (by decide)

private theorem range1cf3 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1cf3 0x1d17 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1cf6) p rules.logic cert1cf3
      (Ops.pinned1cf3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cfc) p rules.jump cert1cf6
      (Ops.pinned1cf6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1cff) p rules.arithmetic cert1cfc
      (Ops.pinned1cfc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d02) p rules.arithmetic cert1cff
      (Ops.pinned1cff (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d04) p rules.jump cert1d02
      (Ops.pinned1d02 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1d09) p rules.store cert1d04
      (Ops.pinned1d04 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d0c) p rules.move cert1d09
      (Ops.pinned1d09 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d0f) p rules.arithmetic cert1d0c
      (Ops.pinned1d0c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d14) p rules.extend cert1d0f
      (Ops.pinned1d0f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d17) p rules.arithmetic cert1d14
      (Ops.pinned1d14 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1d17 : High.Supports jumpForm 0x1d17 [0x74, 0xF0] :=
  jump (fun _ ip => .jcc8 4 0xf0
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d19 : High.Supports regAluForm 0x1d19 [0x83, 0xF8, 0x20] :=
  arithmetic (.cmp_r32_imm8 0xf8 0x20 (by decide) (by decide)) (by decide)

private theorem cert1d1c : High.Supports jumpForm 0x1d1c [0x74, 0xEB] :=
  jump (fun _ ip => .jcc8 4 0xeb
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d1e : High.Supports RegMove.form 0x1d1e [0x4C, 0x89, 0xE7] :=
  move (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)) (by decide)

private theorem cert1d21 : High.Supports relativeCall 0x1d21 [0xE8, 0xA2, 0xE3, 0xFF, 0xFF] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1d21), ⟨rfl, 0xffffe3a2, rfl, (by rw [ip]; decide),
    ⟨rfl, m.perms.2⟩⟩, preserve (i := 0x1d21) (by decide)⟩

private theorem cert1d26 : High.Supports regLogicForm 0x1d26 [0x48, 0x85, 0xC0] :=
  logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide)

private theorem cert1d29 : High.Supports RegMove.form 0x1d29 [0x49, 0x89, 0xDF] :=
  move (.mov_r64_r64 0x49 0xdf (by decide) (by decide)) (by decide)

private theorem cert1d2c : High.Supports jumpForm 0x1d2c [0x7E, 0x23] :=
  jump (fun _ ip => .jcc8 14 0x23
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d2e : High.Supports regAluForm 0x1d2e [0x48, 0x83, 0xC0, 0x02] :=
  arithmetic (.add_r64_imm8 0x48 0xc0 0x2 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d32 : High.Supports extendForm 0x1d32 [0x41, 0x0F, 0xB6, 0x4C, 0x05, 0xFE] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.sib 13 (some 0) 0 (.d8 0xfe)).addr s (offsetBy (pcAt 0x1d32) 6)) 1 := access
  exact ⟨knownAt (pcAt 0x1d32), ⟨fun _ h => h, 1, (.sib 13 (some 0) 0 (.d8 0xfe)), 1, by decide,
    .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1d32) (by decide)⟩

private theorem range1d17 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1d17 0x1d38 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1d19) p rules.jump cert1d17
      (Ops.pinned1d17 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d1c) p rules.arithmetic cert1d19
      (Ops.pinned1d19 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d1e) p rules.jump cert1d1c
      (Ops.pinned1d1c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d21) p rules.move cert1d1e
      (Ops.pinned1d1e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d26) p rules.call cert1d21
      (Ops.pinned1d21 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1d29) p rules.logic cert1d26
      (Ops.pinned1d26 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d2c) p rules.move cert1d29
      (Ops.pinned1d29 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d2e) p rules.jump cert1d2c
      (Ops.pinned1d2c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d32) p rules.arithmetic cert1d2e
      (Ops.pinned1d2e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d38) p rules.extend cert1d32
      (Ops.pinned1d32 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1d38 : High.Supports regAluForm 0x1d38 [0x83, 0xF9, 0x20] :=
  arithmetic (.cmp_r32_imm8 0xf9 0x20 (by decide) (by decide)) (by decide)

private theorem cert1d3b : High.Supports jumpForm 0x1d3b [0x74, 0x05] :=
  jump (fun _ ip => .jcc8 4 0x5
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d3d : High.Supports regAluForm 0x1d3d [0x83, 0xF9, 0x09] :=
  arithmetic (.cmp_r32_imm8 0xf9 0x9 (by decide) (by decide)) (by decide)

private theorem cert1d40 : High.Supports jumpForm 0x1d40 [0x75, 0x0F] :=
  jump (fun _ ip => .jcc8 5 0xf
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d42 : High.Supports storeForm 0x1d42 [0x41, 0xC6, 0x44, 0x05, 0xFE, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.sib 13 (some 0) 0 (.d8 0xfe)).addr s (offsetBy (pcAt 0x1d42) 6)) 1 := access
  exact ⟨knownAt (pcAt 0x1d42), ⟨(.sib 13 (some 0) 0 (.d8 0xfe)), 6, 8, _,
    .mov_m8_imm8_rex 0x41 (by decide) (.sib 13 (some 0) 0 (.d8 0xfe)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1d42) (by decide)⟩

private theorem cert1d48 : High.Supports regAluForm 0x1d48 [0x48, 0xFF, 0xC8] :=
  count (.dec_r64 0x48 0xc8 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d4b : High.Supports regAluForm 0x1d4b [0x48, 0x83, 0xF8, 0x02] :=
  arithmetic (.cmp_r64_imm8 0x48 0xf8 0x2 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d4f : High.Supports jumpForm 0x1d4f [0x77, 0xE1] :=
  jump (fun _ ip => .jcc8 7 0xe1
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem range1d38 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1d38 0x1d51 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1d3b) p rules.arithmetic cert1d38
      (Ops.pinned1d38 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d3d) p rules.jump cert1d3b
      (Ops.pinned1d3b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d40) p rules.arithmetic cert1d3d
      (Ops.pinned1d3d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d42) p rules.jump cert1d40
      (Ops.pinned1d40 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1d48) p rules.store cert1d42
      (Ops.pinned1d42 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d4b) p rules.arithmetic cert1d48
      (Ops.pinned1d48 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d4f) p rules.arithmetic cert1d4b
      (Ops.pinned1d4b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d51) p rules.jump cert1d4f
      (Ops.pinned1d4f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))

theorem nameRange (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1cb1 0x1d51 :=
  (SiteRange.join (SiteRange.join (range1cb1 rules p)
    (range1cd0 rules p))
    (SiteRange.join (range1cf3 rules p)
    (SiteRange.join (range1d17 rules p)
    (range1d38 rules p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
