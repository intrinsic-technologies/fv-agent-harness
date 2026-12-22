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

private theorem cert1d51 : High.Supports loadForm 0x1d51 [0x8A, 0x05, 0x39, 0x29, 0x16, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.rip 0x162939).addr s (offsetBy (pcAt 0x1d51) 6)) 1 := access
  exact ⟨knownAt (pcAt 0x1d51), ⟨(.rip 0x162939), 6, 8, _, _,
    .r8 0 (.rip 0x162939) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact m.perms.1⟩, rfl⟩, preserve (i := 0x1d51) (by decide)⟩

private theorem cert1d57 : High.Supports RegMove.form 0x1d57 [0x48, 0x8D, 0x0D, 0x0D, 0x5A, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x25a0d) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d5e : High.Supports regLogicForm 0x1d5e [0x84, 0xC0] :=
  logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d60 : High.Supports RegMove.form 0x1d60 [0x4C, 0x89, 0xF3] :=
  move (.mov_r64_r64 0x4c 0xf3 (by decide) (by decide)) (by decide)

private theorem cert1d63 : High.Supports jumpForm 0x1d63 [0x74, 0x38] :=
  jump (fun _ ip => .jcc8 4 0x38
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d65 : High.Supports RegMove.form 0x1d65 [0x48, 0x8D, 0x15, 0x25, 0x29, 0x16, 0x00] :=
  move (.lea_r64 0x48 (by decide) 2 (.rip 0x162925) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d6c : High.Supports RegMove.form 0x1d6c [0x89, 0xC6] :=
  move (.mov_r32_r32 0xc6 (by decide)) (by decide)

private theorem cert1d6e : High.Supports RegMove.form 0x1d6e [0x48, 0x8D, 0x0D, 0xF6, 0x59, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x259f6) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d75 : High.Supports RegMove.form 0x1d75 [0x40, 0x0F, 0xBE, 0xF6] :=
  move (.movsx_r32_r8_rex 0x40 (by decide) 0xf6 (by decide)) (by decide)

private theorem cert1d79 : High.Supports RegMove.form 0x1d79 [0x8D, 0x7E, 0xBF] :=
  move (.lea_r32 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide)) (by decide)

private theorem range1d51 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1d51 0x1d7c :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1d57) p rules.load cert1d51
      (Ops.pinned1d51 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d5e) p rules.move cert1d57
      (Ops.pinned1d57 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d60) p rules.logic cert1d5e
      (Ops.pinned1d5e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d63) p rules.move cert1d60
      (Ops.pinned1d60 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d65) p rules.jump cert1d63
      (Ops.pinned1d63 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1d6c) p rules.move cert1d65
      (Ops.pinned1d65 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d6e) p rules.move cert1d6c
      (Ops.pinned1d6c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d75) p rules.move cert1d6e
      (Ops.pinned1d6e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d79) p rules.move cert1d75
      (Ops.pinned1d75 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d7c) p rules.move cert1d79
      (Ops.pinned1d79 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1d7c : High.Supports RegMove.form 0x1d7c [0x44, 0x8D, 0x46, 0x20] :=
  move (.lea_r32_rex 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d80 : High.Supports regAluForm 0x1d80 [0x83, 0xFF, 0x1A] :=
  arithmetic (.cmp_r32_imm8 0xff 0x1a (by decide) (by decide)) (by decide)

private theorem cert1d83 : High.Supports condForm 0x1d83 [0x44, 0x0F, 0x43, 0xC6] :=
  cmov 3 (.cmov32Rex 0x44 0xc6 (by decide) (by decide))
    (by intro f h; cases f <;> revert h <;> decide) (by decide)

private theorem cert1d87 : High.Supports extendForm 0x1d87 [0x0F, 0xBE, 0x31] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1d87) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1d87), ⟨fun _ h => h, 6, (.base 1 .none), 1, by decide,
    .plain 0xbe 1 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1d87) (by decide)⟩

private theorem cert1d8a : High.Supports regAluForm 0x1d8a [0x41, 0x39, 0xF0] :=
  arithmetic (.cmp_r32_r32_rex 0x41 0xf0 (by decide) (by decide)) (by decide)

private theorem cert1d8d : High.Supports jumpForm 0x1d8d [0x75, 0x17] :=
  jump (fun _ ip => .jcc8 5 0x17
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d8f : High.Supports regAluForm 0x1d8f [0x48, 0xFF, 0xC1] :=
  count (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d92 : High.Supports loadForm 0x1d92 [0x40, 0x8A, 0x32] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 2 .none).addr s (offsetBy (pcAt 0x1d92) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1d92), ⟨(.base 2 .none), 3, 8, _, _,
    .r8Rex 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact m.perms.1⟩, rfl⟩, preserve (i := 0x1d92) (by decide)⟩

private theorem cert1d95 : High.Supports regAluForm 0x1d95 [0x48, 0xFF, 0xC2] :=
  count (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1d98 : High.Supports regLogicForm 0x1d98 [0x40, 0x84, 0xF6] :=
  logic (fun _ => .test_r8_r8_rex 0x40 0xf6 (by decide) (by decide)) (by decide)

private theorem range1d7c (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1d7c 0x1d9b :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1d80) p rules.move cert1d7c
      (Ops.pinned1d7c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d83) p rules.arithmetic cert1d80
      (Ops.pinned1d80 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d87) p rules.cond cert1d83
      (Ops.pinned1d83 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d8a) p rules.extend cert1d87
      (Ops.pinned1d87 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d8d) p rules.arithmetic cert1d8a
      (Ops.pinned1d8a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1d8f) p rules.jump cert1d8d
      (Ops.pinned1d8d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d92) p rules.arithmetic cert1d8f
      (Ops.pinned1d8f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1d95) p rules.load cert1d92
      (Ops.pinned1d92 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1d98) p rules.arithmetic cert1d95
      (Ops.pinned1d95 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1d9b) p rules.logic cert1d98
      (Ops.pinned1d98 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1d9b : High.Supports jumpForm 0x1d9b [0x75, 0xD8] :=
  jump (fun _ ip => .jcc8 5 0xd8
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1d9d : High.Supports ReadAlu.Form 0x1d9d [0x80, 0x39, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1d9d) 3)) 1 := access
  let effect := cmpM8Imm8Effect s.RIP 3 (.base 1 .none) 0 s
  let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x1d9d)) effect
  refine ⟨flags, ⟨(.base 1 .none), 3, 1, effect,
      .cmp_m8_imm8 (.base 1 .none) (by decide) (by decide) (by decide) 0x0,
      ⟨rfl, by rw [ip]; exact m.perms.1⟩, fun _ h => h⟩, ?_⟩
  exact (FlagSet.zf (known := flags) rfl).project (by decide)

private theorem cert1da0 : High.Supports jumpForm 0x1da0 [0x0F, 0x84, 0x2D, 0x01, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x12d
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1da6 : High.Supports RegMove.form 0x1da6 [0x48, 0x8D, 0x0D, 0xD6, 0x56, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x256d6) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1dad : High.Supports regLogicForm 0x1dad [0x84, 0xC0] :=
  logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1daf : High.Supports jumpForm 0x1daf [0x74, 0x38] :=
  jump (fun _ ip => .jcc8 4 0x38
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1db1 : High.Supports RegMove.form 0x1db1 [0x48, 0x8D, 0x15, 0xD9, 0x28, 0x16, 0x00] :=
  move (.lea_r64 0x48 (by decide) 2 (.rip 0x1628d9) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1db8 : High.Supports RegMove.form 0x1db8 [0x89, 0xC6] :=
  move (.mov_r32_r32 0xc6 (by decide)) (by decide)

private theorem cert1dba : High.Supports RegMove.form 0x1dba [0x48, 0x8D, 0x0D, 0xC2, 0x56, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x256c2) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1dc1 : High.Supports RegMove.form 0x1dc1 [0x40, 0x0F, 0xBE, 0xF6] :=
  move (.movsx_r32_r8_rex 0x40 (by decide) 0xf6 (by decide)) (by decide)

private theorem range1d9b (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1d9b 0x1dc5 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1d9d) p rules.jump cert1d9b
      (Ops.pinned1d9b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1da0) p rules.compare cert1d9d
      (Ops.pinned1d9d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1da6) p rules.jump cert1da0
      (Ops.pinned1da0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1dad) p rules.move cert1da6
      (Ops.pinned1da6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1daf) p rules.logic cert1dad
      (Ops.pinned1dad (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1db1) p rules.jump cert1daf
      (Ops.pinned1daf (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1db8) p rules.move cert1db1
      (Ops.pinned1db1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1dba) p rules.move cert1db8
      (Ops.pinned1db8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1dc1) p rules.move cert1dba
      (Ops.pinned1dba (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1dc5) p rules.move cert1dc1
      (Ops.pinned1dc1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1dc5 : High.Supports RegMove.form 0x1dc5 [0x8D, 0x7E, 0xBF] :=
  move (.lea_r32 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1dc8 : High.Supports RegMove.form 0x1dc8 [0x44, 0x8D, 0x46, 0x20] :=
  move (.lea_r32_rex 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1dcc : High.Supports regAluForm 0x1dcc [0x83, 0xFF, 0x1A] :=
  arithmetic (.cmp_r32_imm8 0xff 0x1a (by decide) (by decide)) (by decide)

private theorem cert1dcf : High.Supports condForm 0x1dcf [0x44, 0x0F, 0x43, 0xC6] :=
  cmov 3 (.cmov32Rex 0x44 0xc6 (by decide) (by decide))
    (by intro f h; cases f <;> revert h <;> decide) (by decide)

private theorem cert1dd3 : High.Supports extendForm 0x1dd3 [0x0F, 0xBE, 0x31] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1dd3) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1dd3), ⟨fun _ h => h, 6, (.base 1 .none), 1, by decide,
    .plain 0xbe 1 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1dd3) (by decide)⟩

private theorem cert1dd6 : High.Supports regAluForm 0x1dd6 [0x41, 0x39, 0xF0] :=
  arithmetic (.cmp_r32_r32_rex 0x41 0xf0 (by decide) (by decide)) (by decide)

private theorem cert1dd9 : High.Supports jumpForm 0x1dd9 [0x75, 0x17] :=
  jump (fun _ ip => .jcc8 5 0x17
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1ddb : High.Supports regAluForm 0x1ddb [0x48, 0xFF, 0xC1] :=
  count (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1dde : High.Supports loadForm 0x1dde [0x40, 0x8A, 0x32] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 2 .none).addr s (offsetBy (pcAt 0x1dde) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1dde), ⟨(.base 2 .none), 3, 8, _, _,
    .r8Rex 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact m.perms.1⟩, rfl⟩, preserve (i := 0x1dde) (by decide)⟩

private theorem cert1de1 : High.Supports regAluForm 0x1de1 [0x48, 0xFF, 0xC2] :=
  count (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)) (by decide)

private theorem range1dc5 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1dc5 0x1de4 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1dc8) p rules.move cert1dc5
      (Ops.pinned1dc5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1dcc) p rules.move cert1dc8
      (Ops.pinned1dc8 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1dcf) p rules.arithmetic cert1dcc
      (Ops.pinned1dcc (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1dd3) p rules.cond cert1dcf
      (Ops.pinned1dcf (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1dd6) p rules.extend cert1dd3
      (Ops.pinned1dd3 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1dd9) p rules.arithmetic cert1dd6
      (Ops.pinned1dd6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1ddb) p rules.jump cert1dd9
      (Ops.pinned1dd9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1dde) p rules.arithmetic cert1ddb
      (Ops.pinned1ddb (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1de1) p rules.load cert1dde
      (Ops.pinned1dde (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1de4) p rules.arithmetic cert1de1
      (Ops.pinned1de1 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1de4 : High.Supports regLogicForm 0x1de4 [0x40, 0x84, 0xF6] :=
  logic (fun _ => .test_r8_r8_rex 0x40 0xf6 (by decide) (by decide)) (by decide)

private theorem cert1de7 : High.Supports jumpForm 0x1de7 [0x75, 0xD8] :=
  jump (fun _ ip => .jcc8 5 0xd8
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1de9 : High.Supports ReadAlu.Form 0x1de9 [0x80, 0x39, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1de9) 3)) 1 := access
  let effect := cmpM8Imm8Effect s.RIP 3 (.base 1 .none) 0 s
  let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x1de9)) effect
  refine ⟨flags, ⟨(.base 1 .none), 3, 1, effect,
      .cmp_m8_imm8 (.base 1 .none) (by decide) (by decide) (by decide) 0x0,
      ⟨rfl, by rw [ip]; exact m.perms.1⟩, fun _ h => h⟩, ?_⟩
  exact (FlagSet.zf (known := flags) rfl).project (by decide)

private theorem cert1dec : High.Supports jumpForm 0x1dec [0x0F, 0x84, 0x7D, 0x01, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x17d
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1df2 : High.Supports RegMove.form 0x1df2 [0x48, 0x8D, 0x0D, 0x59, 0x57, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x25759) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1df9 : High.Supports regLogicForm 0x1df9 [0x84, 0xC0] :=
  logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1dfb : High.Supports jumpForm 0x1dfb [0x74, 0x38] :=
  jump (fun _ ip => .jcc8 4 0x38
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1dfd : High.Supports RegMove.form 0x1dfd [0x48, 0x8D, 0x15, 0x8D, 0x28, 0x16, 0x00] :=
  move (.lea_r64 0x48 (by decide) 2 (.rip 0x16288d) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e04 : High.Supports RegMove.form 0x1e04 [0x89, 0xC6] :=
  move (.mov_r32_r32 0xc6 (by decide)) (by decide)

private theorem cert1e06 : High.Supports RegMove.form 0x1e06 [0x48, 0x8D, 0x0D, 0x45, 0x57, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x25745) (by decide) (by decide) (by decide)) (by decide)

private theorem range1de4 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1de4 0x1e0d :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1de7) p rules.logic cert1de4
      (Ops.pinned1de4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1de9) p rules.jump cert1de7
      (Ops.pinned1de7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1dec) p rules.compare cert1de9
      (Ops.pinned1de9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1df2) p rules.jump cert1dec
      (Ops.pinned1dec (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1df9) p rules.move cert1df2
      (Ops.pinned1df2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1dfb) p rules.logic cert1df9
      (Ops.pinned1df9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1dfd) p rules.jump cert1dfb
      (Ops.pinned1dfb (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e04) p rules.move cert1dfd
      (Ops.pinned1dfd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1e06) p rules.move cert1e04
      (Ops.pinned1e04 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e0d) p rules.move cert1e06
      (Ops.pinned1e06 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1e0d : High.Supports RegMove.form 0x1e0d [0x40, 0x0F, 0xBE, 0xF6] :=
  move (.movsx_r32_r8_rex 0x40 (by decide) 0xf6 (by decide)) (by decide)

private theorem cert1e11 : High.Supports RegMove.form 0x1e11 [0x8D, 0x7E, 0xBF] :=
  move (.lea_r32 7 (.base 6 (.d8 0xbf)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e14 : High.Supports RegMove.form 0x1e14 [0x44, 0x8D, 0x46, 0x20] :=
  move (.lea_r32_rex 0x44 (by decide) 0 (.base 6 (.d8 0x20)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e18 : High.Supports regAluForm 0x1e18 [0x83, 0xFF, 0x1A] :=
  arithmetic (.cmp_r32_imm8 0xff 0x1a (by decide) (by decide)) (by decide)

private theorem cert1e1b : High.Supports condForm 0x1e1b [0x44, 0x0F, 0x43, 0xC6] :=
  cmov 3 (.cmov32Rex 0x44 0xc6 (by decide) (by decide))
    (by intro f h; cases f <;> revert h <;> decide) (by decide)

private theorem cert1e1f : High.Supports extendForm 0x1e1f [0x0F, 0xBE, 0x31] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1e1f) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1e1f), ⟨fun _ h => h, 6, (.base 1 .none), 1, by decide,
    .plain 0xbe 1 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1e1f) (by decide)⟩

private theorem cert1e22 : High.Supports regAluForm 0x1e22 [0x41, 0x39, 0xF0] :=
  arithmetic (.cmp_r32_r32_rex 0x41 0xf0 (by decide) (by decide)) (by decide)

private theorem cert1e25 : High.Supports jumpForm 0x1e25 [0x75, 0x17] :=
  jump (fun _ ip => .jcc8 5 0x17
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1e27 : High.Supports regAluForm 0x1e27 [0x48, 0xFF, 0xC1] :=
  count (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e2a : High.Supports loadForm 0x1e2a [0x40, 0x8A, 0x32] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 2 .none).addr s (offsetBy (pcAt 0x1e2a) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1e2a), ⟨(.base 2 .none), 3, 8, _, _,
    .r8Rex 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact m.perms.1⟩, rfl⟩, preserve (i := 0x1e2a) (by decide)⟩

private theorem range1e0d (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1e0d 0x1e2d :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1e11) p rules.move cert1e0d
      (Ops.pinned1e0d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e14) p rules.move cert1e11
      (Ops.pinned1e11 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e18) p rules.move cert1e14
      (Ops.pinned1e14 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1e1b) p rules.arithmetic cert1e18
      (Ops.pinned1e18 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e1f) p rules.cond cert1e1b
      (Ops.pinned1e1b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1e22) p rules.extend cert1e1f
      (Ops.pinned1e1f (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e25) p rules.arithmetic cert1e22
      (Ops.pinned1e22 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e27) p rules.jump cert1e25
      (Ops.pinned1e25 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1e2a) p rules.arithmetic cert1e27
      (Ops.pinned1e27 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e2d) p rules.load cert1e2a
      (Ops.pinned1e2a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1e2d : High.Supports regAluForm 0x1e2d [0x48, 0xFF, 0xC2] :=
  count (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e30 : High.Supports regLogicForm 0x1e30 [0x40, 0x84, 0xF6] :=
  logic (fun _ => .test_r8_r8_rex 0x40 0xf6 (by decide) (by decide)) (by decide)

private theorem cert1e33 : High.Supports jumpForm 0x1e33 [0x75, 0xD8] :=
  jump (fun _ ip => .jcc8 5 0xd8
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1e35 : High.Supports ReadAlu.Form 0x1e35 [0x80, 0x39, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1e35) 3)) 1 := access
  let effect := cmpM8Imm8Effect s.RIP 3 (.base 1 .none) 0 s
  let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x1e35)) effect
  refine ⟨flags, ⟨(.base 1 .none), 3, 1, effect,
      .cmp_m8_imm8 (.base 1 .none) (by decide) (by decide) (by decide) 0x0,
      ⟨rfl, by rw [ip]; exact m.perms.1⟩, fun _ h => h⟩, ?_⟩
  exact (FlagSet.zf (known := flags) rfl).project (by decide)

private theorem cert1e38 : High.Supports jumpForm 0x1e38 [0x0F, 0x84, 0x7E, 0x01, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x17e
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1e3e : High.Supports RegMove.form 0x1e3e [0x48, 0x8D, 0x0D, 0xAE, 0x53, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x253ae) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e45 : High.Supports regLogicForm 0x1e45 [0x84, 0xC0] :=
  logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e47 : High.Supports jumpForm 0x1e47 [0x74, 0x30] :=
  jump (fun _ ip => .jcc8 4 0x30
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1e49 : High.Supports RegMove.form 0x1e49 [0x48, 0x8D, 0x15, 0x41, 0x28, 0x16, 0x00] :=
  move (.lea_r64 0x48 (by decide) 2 (.rip 0x162841) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e50 : High.Supports RegMove.form 0x1e50 [0x48, 0x8D, 0x0D, 0x9C, 0x53, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 1 (.rip 0x2539c) (by decide) (by decide) (by decide)) (by decide)

private theorem range1e2d (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1e2d 0x1e57 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1e30) p rules.arithmetic cert1e2d
      (Ops.pinned1e2d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e33) p rules.logic cert1e30
      (Ops.pinned1e30 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e35) p rules.jump cert1e33
      (Ops.pinned1e33 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1e38) p rules.compare cert1e35
      (Ops.pinned1e35 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e3e) p rules.jump cert1e38
      (Ops.pinned1e38 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1e45) p rules.move cert1e3e
      (Ops.pinned1e3e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e47) p rules.logic cert1e45
      (Ops.pinned1e45 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e49) p rules.jump cert1e47
      (Ops.pinned1e47 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1e50) p rules.move cert1e49
      (Ops.pinned1e49 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e57) p rules.move cert1e50
      (Ops.pinned1e50 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1e57 : High.Supports RegMove.form 0x1e57 [0x0F, 0xBE, 0xC0] :=
  move (.movsx_r32_r8 0xc0 (by decide) (by decide)) (by decide)

private theorem cert1e5a : High.Supports RegMove.form 0x1e5a [0x8D, 0x70, 0xBF] :=
  move (.lea_r32 6 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e5d : High.Supports RegMove.form 0x1e5d [0x8D, 0x78, 0x20] :=
  move (.lea_r32 7 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1e60 : High.Supports regAluForm 0x1e60 [0x83, 0xFE, 0x1A] :=
  arithmetic (.cmp_r32_imm8 0xfe 0x1a (by decide) (by decide)) (by decide)

private theorem cert1e63 : High.Supports condForm 0x1e63 [0x0F, 0x43, 0xF8] :=
  cmov 3 (.cmov32 0xf8 (by decide))
    (by intro f h; cases f <;> revert h <;> decide) (by decide)

private theorem cert1e66 : High.Supports extendForm 0x1e66 [0x0F, 0xBE, 0x01] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy (pcAt 0x1e66) 3)) 1 := access
  exact ⟨knownAt (pcAt 0x1e66), ⟨fun _ h => h, 0, (.base 1 .none), 1, by decide,
    .plain 0xbe 1 (by decide) (by decide) (by decide),
    by rw [ip]; exact m.span⟩, preserve (i := 0x1e66) (by decide)⟩

private theorem cert1e69 : High.Supports regAluForm 0x1e69 [0x39, 0xC7] :=
  arithmetic (.cmp_r32_r32 0xc7 (by decide)) (by decide)

private theorem cert1e6b : High.Supports jumpForm 0x1e6b [0x75, 0x15] :=
  jump (fun _ ip => .jcc8 5 0x15
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1e6d : High.Supports regAluForm 0x1e6d [0x48, 0xFF, 0xC1] :=
  count (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by decide)

private theorem range1e57 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1e57 0x1e70 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1e5a) p rules.move cert1e57
      (Ops.pinned1e57 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e5d) p rules.move cert1e5a
      (Ops.pinned1e5a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e60) p rules.move cert1e5d
      (Ops.pinned1e5d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e63) p rules.arithmetic cert1e60
      (Ops.pinned1e60 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1e66) p rules.cond cert1e63
      (Ops.pinned1e63 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e69) p rules.extend cert1e66
      (Ops.pinned1e66 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1e6b) p rules.arithmetic cert1e69
      (Ops.pinned1e69 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1e6d) p rules.jump cert1e6b
      (Ops.pinned1e6b (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1e70) p rules.arithmetic cert1e6d
      (Ops.pinned1e6d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

theorem matchRange (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1d51 0x1e70 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (range1d51 rules p)
    (range1d7c rules p))
    (SiteRange.join (range1d9b rules p)
    (range1dc5 rules p)))
    (SiteRange.join (SiteRange.join (range1de4 rules p)
    (range1e0d rules p))
    (SiteRange.join (range1e2d rules p)
    (range1e57 rules p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
