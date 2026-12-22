import Harness.Proofs.HighPC1bdaRules
import Harness.Proofs.ProcessSlotWord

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

private theorem cert1bda : High.Supports stackForm 0x1bda [0x55] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1bda), ⟨.push 0x55 (by decide) m.perms.2, rfl⟩,
    preserve (i := 0x1bda) (by decide)⟩

private theorem cert1bdb : High.Supports RegMove.form 0x1bdb [0x48, 0x89, 0xE5] :=
  move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide)

private theorem cert1bde : High.Supports stackForm 0x1bde [0x41, 0x57] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1bde), ⟨.pushRex 0x41 0x57 (by decide) (by decide) m.perms.2, rfl⟩,
    preserve (i := 0x1bde) (by decide)⟩

private theorem cert1be0 : High.Supports stackForm 0x1be0 [0x41, 0x56] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1be0), ⟨.pushRex 0x41 0x56 (by decide) (by decide) m.perms.2, rfl⟩,
    preserve (i := 0x1be0) (by decide)⟩

private theorem cert1be2 : High.Supports stackForm 0x1be2 [0x41, 0x55] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1be2), ⟨.pushRex 0x41 0x55 (by decide) (by decide) m.perms.2, rfl⟩,
    preserve (i := 0x1be2) (by decide)⟩

private theorem cert1be4 : High.Supports stackForm 0x1be4 [0x41, 0x54] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1be4), ⟨.pushRex 0x41 0x54 (by decide) (by decide) m.perms.2, rfl⟩,
    preserve (i := 0x1be4) (by decide)⟩

private theorem cert1be6 : High.Supports stackForm 0x1be6 [0x53] := by
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1be6), ⟨.push 0x53 (by decide) m.perms.2, rfl⟩,
    preserve (i := 0x1be6) (by decide)⟩

private theorem cert1be7 : High.Supports regAluForm 0x1be7 [0x48, 0x83, 0xEC, 0x38] :=
  arithmetic (.sub_r64_imm8 0x48 0xec 0x38 (by decide) (by decide) (by decide)) (by decide)

private theorem cert1beb : High.Supports RegMove.form 0x1beb [0x48, 0x89, 0xFB] :=
  move (.mov_r64_r64 0x48 0xfb (by decide) (by decide)) (by decide)

private theorem cert1bee : High.Supports storeForm 0x1bee [0xC7, 0x45, 0xB4, 0x00, 0x00, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xb4)).addr s (offsetBy (pcAt 0x1bee) 7)) 4 := access
  exact ⟨knownAt (pcAt 0x1bee), ⟨(.base 5 (.d8 0xb4)), 7, 32, _,
    .mov_m32_imm32 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1bee) (by decide)⟩

private theorem range1bda (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1bda 0x1bf5 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1bdb) p rules.stack cert1bda
      (Ops.pinned1bda (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1bde) p rules.move cert1bdb
      (Ops.pinned1bdb (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1be0) p rules.stack cert1bde
      (Ops.pinned1bde (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1be2) p rules.stack cert1be0
      (Ops.pinned1be0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1be4) p rules.stack cert1be2
      (Ops.pinned1be2 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1be6) p rules.stack cert1be4
      (Ops.pinned1be4 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1be7) p rules.stack cert1be6
      (Ops.pinned1be6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1beb) p rules.arithmetic cert1be7
      (Ops.pinned1be7 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1bee) p rules.move cert1beb
      (Ops.pinned1beb (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1bf5) p rules.store cert1bee
      (Ops.pinned1bee (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1bf5 : High.Supports relativeCall 0x1bf5 [0xE8, 0xF4, 0x05, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1bf5), ⟨rfl, 0x5f4, rfl, (by rw [ip]; decide),
    ⟨rfl, m.perms.2⟩⟩, preserve (i := 0x1bf5) (by decide)⟩

private theorem cert1bfa : High.Supports regLogicForm 0x1bfa [0x45, 0x31, 0xED] :=
  logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)) (by decide)

private theorem cert1bfd : High.Supports regLogicForm 0x1bfd [0x85, 0xC0] :=
  logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide)

private theorem cert1bff : High.Supports jumpForm 0x1bff [0x0F, 0x84, 0x5F, 0x05, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x55f
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1c05 : High.Supports movStoreForm 0x1c05 [0x48, 0x89, 0x5D, 0xA8] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xa8)).addr s (offsetBy (pcAt 0x1c05) 4)) 8 := access
  exact ⟨knownAt (pcAt 0x1c05), ⟨0x48, 3, (.base 5 (.d8 0xa8)), by decide, by decide,
    by decide, by decide, rfl, ⟨rfl, by rw [ip]; exact m.perms.2⟩, fun _ h => h⟩,
    preserve (i := 0x1c05) (by decide)⟩

private theorem cert1c09 : High.Supports RegMove.form 0x1c09 [0x48, 0x8D, 0x3D, 0x80, 0x2A, 0x16, 0x00] :=
  move (.lea_r64 0x48 (by decide) 7 (.rip 0x162a80) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1c10 : High.Supports RegMove.form 0x1c10 [0x48, 0x8D, 0x35, 0xBE, 0x5A, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 6 (.rip 0x25abe) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1c17 : High.Supports RegMove.form 0x1c17 [0xBA, 0x0D, 0x00, 0x00, 0x00] :=
  move (.mov_r32_imm32 0xba (by decide) 0xd) (by decide)

private theorem cert1c1c : High.Supports relativeCall 0x1c1c [0xE8, 0xEC, 0xE4, 0xFF, 0xFF] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1c1c), ⟨rfl, 0xffffe4ec, rfl, (by rw [ip]; decide),
    ⟨rfl, m.perms.2⟩⟩, preserve (i := 0x1c1c) (by decide)⟩

private theorem cert1c21 : High.Supports regLogicForm 0x1c21 [0x85, 0xC0] :=
  logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide)

private theorem range1bf5 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1bf5 0x1c23 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1bfa) p rules.call cert1bf5
      (Ops.pinned1bf5 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1bfd) p rules.logic cert1bfa
      (Ops.pinned1bfa (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1bff) p rules.logic cert1bfd
      (Ops.pinned1bfd (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c05) p rules.jump cert1bff
      (Ops.pinned1bff (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c09) p movStoreTransport cert1c05
      (Ops.pinned1c05 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1c10) p rules.move cert1c09
      (Ops.pinned1c09 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c17) p rules.move cert1c10
      (Ops.pinned1c10 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1c1c) p rules.move cert1c17
      (Ops.pinned1c17 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c21) p rules.call cert1c1c
      (Ops.pinned1c1c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c23) p rules.logic cert1c21
      (Ops.pinned1c21 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1c23 : High.Supports jumpForm 0x1c23 [0x0F, 0x85, 0x3B, 0x05, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 5 0x53b
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1c29 : High.Supports RegMove.form 0x1c29 [0x4C, 0x8D, 0x3D, 0xFA, 0x57, 0x02, 0x00] :=
  move (.lea_r64 0x4c (by decide) 7 (.rip 0x257fa) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1c30 : High.Supports RegMove.form 0x1c30 [0x48, 0x8D, 0x1D, 0xBD, 0x56, 0x02, 0x00] :=
  move (.lea_r64 0x48 (by decide) 3 (.rip 0x256bd) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1c37 : High.Supports regLogicForm 0x1c37 [0x31, 0xC0] :=
  logic (fun _ => .xor_r32_r32 0xc0 (by decide)) (by decide)

private theorem cert1c39 : High.Supports movStoreForm 0x1c39 [0x48, 0x89, 0x45, 0xC0] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x1c39) 4)) 8 := access
  exact ⟨knownAt (pcAt 0x1c39), ⟨0x48, 0, (.base 5 (.d8 0xc0)), by decide, by decide,
    by decide, by decide, rfl, ⟨rfl, by rw [ip]; exact m.perms.2⟩, fun _ h => h⟩,
    preserve (i := 0x1c39) (by decide)⟩

private theorem cert1c3d : High.Supports regLogicForm 0x1c3d [0x45, 0x31, 0xED] :=
  logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)) (by decide)

private theorem cert1c40 : High.Supports storeForm 0x1c40 [0xC7, 0x45, 0xB8, 0x00, 0x00, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (offsetBy (pcAt 0x1c40) 7)) 4 := access
  exact ⟨knownAt (pcAt 0x1c40), ⟨(.base 5 (.d8 0xb8)), 7, 32, _,
    .mov_m32_imm32 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1c40) (by decide)⟩

private theorem cert1c47 : High.Supports storeForm 0x1c47 [0xC7, 0x45, 0xD4, 0x00, 0x00, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xd4)).addr s (offsetBy (pcAt 0x1c47) 7)) 4 := access
  exact ⟨knownAt (pcAt 0x1c47), ⟨(.base 5 (.d8 0xd4)), 7, 32, _,
    .mov_m32_imm32 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1c47) (by decide)⟩

private theorem cert1c4e : High.Supports storeForm 0x1c4e [0xC7, 0x45, 0xCC, 0x00, 0x00, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xcc)).addr s (offsetBy (pcAt 0x1c4e) 7)) 4 := access
  exact ⟨knownAt (pcAt 0x1c4e), ⟨(.base 5 (.d8 0xcc)), 7, 32, _,
    .mov_m32_imm32 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1c4e) (by decide)⟩

private theorem cert1c55 : High.Supports storeForm 0x1c55 [0xC7, 0x45, 0xD0, 0x00, 0x00, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xd0)).addr s (offsetBy (pcAt 0x1c55) 7)) 4 := access
  exact ⟨knownAt (pcAt 0x1c55), ⟨(.base 5 (.d8 0xd0)), 7, 32, _,
    .mov_m32_imm32 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0,
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1c55) (by decide)⟩

private theorem range1c23 (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1c23 0x1c5c :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1c29) p rules.jump cert1c23
      (Ops.pinned1c23 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c30) p rules.move cert1c29
      (Ops.pinned1c29 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1c37) p rules.move cert1c30
      (Ops.pinned1c30 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c39) p rules.logic cert1c37
      (Ops.pinned1c37 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c3d) p movStoreTransport cert1c39
      (Ops.pinned1c39 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1c40) p rules.logic cert1c3d
      (Ops.pinned1c3d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c47) p rules.store cert1c40
      (Ops.pinned1c40 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1c4e) p rules.store cert1c47
      (Ops.pinned1c47 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c55) p rules.store cert1c4e
      (Ops.pinned1c4e (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c5c) p rules.store cert1c55
      (Ops.pinned1c55 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1c5c : High.Supports relativeCall 0x1c5c [0xE8, 0x8D, 0x05, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1c5c), ⟨rfl, 0x58d, rfl, (by rw [ip]; decide),
    ⟨rfl, m.perms.2⟩⟩, preserve (i := 0x1c5c) (by decide)⟩

private theorem cert1c61 : High.Supports regLogicForm 0x1c61 [0x85, 0xC0] :=
  logic (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide)

private theorem cert1c63 : High.Supports jumpForm 0x1c63 [0x0F, 0x84, 0xF8, 0x04, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x4f8
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1c69 : High.Supports ReadAlu.Form 0x1c69 [0x80, 0x3D, 0x20, 0x2A, 0x16, 0x00, 0x00] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.rip 0x162a20).addr s (offsetBy (pcAt 0x1c69) 7)) 1 := access
  let effect := cmpM8Imm8Effect s.RIP 7 (.rip 0x162a20) 0 s
  let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x1c69)) effect
  refine ⟨flags, ⟨(.rip 0x162a20), 7, 1, effect,
      .cmp_m8_imm8 (.rip 0x162a20) (by decide) (by decide) (by decide) 0x0,
      ⟨rfl, by rw [ip]; exact m.perms.1⟩, fun _ h => h⟩, ?_⟩
  exact (FlagSet.zf (known := flags) rfl).project (by decide)

private theorem cert1c70 : High.Supports jumpForm 0x1c70 [0x0F, 0x84, 0x03, 0x04, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x403
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1c76 : High.Supports RegMove.form 0x1c76 [0x4C, 0x8D, 0x35, 0x13, 0x2A, 0x16, 0x00] :=
  move (.lea_r64 0x4c (by decide) 6 (.rip 0x162a13) (by decide) (by decide) (by decide)) (by decide)

private theorem cert1c7d : High.Supports RegMove.form 0x1c7d [0x4C, 0x89, 0xF7] :=
  move (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide)) (by decide)

private theorem cert1c80 : High.Supports RegMove.form 0x1c80 [0xBE, 0x3A, 0x00, 0x00, 0x00] :=
  move (.mov_r32_imm32 0xbe (by decide) 0x3a) (by decide)

private theorem cert1c85 : High.Supports relativeCall 0x1c85 [0xE8, 0xB3, 0xE4, 0xFF, 0xFF] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s (pushAddr s) 8 := access
  exact ⟨knownAt (pcAt 0x1c85), ⟨rfl, 0xffffe4b3, rfl, (by rw [ip]; decide),
    ⟨rfl, m.perms.2⟩⟩, preserve (i := 0x1c85) (by decide)⟩

private theorem cert1c8a : High.Supports regLogicForm 0x1c8a [0x48, 0x85, 0xC0] :=
  logic (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) (by decide)

private theorem range1c5c (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1c5c 0x1c8d :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1c61) p rules.call cert1c5c
      (Ops.pinned1c5c (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c63) p rules.logic cert1c61
      (Ops.pinned1c61 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1c69) p rules.jump cert1c63
      (Ops.pinned1c63 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c70) p rules.compare cert1c69
      (Ops.pinned1c69 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c76) p rules.jump cert1c70
      (Ops.pinned1c70 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1c7d) p rules.move cert1c76
      (Ops.pinned1c76 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c80) p rules.move cert1c7d
      (Ops.pinned1c7d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1c85) p rules.move cert1c80
      (Ops.pinned1c80 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c8a) p rules.call cert1c85
      (Ops.pinned1c85 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c8d) p rules.logic cert1c8a
      (Ops.pinned1c8a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

private theorem cert1c8d : High.Supports jumpForm 0x1c8d [0x0F, 0x84, 0xCE, 0x04, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x4ce
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1c93 : High.Supports RegMove.form 0x1c93 [0x49, 0x89, 0xC4] :=
  move (.mov_r64_r64 0x49 0xc4 (by decide) (by decide)) (by decide)

private theorem cert1c96 : High.Supports storeForm 0x1c96 [0x44, 0x89, 0x6D, 0xBC] := by
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have m : OperandBytes s ((AddrMode.base 5 (.d8 0xbc)).addr s (offsetBy (pcAt 0x1c96) 4)) 4 := access
  exact ⟨knownAt (pcAt 0x1c96), ⟨(.base 5 (.d8 0xbc)), 4, 32, _,
    .mov_m32_r32 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide),
    ⟨rfl, by rw [ip]; exact m.perms.2⟩, rfl⟩, preserve (i := 0x1c96) (by decide)⟩

private theorem cert1c9a : High.Supports RegMove.form 0x1c9a [0x49, 0x89, 0xC5] :=
  move (.mov_r64_r64 0x49 0xc5 (by decide) (by decide)) (by decide)

private theorem cert1c9d : High.Supports regAluForm 0x1c9d [0x4D, 0x29, 0xF5] :=
  arithmetic (.sub_r64_r64 0x4d 0xf5 (by decide) (by decide)) (by decide)

private theorem cert1ca0 : High.Supports jumpForm 0x1ca0 [0x0F, 0x84, 0xBB, 0x04, 0x00, 0x00] :=
  jump (fun _ ip => .jcc32 4 0x4bb
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem cert1ca6 : High.Supports RegMove.form 0x1ca6 [0x4C, 0x89, 0xF2] :=
  move (.mov_r64_r64 0x4c 0xf2 (by decide) (by decide)) (by decide)

private theorem cert1ca9 : High.Supports RegMove.form 0x1ca9 [0x49, 0x89, 0xDE] :=
  move (.mov_r64_r64 0x49 0xde (by decide) (by decide)) (by decide)

private theorem cert1cac : High.Supports RegMove.form 0x1cac [0x4C, 0x89, 0xFB] :=
  move (.mov_r64_r64 0x4c 0xfb (by decide) (by decide)) (by decide)

private theorem cert1caf : High.Supports jumpForm 0x1caf [0x76, 0x53] :=
  jump (fun _ ip => .jcc8 6 0x53
    (by intro f h; cases f <;> revert h <;> decide) (fun _ => (by rw [ip]; decide))) (by decide)

private theorem range1c8d (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1c8d 0x1cb1 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (High.covered (b := 0x1c93) p rules.jump cert1c8d
      (Ops.pinned1c8d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1c96) p rules.move cert1c93
      (Ops.pinned1c93 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1c9a) p rules.store cert1c96
      (Ops.pinned1c96 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1c9d) p rules.move cert1c9a
      (Ops.pinned1c9a (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1ca0) p rules.arithmetic cert1c9d
      (Ops.pinned1c9d (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (High.covered (b := 0x1ca6) p rules.jump cert1ca0
      (Ops.pinned1ca0 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1ca9) p rules.move cert1ca6
      (Ops.pinned1ca6 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel)))
    (SiteRange.join (High.covered (b := 0x1cac) p rules.move cert1ca9
      (Ops.pinned1ca9 (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (SiteRange.join (High.covered (b := 0x1caf) p rules.move cert1cac
      (Ops.pinned1cac (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))
    (High.covered (b := 0x1cb1) p rules.jump cert1caf
      (Ops.pinned1caf (σ := Slot.Mem) (by decide)) rfl (by decide +kernel))))))

theorem headerRange (rules : Rules) (p : Horizon r k t) :
    SiteRange r t 0x1bda 0x1cb1 :=
  (SiteRange.join (SiteRange.join (range1bda rules p)
    (range1bf5 rules p))
    (SiteRange.join (range1c23 rules p)
    (SiteRange.join (range1c5c rules p)
    (range1c8d rules p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
