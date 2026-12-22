import Harness.Proofs.HighPC3fbeRules

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem at40a2 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40a2 0x40a3 :=
  interval p 0x40a2 0x40a3 [0x55] d.stack
    (pushSite (fun _ h => .push 0x55 (by decide) h) rfl (by decide))

private theorem at40a3 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40a3 0x40a6 :=
  interval p 0x40a3 0x40a6 [0x48, 0x89, 0xe5] d.move
    (moves (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide))

private theorem at40a6 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40a6 0x40a8 :=
  interval p 0x40a6 0x40a8 [0x41, 0x57] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x57 (by decide) (by decide) h) rfl (by decide))

private theorem at40a8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40a8 0x40aa :=
  interval p 0x40a8 0x40aa [0x41, 0x56] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x56 (by decide) (by decide) h) rfl (by decide))

private theorem at40aa (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40aa 0x40ac :=
  interval p 0x40aa 0x40ac [0x41, 0x55] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x55 (by decide) (by decide) h) rfl (by decide))

private theorem at40ac (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40ac 0x40ae :=
  interval p 0x40ac 0x40ae [0x41, 0x54] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x54 (by decide) (by decide) h) rfl (by decide))

private theorem at40ae (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40ae 0x40af :=
  interval p 0x40ae 0x40af [0x53] d.stack
    (pushSite (fun _ h => .push 0x53 (by decide) h) rfl (by decide))

private theorem at40af (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40af 0x40b0 :=
  interval p 0x40af 0x40b0 [0x50] d.stack
    (pushSite (fun _ h => .push 0x50 (by decide) h) rfl (by decide))

private theorem at40b0 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40b0 0x40b4 :=
  interval p 0x40b0 0x40b4 [0x48, 0x8b, 0x47, 0x08] d.load64
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (offsetBy (pcAt 0x40b0) 4)) 8 := mem
      exact ⟨0x48, 0, (.base 7 (.d8 0x8)), by decide, by decide, by decide, by decide, rfl,
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩)

private theorem at40b4 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40b4 0x40b8 :=
  interval p 0x40b4 0x40b8 [0x48, 0x8b, 0x4f, 0x10] d.load64
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 7 (.d8 0x10)).addr s (offsetBy (pcAt 0x40b4) 4)) 8 := mem
      exact ⟨0x48, 1, (.base 7 (.d8 0x10)), by decide, by decide, by decide, by decide, rfl,
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩)

private theorem at40b8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40b8 0x40bb :=
  interval p 0x40b8 0x40bb [0x45, 0x31, 0xe4] d.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (by decide))

private theorem at40bb (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40bb 0x40be :=
  interval p 0x40bb 0x40be [0x48, 0x39, 0xc8] d.alu
    (arithmetic (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide)) (by decide))

private theorem at40be (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40be 0x40c4 :=
  interval p 0x40be 0x40c4 [0x0f, 0x84, 0xb0, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 4 0x2b0
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at40c4 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40c4 0x40c7 :=
  interval p 0x40c4 0x40c7 [0x80, 0x38, 0x22] d.read
    (by
      intro s phys ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 0 .none).addr s (offsetBy (pcAt 0x40c4) 3)) 1 := mem
      have enc := ReadAlu.Encoding.cmp_m8_imm8 (s := s) (.base 0 .none) (by decide) (by decide) (by decide) 0x22
      exact readSite (i := 0x40c4) enc (by rw [ip]; exact op) phys (FlagSet.cfZf rfl rfl) (by decide))

private theorem at40c7 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40c7 0x40cd :=
  interval p 0x40c7 0x40cd [0x0f, 0x85, 0xa7, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 5 0x2a7
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at40cd (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40cd 0x40d0 :=
  interval p 0x40cd 0x40d0 [0x48, 0x89, 0xfb] d.move
    (moves (.mov_r64_r64 0x48 0xfb (by decide) (by decide)) (by decide))

private theorem at40d0 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40d0 0x40d3 :=
  interval p 0x40d0 0x40d3 [0x48, 0xff, 0xc0] d.alu
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by decide))

private theorem at40d3 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40d3 0x40d7 :=
  interval p 0x40d3 0x40d7 [0x48, 0x89, 0x47, 0x08] d.store64
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (offsetBy (pcAt 0x40d3) 4)) 8 := mem
      exact ⟨0x48, 0, (.base 7 (.d8 0x8)), by decide, by decide, by decide, by decide, rfl,
        ⟨rfl, by rw [ip]; exact op.perms.2⟩, fun _ h => h⟩)

private theorem at40d7 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40d7 0x40da :=
  interval p 0x40d7 0x40da [0x48, 0x89, 0xc2] d.move
    (moves (.mov_r64_r64 0x48 0xc2 (by decide) (by decide)) (by decide))

private theorem at40da (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40da 0x40dd :=
  interval p 0x40da 0x40dd [0x48, 0x2b, 0x17] d.read
    (by
      intro s phys ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy (pcAt 0x40da) 3)) 8 := mem
      have enc := ReadAlu.Encoding.sub_r64_m64 (s := s) 0x48 (by decide) 2 (.base 7 .none) (by decide) (by decide) (by decide)
      exact readSite (i := 0x40da) enc (by rw [ip]; exact op) phys (FlagSet.empty _) (by decide))

private theorem at40dd (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40dd 0x40df :=
  interval p 0x40dd 0x40df [0x89, 0x16] d.store
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 6 .none).addr s (offsetBy (pcAt 0x40dd) 2)) 4 := mem
      exact ⟨_, _, _, _, .mov_m32_r32_low 2 (.base 6 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩)

private theorem at40df (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40df 0x40e2 :=
  interval p 0x40df 0x40e2 [0x48, 0x39, 0xc8] d.alu
    (arithmetic (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide)) (by decide))

private theorem at40e2 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40e2 0x40e8 :=
  interval p 0x40e2 0x40e8 [0x0f, 0x83, 0x8c, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 3 0x28c
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at40e8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40e8 0x40ea :=
  interval p 0x40e8 0x40ea [0x89, 0xd2] d.move
    (moves (.mov_r32_r32 0xd2 (by decide)) (by decide))

private theorem at40ea (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40ea 0x40f1 :=
  interval p 0x40ea 0x40f1 [0x4c, 0x8d, 0x2d, 0x7f, 0x36, 0x9e, 0x00] d.move
    (moves (.lea_r64 0x4c (by decide) 5 (.rip 0x9e367f) (by decide) (by decide) (by decide)) (by decide))

private theorem at40f1 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40f1 0x40f4 :=
  interval p 0x40f1 0x40f4 [0x49, 0x01, 0xd5] d.alu
    (arithmetic (.add_r64_r64 0x49 0xd5 (by decide) (by decide)) (by decide))

private theorem at40f4 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40f4 0x40fe :=
  interval p 0x40f4 0x40fe [0x48, 0xbf, 0x01, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04] d.move
    (moves (.mov_r64_imm64 0x48 0xbf (by decide) (by decide) 0x400000000002001) (by decide))

private theorem at40fe (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40fe 0x4102 :=
  interval p 0x40fe 0x4102 [0x48, 0x8d, 0x75, 0xd4] d.move
    (moves (.lea_r64 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) (by decide))

private theorem at4102 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4102 0x4105 :=
  interval p 0x4102 0x4105 [0x45, 0x31, 0xe4] d.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)) (by decide))

private theorem at4105 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4105 0x4109 :=
  interval p 0x4105 0x4109 [0x48, 0x8d, 0x50, 0x01] d.move
    (moves (.lea_r64 0x48 (by decide) 2 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide))

private theorem at4109 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4109 0x410d :=
  interval p 0x4109 0x410d [0x48, 0x89, 0x53, 0x08] d.store64
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 3 (.d8 0x8)).addr s (offsetBy (pcAt 0x4109) 4)) 8 := mem
      exact ⟨0x48, 2, (.base 3 (.d8 0x8)), by decide, by decide, by decide, by decide, rfl,
        ⟨rfl, by rw [ip]; exact op.perms.2⟩, fun _ h => h⟩)

private theorem at410d (d : Rules) (p : Horizon r k t) : SiteRange r t 0x410d 0x4111 :=
  interval p 0x410d 0x4111 [0x44, 0x0f, 0xb6, 0x30] d.extend
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 0 .none).addr s (offsetBy (pcAt 0x410d) 4)) 1 := mem
      exact ⟨fun _ h => h, 6, (.base 0 .none), 1, by decide,
        .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide),
        by rw [ip]; exact op.span⟩)

private theorem at4111 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4111 0x4115 :=
  interval p 0x4111 0x4115 [0x41, 0x83, 0xfe, 0x22] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x22 (by decide) (by decide) (by decide)) (by decide))

private theorem at4115 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4115 0x411b :=
  interval p 0x4115 0x411b [0x0f, 0x84, 0x4e, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 4 0x24e
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at411b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x411b 0x411f :=
  interval p 0x411b 0x411f [0x41, 0x80, 0xfe, 0x20] d.alu
    (arithmetic (.cmp_r8_imm8_rex 0x41 0xfe 0x20 (by decide) (by decide) (by decide)) (by decide))

private theorem at411f (d : Rules) (p : Horizon r k t) : SiteRange r t 0x411f 0x4125 :=
  interval p 0x411f 0x4125 [0x0f, 0x82, 0x4f, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 2 0x24f
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4125 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4125 0x4129 :=
  interval p 0x4125 0x4129 [0x41, 0x83, 0xfe, 0x5c] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x5c (by decide) (by decide) (by decide)) (by decide))

private theorem at4129 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4129 0x412f :=
  interval p 0x4129 0x412f [0x0f, 0x85, 0x1d, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 5 0x21d
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at412f (d : Rules) (p : Horizon r k t) : SiteRange r t 0x412f 0x4132 :=
  interval p 0x412f 0x4132 [0x48, 0x39, 0xca] d.alu
    (arithmetic (.cmp_r64_r64 0x48 0xca (by decide) (by decide)) (by decide))

private theorem at4132 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4132 0x4138 :=
  interval p 0x4132 0x4138 [0x0f, 0x84, 0x3c, 0x02, 0x00, 0x00] d.jump
    (jumpIf32 4 0x23c
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4138 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4138 0x413c :=
  interval p 0x4138 0x413c [0x48, 0x8d, 0x48, 0x02] d.move
    (moves (.lea_r64 0x48 (by decide) 1 (.base 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (by decide))

private theorem at413c (d : Rules) (p : Horizon r k t) : SiteRange r t 0x413c 0x4140 :=
  interval p 0x413c 0x4140 [0x48, 0x89, 0x4b, 0x08] d.store64
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 3 (.d8 0x8)).addr s (offsetBy (pcAt 0x413c) 4)) 8 := mem
      exact ⟨0x48, 1, (.base 3 (.d8 0x8)), by decide, by decide, by decide, by decide, rfl,
        ⟨rfl, by rw [ip]; exact op.perms.2⟩, fun _ h => h⟩)

private theorem at4140 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4140 0x4145 :=
  interval p 0x4140 0x4145 [0x44, 0x0f, 0xb6, 0x70, 0x01] d.extend
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 0 (.d8 0x1)).addr s (offsetBy (pcAt 0x4140) 5)) 1 := mem
      exact ⟨fun _ h => h, 6, (.base 0 (.d8 0x1)), 1, by decide,
        .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide),
        by rw [ip]; exact op.span⟩)

private theorem at4145 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4145 0x4149 :=
  interval p 0x4145 0x4149 [0x44, 0x89, 0x75, 0xd4] d.store
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd4)).addr s (offsetBy (pcAt 0x4145) 4)) 4 := mem
      exact ⟨_, _, _, _, .mov_m32_r32 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩)

private theorem at4149 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4149 0x414d :=
  interval p 0x4149 0x414d [0x41, 0x83, 0xfe, 0x65] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x65 (by decide) (by decide) (by decide)) (by decide))

private theorem at414d (d : Rules) (p : Horizon r k t) : SiteRange r t 0x414d 0x4153 :=
  interval p 0x414d 0x4153 [0x0f, 0x8e, 0x8a, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 14 0x8a
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4153 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4153 0x4157 :=
  interval p 0x4153 0x4157 [0x41, 0x83, 0xfe, 0x71] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x71 (by decide) (by decide) (by decide)) (by decide))

private theorem at4157 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4157 0x415d :=
  interval p 0x4157 0x415d [0x0f, 0x8e, 0xa8, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 14 0xa8
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at415d (d : Rules) (p : Horizon r k t) : SiteRange r t 0x415d 0x4161 :=
  interval p 0x415d 0x4161 [0x41, 0x83, 0xfe, 0x72] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x72 (by decide) (by decide) (by decide)) (by decide))

private theorem at4161 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4161 0x4167 :=
  interval p 0x4161 0x4167 [0x0f, 0x84, 0xc4, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 4 0xc4
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4167 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4167 0x416b :=
  interval p 0x4167 0x416b [0x41, 0x83, 0xfe, 0x74] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x74 (by decide) (by decide) (by decide)) (by decide))

private theorem at416b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x416b 0x4171 :=
  interval p 0x416b 0x4171 [0x0f, 0x84, 0xaf, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 4 0xaf
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4171 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4171 0x4175 :=
  interval p 0x4171 0x4175 [0x41, 0x83, 0xfe, 0x75] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x75 (by decide) (by decide) (by decide)) (by decide))

private theorem at4175 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4175 0x417b :=
  interval p 0x4175 0x417b [0x0f, 0x85, 0xf9, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 5 0x1f9
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at417b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x417b 0x417e :=
  interval p 0x417b 0x417e [0x48, 0x89, 0xdf] d.move
    (moves (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))

private theorem at417e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x417e 0x4181 :=
  interval p 0x417e 0x4181 [0x49, 0x89, 0xf7] d.move
    (moves (.mov_r64_r64 0x49 0xf7 (by decide) (by decide)) (by decide))

private theorem at4181 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4181 0x4186 :=
  interval p 0x4181 0x4186 [0xe8, 0x00, 0x02, 0x00, 0x00] d.call
    (directCall 0x00000200 (by decide) rfl (by decide))

private theorem at4186 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4186 0x4188 :=
  interval p 0x4186 0x4188 [0x85, 0xc0] d.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))

private theorem at4188 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4188 0x418e :=
  interval p 0x4188 0x418e [0x0f, 0x84, 0xe6, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 4 0x1e6
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at418e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x418e 0x4192 :=
  interval p 0x418e 0x4192 [0x44, 0x8b, 0x75, 0xd4] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 5 (.d8 0xd4)).addr s (offsetBy (pcAt 0x418e) 4)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Rex 0x44 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at4192 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4192 0x4195 :=
  interval p 0x4192 0x4195 [0x45, 0x85, 0xf6] d.logic
    (logical (fun _ => .test_r32_r32_rex 0x45 0xf6 (by decide) (by decide)) (by decide))

private theorem at4195 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4195 0x419b :=
  interval p 0x4195 0x419b [0x0f, 0x84, 0xd9, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 4 0x1d9
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at419b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x419b 0x419e :=
  interval p 0x419b 0x419e [0x44, 0x89, 0xf0] d.move
    (moves (.mov_r32_r32_rex 0x44 0xf0 (by decide) (by decide)) (by decide))

private theorem at419e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x419e 0x41a3 :=
  interval p 0x419e 0x41a3 [0x25, 0x00, 0xfc, 0xff, 0xff] d.logic
    (logical (fun _ => .and_eax_imm32 0xfffffc00) (by decide))

private theorem at41a3 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41a3 0x41a8 :=
  interval p 0x41a3 0x41a8 [0x3d, 0x00, 0xd8, 0x00, 0x00] d.alu
    (arithmetic (.cmp_eax_imm32 0xd800) (by decide))

private theorem at41a8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41a8 0x41ae :=
  interval p 0x41a8 0x41ae [0x0f, 0x84, 0x93, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 4 0x93
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at41ae (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41ae 0x41b3 :=
  interval p 0x41ae 0x41b3 [0x3d, 0x00, 0xdc, 0x00, 0x00] d.alu
    (arithmetic (.cmp_eax_imm32 0xdc00) (by decide))

private theorem at41b3 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41b3 0x41bd :=
  interval p 0x41b3 0x41bd [0x48, 0xbf, 0x01, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04] d.move
    (moves (.mov_r64_imm64 0x48 0xbf (by decide) (by decide) 0x400000000002001) (by decide))

private theorem at41bd (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41bd 0x41c2 :=
  interval p 0x41bd 0x41c2 [0xb9, 0xe0, 0x00, 0x00, 0x00] d.move
    (moves (.mov_r32_imm32 0xb9 (by decide) 0xe0) (by decide))

private theorem at41c2 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41c2 0x41c8 :=
  interval p 0x41c2 0x41c8 [0x0f, 0x84, 0xac, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 4 0x1ac
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at41c8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41c8 0x41cb :=
  interval p 0x41c8 0x41cb [0x4c, 0x89, 0xfe] d.move
    (moves (.mov_r64_r64 0x4c 0xfe (by decide) (by decide)) (by decide))

private theorem at41cb (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41cb 0x41d2 :=
  interval p 0x41cb 0x41d2 [0x41, 0x81, 0xfe, 0x00, 0x00, 0x01, 0x00] d.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0x10000 (by decide) (by decide) (by decide)) (by decide))

private theorem at41d2 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41d2 0x41d8 :=
  interval p 0x41d2 0x41d8 [0x0f, 0x83, 0xf6, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 3 0xf6
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at41d8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41d8 0x41dd :=
  interval p 0x41d8 0x41dd [0xe9, 0x04, 0x01, 0x00, 0x00] d.jump
    (jump32 0x104 (by decide) (by decide))

private theorem at41dd (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41dd 0x41e1 :=
  interval p 0x41dd 0x41e1 [0x41, 0x8d, 0x46, 0xde] d.move
    (moves (.lea_r32_rex 0x41 (by decide) 0 (.base 14 (.d8 0xde)) (by decide) (by decide) (by decide)) (by decide))

private theorem at41e1 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41e1 0x41e4 :=
  interval p 0x41e1 0x41e4 [0x83, 0xf8, 0x3a] d.alu
    (arithmetic (.cmp_r32_imm8 0xf8 0x3a (by decide) (by decide)) (by decide))

private theorem at41e4 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41e4 0x41e6 :=
  interval p 0x41e4 0x41e6 [0x77, 0x0a] d.jump
    (jumpIf8 7 0xa
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at41e6 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41e6 0x41ea :=
  interval p 0x41e6 0x41ea [0x48, 0x0f, 0xa3, 0xc7] d.logic
    (by
      intro _ _ _ _
      let out := btKnown (knownAt (pcAt 0x41e6))
      have bits : FlagSet 1 out := FlagSet.single (i := 0) rfl
      exact ⟨out, ⟨out, .bt_r64_r64 0x48 (by decide) 0xc7 (by decide), fun _ h => h⟩, bits.project (by decide)⟩)

private theorem at41ea (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41ea 0x41f0 :=
  interval p 0x41ea 0x41f0 [0x0f, 0x82, 0x5c, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 2 0x15c
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at41f0 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41f0 0x41f4 :=
  interval p 0x41f0 0x41f4 [0x41, 0x83, 0xfe, 0x62] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x62 (by decide) (by decide) (by decide)) (by decide))

private theorem at41f4 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41f4 0x41fa :=
  interval p 0x41f4 0x41fa [0x0f, 0x85, 0x7a, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 5 0x17a
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at41fa (d : Rules) (p : Horizon r k t) : SiteRange r t 0x41fa 0x4200 :=
  interval p 0x41fa 0x4200 [0x41, 0xbe, 0x08, 0x00, 0x00, 0x00] d.move
    (moves (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x8) (by decide))

private theorem at4200 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4200 0x4205 :=
  interval p 0x4200 0x4205 [0xe9, 0x47, 0x01, 0x00, 0x00] d.jump
    (jump32 0x147 (by decide) (by decide))

private theorem at4205 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4205 0x4209 :=
  interval p 0x4205 0x4209 [0x41, 0x83, 0xfe, 0x66] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x66 (by decide) (by decide) (by decide)) (by decide))

private theorem at4209 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4209 0x420b :=
  interval p 0x4209 0x420b [0x74, 0x2b] d.jump
    (jumpIf8 4 0x2b
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at420b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x420b 0x420f :=
  interval p 0x420b 0x420f [0x41, 0x83, 0xfe, 0x6e] d.alu
    (arithmetic (.cmp_r32_imm8_rex 0x41 0xfe 0x6e (by decide) (by decide) (by decide)) (by decide))

private theorem at420f (d : Rules) (p : Horizon r k t) : SiteRange r t 0x420f 0x4215 :=
  interval p 0x420f 0x4215 [0x0f, 0x85, 0x5f, 0x01, 0x00, 0x00] d.jump
    (jumpIf32 5 0x15f
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4215 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4215 0x421b :=
  interval p 0x4215 0x421b [0x41, 0xbe, 0x0a, 0x00, 0x00, 0x00] d.move
    (moves (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0xa) (by decide))

private theorem at421b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x421b 0x4220 :=
  interval p 0x421b 0x4220 [0xe9, 0x2c, 0x01, 0x00, 0x00] d.jump
    (jump32 0x12c (by decide) (by decide))

private theorem at4220 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4220 0x4226 :=
  interval p 0x4220 0x4226 [0x41, 0xbe, 0x09, 0x00, 0x00, 0x00] d.move
    (moves (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x9) (by decide))

private theorem at4226 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4226 0x422b :=
  interval p 0x4226 0x422b [0xe9, 0x21, 0x01, 0x00, 0x00] d.jump
    (jump32 0x121 (by decide) (by decide))

private theorem at422b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x422b 0x4230 :=
  interval p 0x422b 0x4230 [0x41, 0xbe, 0x0d, 0x00, 0x00, 0x00] d.move
    (moves (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0xd) (by decide))

private theorem block40a2 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x40a2 0x40d0 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at40a2 d p)
          (at40a3 d p))
        (SiteRange.join
          (at40a6 d p)
          (at40a8 d p)))
      (SiteRange.join
        (SiteRange.join
          (at40aa d p)
          (at40ac d p))
        (SiteRange.join
          (at40ae d p)
          (at40af d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at40b0 d p)
          (at40b4 d p))
        (SiteRange.join
          (at40b8 d p)
          (at40bb d p)))
      (SiteRange.join
        (SiteRange.join
          (at40be d p)
          (at40c4 d p))
        (SiteRange.join
          (at40c7 d p)
          (at40cd d p)))))

private theorem block40d0 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x40d0 0x4111 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at40d0 d p)
          (at40d3 d p))
        (SiteRange.join
          (at40d7 d p)
          (at40da d p)))
      (SiteRange.join
        (SiteRange.join
          (at40dd d p)
          (at40df d p))
        (SiteRange.join
          (at40e2 d p)
          (at40e8 d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at40ea d p)
          (at40f1 d p))
        (SiteRange.join
          (at40f4 d p)
          (at40fe d p)))
      (SiteRange.join
        (SiteRange.join
          (at4102 d p)
          (at4105 d p))
        (SiteRange.join
          (at4109 d p)
          (at410d d p)))))

private theorem block4111 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x4111 0x415d :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at4111 d p)
          (at4115 d p))
        (SiteRange.join
          (at411b d p)
          (at411f d p)))
      (SiteRange.join
        (SiteRange.join
          (at4125 d p)
          (at4129 d p))
        (SiteRange.join
          (at412f d p)
          (at4132 d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at4138 d p)
          (at413c d p))
        (SiteRange.join
          (at4140 d p)
          (at4145 d p)))
      (SiteRange.join
        (SiteRange.join
          (at4149 d p)
          (at414d d p))
        (SiteRange.join
          (at4153 d p)
          (at4157 d p)))))

private theorem block415d (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x415d 0x41a3 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at415d d p)
          (at4161 d p))
        (SiteRange.join
          (at4167 d p)
          (at416b d p)))
      (SiteRange.join
        (SiteRange.join
          (at4171 d p)
          (at4175 d p))
        (SiteRange.join
          (at417b d p)
          (at417e d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at4181 d p)
          (at4186 d p))
        (SiteRange.join
          (at4188 d p)
          (at418e d p)))
      (SiteRange.join
        (SiteRange.join
          (at4192 d p)
          (at4195 d p))
        (SiteRange.join
          (at419b d p)
          (at419e d p)))))

private theorem block41a3 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x41a3 0x41f4 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at41a3 d p)
          (at41a8 d p))
        (SiteRange.join
          (at41ae d p)
          (at41b3 d p)))
      (SiteRange.join
        (SiteRange.join
          (at41bd d p)
          (at41c2 d p))
        (SiteRange.join
          (at41c8 d p)
          (at41cb d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at41d2 d p)
          (at41d8 d p))
        (SiteRange.join
          (at41dd d p)
          (at41e1 d p)))
      (SiteRange.join
        (SiteRange.join
          (at41e4 d p)
          (at41e6 d p))
        (SiteRange.join
          (at41ea d p)
          (at41f0 d p)))))

private theorem block41f4 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x41f4 0x4230 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (at41f4 d p)
        (SiteRange.join
          (at41fa d p)
          (at4200 d p)))
      (SiteRange.join
        (at4205 d p)
        (SiteRange.join
          (at4209 d p)
          (at420b d p))))
    (SiteRange.join
      (SiteRange.join
        (at420f d p)
        (SiteRange.join
          (at4215 d p)
          (at421b d p)))
      (SiteRange.join
        (at4220 d p)
        (SiteRange.join
          (at4226 d p)
          (at422b d p)))))

theorem quoted (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x40a2 0x4230 :=
  (SiteRange.join
    (SiteRange.join
      (block40a2 d p)
      (SiteRange.join
        (block40d0 d p)
        (block4111 d p)))
    (SiteRange.join
      (block415d d p)
      (SiteRange.join
        (block41a3 d p)
        (block41f4 d p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe
