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

private theorem at3fbe (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fbe 0x3fbf :=
  interval p 0x3fbe 0x3fbf [0x55] d.stack
    (pushSite (fun _ h => .push 0x55 (by decide) h) rfl (by decide))

private theorem at3fbf (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fbf 0x3fc2 :=
  interval p 0x3fbf 0x3fc2 [0x48, 0x89, 0xe5] d.move
    (moves (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)) (by decide))

private theorem at3fc2 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fc2 0x3fc4 :=
  interval p 0x3fc2 0x3fc4 [0x41, 0x57] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x57 (by decide) (by decide) h) rfl (by decide))

private theorem at3fc4 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fc4 0x3fc6 :=
  interval p 0x3fc4 0x3fc6 [0x41, 0x56] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x56 (by decide) (by decide) h) rfl (by decide))

private theorem at3fc6 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fc6 0x3fc8 :=
  interval p 0x3fc6 0x3fc8 [0x41, 0x55] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x55 (by decide) (by decide) h) rfl (by decide))

private theorem at3fc8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fc8 0x3fca :=
  interval p 0x3fc8 0x3fca [0x41, 0x54] d.stack
    (pushSite (fun _ h => .pushRex 0x41 0x54 (by decide) (by decide) h) rfl (by decide))

private theorem at3fca (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fca 0x3fcb :=
  interval p 0x3fca 0x3fcb [0x53] d.stack
    (pushSite (fun _ h => .push 0x53 (by decide) h) rfl (by decide))

private theorem at3fcb (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fcb 0x3fcc :=
  interval p 0x3fcb 0x3fcc [0x50] d.stack
    (pushSite (fun _ h => .push 0x50 (by decide) h) rfl (by decide))

private theorem at3fcc (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fcc 0x3fcf :=
  interval p 0x3fcc 0x3fcf [0x48, 0x89, 0xd3] d.move
    (moves (.mov_r64_r64 0x48 0xd3 (by decide) (by decide)) (by decide))

private theorem at3fcf (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fcf 0x3fd5 :=
  interval p 0x3fcf 0x3fd5 [0x8b, 0x15, 0x73, 0x37, 0x8a, 0x00] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0x8a3773).addr s (offsetBy (pcAt 0x3fcf) 6)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Low 2 (.rip 0x8a3773) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at3fd5 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fd5 0x3fd8 :=
  interval p 0x3fd5 0x3fd8 [0x45, 0x31, 0xff] d.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) (by decide))

private theorem at3fd8 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fd8 0x3fda :=
  interval p 0x3fd8 0x3fda [0x39, 0xf2] d.alu
    (arithmetic (.cmp_r32_r32 0xf2 (by decide)) (by decide))

private theorem at3fda (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fda 0x3fe0 :=
  interval p 0x3fda 0x3fe0 [0x0f, 0x85, 0xb0, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 5 0xb0
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at3fe0 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fe0 0x3fe3 :=
  interval p 0x3fe0 0x3fe3 [0x48, 0x85, 0xdb] d.logic
    (logical (fun _ => .test_r64_r64 0x48 0xdb (by decide) (by decide)) (by decide))

private theorem at3fe3 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fe3 0x3fe9 :=
  interval p 0x3fe3 0x3fe9 [0x0f, 0x84, 0xa7, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 4 0xa7
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at3fe9 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fe9 0x3fec :=
  interval p 0x3fe9 0x3fec [0x48, 0x89, 0xf8] d.move
    (moves (.mov_r64_r64 0x48 0xf8 (by decide) (by decide)) (by decide))

private theorem at3fec (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fec 0x3fef :=
  interval p 0x3fec 0x3fef [0x48, 0x85, 0xff] d.logic
    (logical (fun _ => .test_r64_r64 0x48 0xff (by decide) (by decide)) (by decide))

private theorem at3fef (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3fef 0x3ff5 :=
  interval p 0x3fef 0x3ff5 [0x0f, 0x84, 0x9b, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 4 0x9b
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at3ff5 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3ff5 0x3ff7 :=
  interval p 0x3ff5 0x3ff7 [0x85, 0xd2] d.logic
    (logical (fun _ => .test_r32_r32 0xd2 (by decide)) (by decide))

private theorem at3ff7 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3ff7 0x3ffd :=
  interval p 0x3ff7 0x3ffd [0x0f, 0x84, 0x93, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 4 0x93
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at3ffd (d : Rules) (p : Horizon r k t) : SiteRange r t 0x3ffd 0x4003 :=
  interval p 0x3ffd 0x4003 [0x39, 0x0d, 0x71, 0x37, 0xde, 0x00] d.read
    (by
      intro s phys ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0xde3771).addr s (offsetBy (pcAt 0x3ffd) 6)) 4 := mem
      have enc := ReadAlu.Encoding.cmp_m32_r32 (s := s) 1 (.rip 0xde3771) (by decide) (by decide) (by decide)
      exact readSite (i := 0x3ffd) enc (by rw [ip]; exact op) phys (FlagSet.cfZf rfl rfl) (by decide))

private theorem at4003 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4003 0x4009 :=
  interval p 0x4003 0x4009 [0x0f, 0x87, 0x87, 0x00, 0x00, 0x00] d.jump
    (jumpIf32 7 0x87
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4009 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4009 0x400b :=
  interval p 0x4009 0x400b [0x89, 0xf2] d.move
    (moves (.mov_r32_r32 0xf2 (by decide)) (by decide))

private theorem at400b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x400b 0x4012 :=
  interval p 0x400b 0x4012 [0x48, 0x8d, 0x3d, 0x5e, 0x37, 0x9e, 0x00] d.move
    (moves (.lea_r64 0x48 (by decide) 7 (.rip 0x9e375e) (by decide) (by decide) (by decide)) (by decide))

private theorem at4012 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4012 0x4015 :=
  interval p 0x4012 0x4015 [0x48, 0x89, 0xc6] d.move
    (moves (.mov_r64_r64 0x48 0xc6 (by decide) (by decide)) (by decide))

private theorem at4015 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4015 0x401a :=
  interval p 0x4015 0x401a [0xe8, 0x84, 0xc0, 0xff, 0xff] d.call
    (directCall 0xffffc084 (by decide) rfl (by decide))

private theorem at401a (d : Rules) (p : Horizon r k t) : SiteRange r t 0x401a 0x401c :=
  interval p 0x401a 0x401c [0x85, 0xc0] d.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by decide))

private theorem at401c (d : Rules) (p : Horizon r k t) : SiteRange r t 0x401c 0x401e :=
  interval p 0x401c 0x401e [0x75, 0x72] d.jump
    (jumpIf8 5 0x72
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at401e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x401e 0x4024 :=
  interval p 0x401e 0x4024 [0x8b, 0x05, 0x4c, 0x37, 0xde, 0x00] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0xde374c).addr s (offsetBy (pcAt 0x401e) 6)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Low 0 (.rip 0xde374c) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at4024 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4024 0x4028 :=
  interval p 0x4024 0x4028 [0x44, 0x8d, 0x60, 0x01] d.move
    (moves (.lea_r32_rex 0x44 (by decide) 4 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide))

private theorem at4028 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4028 0x402c :=
  interval p 0x4028 0x402c [0x48, 0x8d, 0x04, 0x80] d.move
    (moves (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at402c (d : Rules) (p : Horizon r k t) : SiteRange r t 0x402c 0x4033 :=
  interval p 0x402c 0x4033 [0x4c, 0x8d, 0x2d, 0x1d, 0x37, 0x8a, 0x00] d.move
    (moves (.lea_r64 0x4c (by decide) 5 (.rip 0x8a371d) (by decide) (by decide) (by decide)) (by decide))

private theorem at4033 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4033 0x4038 :=
  interval p 0x4033 0x4038 [0x45, 0x3b, 0x64, 0x85, 0x04] d.read
    (by
      intro s phys ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 13 (some 0) 2 (.d8 0x4)).addr s (offsetBy (pcAt 0x4033) 5)) 4 := mem
      have enc := ReadAlu.Encoding.cmp_r32_m32_rex (s := s) 0x45 (by decide) 4 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide)
      exact readSite (i := 0x4033) enc (by rw [ip]; exact op) phys (FlagSet.cfZf rfl rfl) (by decide))

private theorem at4038 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4038 0x403a :=
  interval p 0x4038 0x403a [0x73, 0x4f] d.jump
    (jumpIf8 3 0x4f
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at403a (d : Rules) (p : Horizon r k t) : SiteRange r t 0x403a 0x403d :=
  interval p 0x403a 0x403d [0x44, 0x89, 0xe0] d.move
    (moves (.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide)) (by decide))

private theorem at403d (d : Rules) (p : Horizon r k t) : SiteRange r t 0x403d 0x4040 :=
  interval p 0x403d 0x4040 [0x44, 0x39, 0xe0] d.alu
    (arithmetic (.cmp_r32_r32_rex 0x44 0xe0 (by decide) (by decide)) (by decide))

private theorem at4040 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4040 0x4042 :=
  interval p 0x4040 0x4042 [0x74, 0x06] d.jump
    (jumpIf8 4 0x6
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4042 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4042 0x4045 :=
  interval p 0x4042 0x4045 [0xc6, 0x03, 0x2c] d.store
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.base 3 .none).addr s (offsetBy (pcAt 0x4042) 3)) 1 := mem
      exact ⟨_, _, _, _, .mov_m8_imm8 (.base 3 .none) (by decide) (by decide) (by decide) 0x2c,
        ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩)

private theorem at4045 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4045 0x4048 :=
  interval p 0x4045 0x4048 [0x48, 0xff, 0xc3] d.alu
    (increment (.inc_r64 0x48 0xc3 (by decide) (by decide) (by decide)) (by decide))

private theorem at4048 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4048 0x404a :=
  interval p 0x4048 0x404a [0x89, 0xc0] d.move
    (moves (.mov_r32_r32 0xc0 (by decide)) (by decide))

private theorem at404a (d : Rules) (p : Horizon r k t) : SiteRange r t 0x404a 0x404e :=
  interval p 0x404a 0x404e [0x4c, 0x8d, 0x34, 0x80] d.move
    (moves (.lea_r64 0x4c (by decide) 6 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at404e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x404e 0x4053 :=
  interval p 0x404e 0x4053 [0x43, 0x8b, 0x74, 0xb5, 0x0c] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 13 (some 14) 2 (.d8 0xc)).addr s (offsetBy (pcAt 0x404e) 5)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Rex 0x43 (by decide) 6 (.sib 13 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at4053 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4053 0x4058 :=
  interval p 0x4053 0x4058 [0x47, 0x8b, 0x7c, 0xb5, 0x10] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 13 (some 14) 2 (.d8 0x10)).addr s (offsetBy (pcAt 0x4053) 5)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Rex 0x47 (by decide) 7 (.sib 13 (some 14) 2 (.d8 0x10)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at4058 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4058 0x405b :=
  interval p 0x4058 0x405b [0x41, 0x29, 0xf7] d.alu
    (arithmetic (.sub_r32_r32_rex 0x41 0xf7 (by decide) (by decide)) (by decide))

private theorem at405b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x405b 0x4062 :=
  interval p 0x405b 0x4062 [0x48, 0x8d, 0x05, 0x0e, 0x37, 0x9e, 0x00] d.move
    (moves (.lea_r64 0x48 (by decide) 0 (.rip 0x9e370e) (by decide) (by decide) (by decide)) (by decide))

private theorem at4062 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4062 0x4065 :=
  interval p 0x4062 0x4065 [0x48, 0x01, 0xc6] d.alu
    (arithmetic (.add_r64_r64 0x48 0xc6 (by decide) (by decide)) (by decide))

private theorem at4065 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4065 0x4068 :=
  interval p 0x4065 0x4068 [0x48, 0x89, 0xdf] d.move
    (moves (.mov_r64_r64 0x48 0xdf (by decide) (by decide)) (by decide))

private theorem at4068 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4068 0x406b :=
  interval p 0x4068 0x406b [0x4c, 0x89, 0xfa] d.move
    (moves (.mov_r64_r64 0x4c 0xfa (by decide) (by decide)) (by decide))

private theorem at406b (d : Rules) (p : Horizon r k t) : SiteRange r t 0x406b 0x4070 :=
  interval p 0x406b 0x4070 [0xe8, 0xaf, 0xbf, 0xff, 0xff] d.call
    (directCall 0xffffbfaf (by decide) rfl (by decide))

private theorem at4070 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4070 0x4073 :=
  interval p 0x4070 0x4073 [0x4c, 0x01, 0xfb] d.alu
    (arithmetic (.add_r64_r64 0x4c 0xfb (by decide) (by decide)) (by decide))

private theorem at4073 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4073 0x4078 :=
  interval p 0x4073 0x4078 [0x43, 0x8b, 0x44, 0xb5, 0x04] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 13 (some 14) 2 (.d8 0x4)).addr s (offsetBy (pcAt 0x4073) 5)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Rex 0x43 (by decide) 0 (.sib 13 (some 14) 2 (.d8 0x4)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at4078 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4078 0x407e :=
  interval p 0x4078 0x407e [0x8b, 0x0d, 0xf2, 0x36, 0xde, 0x00] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0xde36f2).addr s (offsetBy (pcAt 0x4078) 6)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Low 1 (.rip 0xde36f2) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at407e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x407e 0x4082 :=
  interval p 0x407e 0x4082 [0x48, 0x8d, 0x0c, 0x89] d.move
    (moves (.lea_r64 0x48 (by decide) 1 (.sib 1 (some 1) 2 .none) (by decide) (by decide) (by decide)) (by decide))

private theorem at4082 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4082 0x4087 :=
  interval p 0x4082 0x4087 [0x41, 0x3b, 0x44, 0x8d, 0x04] d.read
    (by
      intro s phys ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.sib 13 (some 1) 2 (.d8 0x4)).addr s (offsetBy (pcAt 0x4082) 5)) 4 := mem
      have enc := ReadAlu.Encoding.cmp_r32_m32_rex (s := s) 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide)
      exact readSite (i := 0x4082) enc (by rw [ip]; exact op) phys (FlagSet.cfZf rfl rfl) (by decide))

private theorem at4087 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4087 0x4089 :=
  interval p 0x4087 0x4089 [0x72, 0xb4] d.jump
    (jumpIf8 2 0xb4
      (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide))

private theorem at4089 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4089 0x4090 :=
  interval p 0x4089 0x4090 [0x44, 0x8b, 0x3d, 0xe4, 0x36, 0xde, 0x00] d.load
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s ((AddrMode.rip 0xde36e4).addr s (offsetBy (pcAt 0x4089) 7)) 4 := mem
      exact ⟨_, _, _, _, _, .r32Rex 0x44 (by decide) 7 (.rip 0xde36e4) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩)

private theorem at4090 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4090 0x4093 :=
  interval p 0x4090 0x4093 [0x44, 0x89, 0xf8] d.move
    (moves (.mov_r32_r32_rex 0x44 0xf8 (by decide) (by decide)) (by decide))

private theorem at4093 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4093 0x4097 :=
  interval p 0x4093 0x4097 [0x48, 0x83, 0xc4, 0x08] d.alu
    (arithmetic (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)) (by decide))

private theorem at4097 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4097 0x4098 :=
  interval p 0x4097 0x4098 [0x5b] d.stack
    (popSite (fun _ h => .pop 0x5b (by decide) h) rfl (by decide))

private theorem at4098 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x4098 0x409a :=
  interval p 0x4098 0x409a [0x41, 0x5c] d.stack
    (popSite (fun _ h => .popRex 0x41 0x5c (by decide) (by decide) h) rfl (by decide))

private theorem at409a (d : Rules) (p : Horizon r k t) : SiteRange r t 0x409a 0x409c :=
  interval p 0x409a 0x409c [0x41, 0x5d] d.stack
    (popSite (fun _ h => .popRex 0x41 0x5d (by decide) (by decide) h) rfl (by decide))

private theorem at409c (d : Rules) (p : Horizon r k t) : SiteRange r t 0x409c 0x409e :=
  interval p 0x409c 0x409e [0x41, 0x5e] d.stack
    (popSite (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) h) rfl (by decide))

private theorem at409e (d : Rules) (p : Horizon r k t) : SiteRange r t 0x409e 0x40a0 :=
  interval p 0x409e 0x40a0 [0x41, 0x5f] d.stack
    (popSite (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) h) rfl (by decide))

private theorem at40a0 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40a0 0x40a1 :=
  interval p 0x40a0 0x40a1 [0x5d] d.stack
    (popSite (fun _ h => .pop 0x5d (by decide) h) rfl (by decide))

private theorem at40a1 (d : Rules) (p : Horizon r k t) : SiteRange r t 0x40a1 0x40a2 :=
  interval p 0x40a1 0x40a2 [0xc3] d.ret
    (by
      refine preserved ?_ (by decide)
      intro s _ ip mem
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have op : OperandBytes s (stackPtr s) 8 ∧
          (stackTop s).toNat < memoryLimit Slot.Mem := mem
      exact ⟨rfl, ⟨⟨rfl, op.1.perms.1⟩, op.2⟩, rfl⟩)

private theorem block3fbe (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x3fbe 0x3fec :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at3fbe d p)
          (at3fbf d p))
        (SiteRange.join
          (at3fc2 d p)
          (at3fc4 d p)))
      (SiteRange.join
        (SiteRange.join
          (at3fc6 d p)
          (at3fc8 d p))
        (SiteRange.join
          (at3fca d p)
          (at3fcb d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at3fcc d p)
          (at3fcf d p))
        (SiteRange.join
          (at3fd5 d p)
          (at3fd8 d p)))
      (SiteRange.join
        (SiteRange.join
          (at3fda d p)
          (at3fe0 d p))
        (SiteRange.join
          (at3fe3 d p)
          (at3fe9 d p)))))

private theorem block3fec (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x3fec 0x4033 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at3fec d p)
          (at3fef d p))
        (SiteRange.join
          (at3ff5 d p)
          (at3ff7 d p)))
      (SiteRange.join
        (SiteRange.join
          (at3ffd d p)
          (at4003 d p))
        (SiteRange.join
          (at4009 d p)
          (at400b d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at4012 d p)
          (at4015 d p))
        (SiteRange.join
          (at401a d p)
          (at401c d p)))
      (SiteRange.join
        (SiteRange.join
          (at401e d p)
          (at4024 d p))
        (SiteRange.join
          (at4028 d p)
          (at402c d p)))))

private theorem block4033 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x4033 0x406b :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at4033 d p)
          (at4038 d p))
        (SiteRange.join
          (at403a d p)
          (at403d d p)))
      (SiteRange.join
        (SiteRange.join
          (at4040 d p)
          (at4042 d p))
        (SiteRange.join
          (at4045 d p)
          (at4048 d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at404a d p)
          (at404e d p))
        (SiteRange.join
          (at4053 d p)
          (at4058 d p)))
      (SiteRange.join
        (SiteRange.join
          (at405b d p)
          (at4062 d p))
        (SiteRange.join
          (at4065 d p)
          (at4068 d p)))))

private theorem block406b (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x406b 0x40a1 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at406b d p)
          (at4070 d p))
        (SiteRange.join
          (at4073 d p)
          (at4078 d p)))
      (SiteRange.join
        (SiteRange.join
          (at407e d p)
          (at4082 d p))
        (SiteRange.join
          (at4087 d p)
          (at4089 d p))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (at4090 d p)
          (at4093 d p))
        (SiteRange.join
          (at4097 d p)
          (at4098 d p)))
      (SiteRange.join
        (SiteRange.join
          (at409a d p)
          (at409c d p))
        (SiteRange.join
          (at409e d p)
          (at40a0 d p)))))

private theorem block40a1 (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x40a1 0x40a2 :=
  (at40a1 d p)

theorem history (d : Rules) (p : Horizon r k t) :
    SiteRange r t 0x3fbe 0x40a2 :=
  (SiteRange.join
    (SiteRange.join
      (block3fbe d p)
      (block3fec d p))
    (SiteRange.join
      (block4033 d p)
      (SiteRange.join
        (block406b d p)
        (block40a1 d p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe
