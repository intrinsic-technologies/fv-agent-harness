import Harness.Proofs.HighPC2100Forms
import Harness.Proofs.ProcessSlotWord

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

private theorem part2101 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2101 0x211c := by
  have s2101 := High.covered (i := 0x2101) (b := 0x2104) (f := RegMove.form)
    (bytes := [0x41, 0x89, 0xde]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x41 0xde (by decide) (by decide)))
    (Ops.pinned2101 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2104 := High.covered (i := 0x2104) (b := 0x2108) (f := ReadAlu.Form)
    (bytes := [0x4c, 0x03, 0x75, 0xa8]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xa8)).addr s (offsetBy (pcAt 0x2104) 4)) 8 := op
      refine ⟨(liveOut 0x2104).getLsbD, ⟨_, _, _, _, .add_r64_m64 0x4c (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.empty _).project (by decide))
    (Ops.pinned2104 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2108 := High.covered (i := 0x2108) (b := 0x210c) (f := RegMove.form)
    (bytes := [0x4d, 0x8d, 0x7d, 0xff]) p rules.move
    (Cert.move (.lea_r64 0x4d (by decide) 7 (.base 13 (.d8 0xff)) (by decide) (by decide) (by decide)))
    (Ops.pinned2108 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s210c := High.covered (i := 0x210c) (b := 0x210e) (f := regLogicForm)
    (bytes := [0x31, 0xdb]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xdb (by decide)))
    (Ops.pinned210c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s210e := High.covered (i := 0x210e) (b := 0x2112) (f := storeForm)
    (bytes := [0x41, 0x88, 0x04, 0x1e]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.sib 14 (some 3) 0 .none).addr s (offsetBy (pcAt 0x210e) 4)) 1 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m8_r8_rex 0x41 (by decide) 0 (.sib 14 (some 3) 0 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x210e)⟩)
    (Ops.pinned210e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2112 := High.covered (i := 0x2112) (b := 0x2115) (f := regAluForm)
    (bytes := [0x49, 0x39, 0xdf]) p rules.alu
    (Cert.alu (.cmp_r64_r64 0x49 0xdf (by decide) (by decide)))
    (Ops.pinned2112 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2115 := High.covered (i := 0x2115) (b := 0x2117) (f := jumpForm)
    (bytes := [0x74, 0x15]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x15
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2115 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2117 := High.covered (i := 0x2117) (b := 0x211c) (f := callForm)
    (bytes := [0xe8, 0x29, 0x02, 0x00, 0x00]) p rules.call
    (Cert.call 0x229)
    (Ops.pinned2117 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2101 s2104) (SiteRange.join s2108 s210c)) (SiteRange.join (SiteRange.join s210e s2112) (SiteRange.join s2115 s2117))

private theorem part211c (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x211c 0x213a := by
  have s211c := High.covered (i := 0x211c) (b := 0x211f) (f := regAluForm)
    (bytes := [0x48, 0xff, 0xc3]) p rules.alu
    (Cert.inc (.inc_r64 0x48 0xc3 (by decide) (by decide) (by decide)))
    (Ops.pinned211c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s211f := High.covered (i := 0x211f) (b := 0x2121) (f := regLogicForm)
    (bytes := [0x85, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned211f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2121 := High.covered (i := 0x2121) (b := 0x2123) (f := jumpForm)
    (bytes := [0x79, 0xeb]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 9 0xeb
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2121 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2123 := High.covered (i := 0x2123) (b := 0x2126) (f := regAluForm)
    (bytes := [0x4c, 0x39, 0xeb]) p rules.alu
    (Cert.alu (.cmp_r64_r64 0x4c 0xeb (by decide) (by decide)))
    (Ops.pinned2123 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2126 := High.covered (i := 0x2126) (b := 0x212c) (f := jumpForm)
    (bytes := [0x0f, 0x82, 0xa9, 0x00, 0x00, 0x00]) p rules.jump
    (Cert.jump (fun _ ip => .jcc32 2 0xa9
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2126 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s212c := High.covered (i := 0x212c) (b := 0x2131) (f := callForm)
    (bytes := [0xe8, 0x14, 0x02, 0x00, 0x00]) p rules.call
    (Cert.call 0x214)
    (Ops.pinned212c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2131 := High.covered (i := 0x2131) (b := 0x2134) (f := regAluForm)
    (bytes := [0x83, 0xf8, 0x0d]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0xd (by decide) (by decide)))
    (Ops.pinned2131 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2134 := High.covered (i := 0x2134) (b := 0x213a) (f := jumpForm)
    (bytes := [0x0f, 0x85, 0x9b, 0x00, 0x00, 0x00]) p rules.jump
    (Cert.jump (fun _ ip => .jcc32 5 0x9b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2134 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s211c s211f) (SiteRange.join s2121 s2123)) (SiteRange.join (SiteRange.join s2126 s212c) (SiteRange.join s2131 s2134))

private theorem part213a (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x213a 0x215f := by
  have s213a := High.covered (i := 0x213a) (b := 0x213f) (f := callForm)
    (bytes := [0xe8, 0x06, 0x02, 0x00, 0x00]) p rules.call
    (Cert.call 0x206)
    (Ops.pinned213a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s213f := High.covered (i := 0x213f) (b := 0x2142) (f := regAluForm)
    (bytes := [0x83, 0xf8, 0x0a]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0xa (by decide) (by decide)))
    (Ops.pinned213f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2142 := High.covered (i := 0x2142) (b := 0x2148) (f := jumpForm)
    (bytes := [0x0f, 0x85, 0x8d, 0x00, 0x00, 0x00]) p rules.jump
    (Cert.jump (fun _ ip => .jcc32 5 0x8d
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2142 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2148 := High.covered (i := 0x2148) (b := 0x214c) (f := ReadAlu.Form)
    (bytes := [0x44, 0x03, 0x6d, 0xbc]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xbc)).addr s (offsetBy (pcAt 0x2148) 4)) 4 := op
      refine ⟨(liveOut 0x2148).getLsbD, ⟨_, _, _, _, .add_r32_m32_rex 0x44 (by decide) 5 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.empty _).project (by decide))
    (Ops.pinned2148 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s214c := High.covered (i := 0x214c) (b := 0x214f) (f := regAluForm)
    (bytes := [0x41, 0xff, 0xc4]) p rules.alu
    (Cert.inc (.inc_r32_rex 0x41 0xc4 (by decide) (by decide) (by decide)))
    (Ops.pinned214c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s214f := High.covered (i := 0x214f) (b := 0x2152) (f := RegMove.form)
    (bytes := [0x44, 0x89, 0xeb]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xeb (by decide) (by decide)))
    (Ops.pinned214f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2152 := High.covered (i := 0x2152) (b := 0x2159) (f := regAluForm)
    (bytes := [0x41, 0x81, 0xfc, 0x00, 0x20, 0x00, 0x00]) p rules.alu
    (Cert.alu (.cmp_r32_imm32_rex 0x41 0xfc 0x2000 (by decide) (by decide) (by decide)))
    (Ops.pinned2152 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2159 := High.covered (i := 0x2159) (b := 0x215f) (f := jumpForm)
    (bytes := [0x0f, 0x85, 0x4b, 0xff, 0xff, 0xff]) p rules.jump
    (Cert.jump (fun _ ip => .jcc32 5 0xffffff4b
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2159 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s213a s213f) (SiteRange.join s2142 s2148)) (SiteRange.join (SiteRange.join s214c s214f) (SiteRange.join s2152 s2159))

private theorem part215f (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x215f 0x2172 := by
  have s215f := High.covered (i := 0x215f) (b := 0x2161) (f := jumpForm)
    (bytes := [0xeb, 0x54]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x54 (by rw [ip]; decide)))
    (Ops.pinned215f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2161 := High.covered (i := 0x2161) (b := 0x2164) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xed]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
    (Ops.pinned2161 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2164 := High.covered (i := 0x2164) (b := 0x2167) (f := RegMove.form)
    (bytes := [0x44, 0x89, 0xe8]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xe8 (by decide) (by decide)))
    (Ops.pinned2164 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2167 := High.covered (i := 0x2167) (b := 0x216b) (f := regAluForm)
    (bytes := [0x48, 0x83, 0xc4, 0x38]) p rules.alu
    (Cert.alu (.add_r64_imm8 0x48 0xc4 0x38 (by decide) (by decide) (by decide)))
    (Ops.pinned2167 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s216b := High.covered (i := 0x216b) (b := 0x216c) (f := stackForm)
    (bytes := [0x5b]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5b (by decide) h))
    (Ops.pinned216b (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s216c := High.covered (i := 0x216c) (b := 0x216e) (f := stackForm)
    (bytes := [0x41, 0x5c]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5c (by decide) (by decide) h))
    (Ops.pinned216c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s216e := High.covered (i := 0x216e) (b := 0x2170) (f := stackForm)
    (bytes := [0x41, 0x5d]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5d (by decide) (by decide) h))
    (Ops.pinned216e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2170 := High.covered (i := 0x2170) (b := 0x2172) (f := stackForm)
    (bytes := [0x41, 0x5e]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) h))
    (Ops.pinned2170 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s215f s2161) (SiteRange.join s2164 s2167)) (SiteRange.join (SiteRange.join s216b s216c) (SiteRange.join s216e s2170))

private theorem part2172 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2172 0x2186 := by
  have s2172 := High.covered (i := 0x2172) (b := 0x2174) (f := stackForm)
    (bytes := [0x41, 0x5f]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) h))
    (Ops.pinned2172 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2174 := High.covered (i := 0x2174) (b := 0x2175) (f := stackForm)
    (bytes := [0x5d]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5d (by decide) h))
    (Ops.pinned2174 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2175 := High.covered (i := 0x2175) (b := 0x2176) (f := retForm)
    (bytes := [0xc3]) p rules.ret
    (Cert.ret (i := 0x2175))
    (Ops.pinned2175 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2176 := High.covered (i := 0x2176) (b := 0x217a) (f := ReadAlu.Form)
    (bytes := [0x83, 0x7d, 0xc0, 0x00]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x2176) 4)) 4 := op
      refine ⟨(liveOut 0x2176).getLsbD, ⟨_, _, _, _, .cmp_m32_imm8 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) 0x0,
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.zf rfl).project (by decide))
    (Ops.pinned2176 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s217a := High.covered (i := 0x217a) (b := 0x217c) (f := jumpForm)
    (bytes := [0x74, 0x39]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x39
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned217a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s217c := High.covered (i := 0x217c) (b := 0x2181) (f := callForm)
    (bytes := [0xe8, 0xc4, 0x01, 0x00, 0x00]) p rules.call
    (Cert.call 0x1c4)
    (Ops.pinned217c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2181 := High.covered (i := 0x2181) (b := 0x2184) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xed]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
    (Ops.pinned2181 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2184 := High.covered (i := 0x2184) (b := 0x2186) (f := regLogicForm)
    (bytes := [0x85, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned2184 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2172 s2174) (SiteRange.join s2175 s2176)) (SiteRange.join (SiteRange.join s217a s217c) (SiteRange.join s2181 s2184))

private theorem part2186 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2186 0x21a1 := by
  have s2186 := High.covered (i := 0x2186) (b := 0x2188) (f := jumpForm)
    (bytes := [0x78, 0xdc]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 8 0xdc
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2186 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2188 := High.covered (i := 0x2188) (b := 0x218b) (f := loadForm)
    (bytes := [0x8b, 0x5d, 0xc0]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x2188) 3)) 4 := op
      exact ⟨_, ⟨_, _, _, _, _, .r32Low 3 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x2188)⟩)
    (Ops.pinned2188 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s218b := High.covered (i := 0x218b) (b := 0x2190) (f := RegMove.form)
    (bytes := [0xb9, 0x01, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xb9 (by decide) 0x1))
    (Ops.pinned218b (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2190 := High.covered (i := 0x2190) (b := 0x2193) (f := RegMove.form)
    (bytes := [0x49, 0x89, 0xce]) p rules.move
    (Cert.move (.mov_r64_r64 0x49 0xce (by decide) (by decide)))
    (Ops.pinned2190 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2193 := High.covered (i := 0x2193) (b := 0x2197) (f := movLoadForm)
    (bytes := [0x48, 0x8b, 0x4d, 0xa8]) p movLoadTransport
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xa8)).addr s (offsetBy (pcAt 0x2193) 4)) 8 := op
      exact ⟨knownAt (pcAt 0x2193), ⟨0x48, 1, (.base 5 (.d8 0xa8)), by decide, by decide, rfl, rfl, rfl,
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, fun _ h => h⟩, Cert.preserve (i := 0x2193)⟩)
    (Ops.pinned2193 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2197 := High.covered (i := 0x2197) (b := 0x219c) (f := storeForm)
    (bytes := [0x42, 0x88, 0x44, 0x31, 0xff]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.sib 1 (some 14) 0 (.d8 0xff)).addr s (offsetBy (pcAt 0x2197) 5)) 1 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m8_r8_rex 0x42 (by decide) 0 (.sib 1 (some 14) 0 (.d8 0xff)) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x2197)⟩)
    (Ops.pinned2197 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s219c := High.covered (i := 0x219c) (b := 0x219f) (f := regAluForm)
    (bytes := [0x4c, 0x39, 0xf3]) p rules.alu
    (Cert.alu (.cmp_r64_r64 0x4c 0xf3 (by decide) (by decide)))
    (Ops.pinned219c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s219f := High.covered (i := 0x219f) (b := 0x21a1) (f := jumpForm)
    (bytes := [0x74, 0x0d]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0xd
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned219f (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2186 s2188) (SiteRange.join s218b s2190)) (SiteRange.join (SiteRange.join s2193 s2197) (SiteRange.join s219c s219f))

private theorem part21a1 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x21a1 0x21b7 := by
  have s21a1 := High.covered (i := 0x21a1) (b := 0x21a6) (f := callForm)
    (bytes := [0xe8, 0x9f, 0x01, 0x00, 0x00]) p rules.call
    (Cert.call 0x19f)
    (Ops.pinned21a1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21a6 := High.covered (i := 0x21a6) (b := 0x21aa) (f := RegMove.form)
    (bytes := [0x49, 0x8d, 0x4e, 0x01]) p rules.move
    (Cert.move (.lea_r64 0x49 (by decide) 1 (.base 14 (.d8 0x1)) (by decide) (by decide) (by decide)))
    (Ops.pinned21a6 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21aa := High.covered (i := 0x21aa) (b := 0x21ac) (f := regLogicForm)
    (bytes := [0x85, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned21aa (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21ac := High.covered (i := 0x21ac) (b := 0x21ae) (f := jumpForm)
    (bytes := [0x79, 0xe2]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 9 0xe2
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned21ac (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21ae := High.covered (i := 0x21ae) (b := 0x21b1) (f := regAluForm)
    (bytes := [0x49, 0x39, 0xde]) p rules.alu
    (Cert.alu (.cmp_r64_r64 0x49 0xde (by decide) (by decide)))
    (Ops.pinned21ae (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21b1 := High.covered (i := 0x21b1) (b := 0x21b3) (f := jumpForm)
    (bytes := [0x72, 0xb1]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 2 0xb1
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned21b1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21b3 := High.covered (i := 0x21b3) (b := 0x21b5) (f := jumpForm)
    (bytes := [0xeb, 0x20]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x20 (by rw [ip]; decide)))
    (Ops.pinned21b3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21b5 := High.covered (i := 0x21b5) (b := 0x21b7) (f := regLogicForm)
    (bytes := [0x31, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xc0 (by decide)))
    (Ops.pinned21b5 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s21a1 s21a6) (SiteRange.join s21aa s21ac)) (SiteRange.join (SiteRange.join s21ae s21b1) (SiteRange.join s21b3 s21b5))

private theorem part21b7 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x21b7 0x21d1 := by
  have s21b7 := High.covered (i := 0x21b7) (b := 0x21b9) (f := jumpForm)
    (bytes := [0xeb, 0x18]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x18 (by rw [ip]; decide)))
    (Ops.pinned21b7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21b9 := High.covered (i := 0x21b9) (b := 0x21be) (f := callForm)
    (bytes := [0xe8, 0x30, 0x00, 0x00, 0x00]) p rules.call
    (Cert.call 0x30)
    (Ops.pinned21b9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21be := High.covered (i := 0x21be) (b := 0x21c0) (f := regLogicForm)
    (bytes := [0x31, 0xc9]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xc9 (by decide)))
    (Ops.pinned21be (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21c0 := High.covered (i := 0x21c0) (b := 0x21c7) (f := ReadAlu.Form)
    (bytes := [0x80, 0x3d, 0xc9, 0x24, 0x16, 0x00, 0x00]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x1624c9).addr s (offsetBy (pcAt 0x21c0) 7)) 1 := op
      refine ⟨(liveOut 0x21c0).getLsbD, ⟨_, _, _, _, .cmp_m8_imm8 (.rip 0x1624c9) (by decide) (by decide) (by decide) 0x0,
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.zf rfl).project (by decide))
    (Ops.pinned21c0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21c7 := High.covered (i := 0x21c7) (b := 0x21ca) (f := condForm)
    (bytes := [0x0f, 0x45, 0xd9]) p rules.cond
    (Cert.cond 5 (.cmov32 0xd9 (by decide)))
    (Ops.pinned21c7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21ca := High.covered (i := 0x21ca) (b := 0x21cc) (f := regLogicForm)
    (bytes := [0x85, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r32_r32 0xc0 (by decide)))
    (Ops.pinned21ca (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21cc := High.covered (i := 0x21cc) (b := 0x21cf) (f := condForm)
    (bytes := [0x0f, 0x44, 0xd8]) p rules.cond
    (Cert.cond 4 (.cmov32 0xd8 (by decide)))
    (Ops.pinned21cc (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21cf := High.covered (i := 0x21cf) (b := 0x21d1) (f := RegMove.form)
    (bytes := [0x89, 0xd8]) p rules.move
    (Cert.move (.mov_r32_r32 0xd8 (by decide)))
    (Ops.pinned21cf (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s21b7 s21b9) (SiteRange.join s21be s21c0)) (SiteRange.join (SiteRange.join s21c7 s21ca) (SiteRange.join s21cc s21cf))

private theorem part21d1 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x21d1 0x21ee := by
  have s21d1 := High.covered (i := 0x21d1) (b := 0x21d5) (f := movStoreForm)
    (bytes := [0x48, 0x89, 0x45, 0xc0]) p movStoreTransport
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x21d1) 4)) 8 := op
      exact ⟨knownAt (pcAt 0x21d1), ⟨0x48, 0, (.base 5 (.d8 0xc0)), by decide, by decide, rfl, rfl, rfl,
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, fun _ h => h⟩, Cert.preserve (i := 0x21d1)⟩)
    (Ops.pinned21d1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21d5 := High.covered (i := 0x21d5) (b := 0x21db) (f := loadForm)
    (bytes := [0x8b, 0x05, 0xa1, 0x24, 0x16, 0x00]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x1624a1).addr s (offsetBy (pcAt 0x21d5) 6)) 4 := op
      exact ⟨_, ⟨_, _, _, _, _, .r32Low 0 (.rip 0x1624a1) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x21d5)⟩)
    (Ops.pinned21d5 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21db := High.covered (i := 0x21db) (b := 0x21de) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xed]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
    (Ops.pinned21db (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21de := High.covered (i := 0x21de) (b := 0x21e4) (f := ReadAlu.Form)
    (bytes := [0x3b, 0x05, 0x9c, 0x24, 0x16, 0x00]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x16249c).addr s (offsetBy (pcAt 0x21de) 6)) 4 := op
      refine ⟨(liveOut 0x21de).getLsbD, ⟨_, _, _, _, .cmp_r32_m32 0 (.rip 0x16249c) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.zf rfl).project (by decide))
    (Ops.pinned21de (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21e4 := High.covered (i := 0x21e4) (b := 0x21e9) (f := condLoadForm)
    (bytes := [0x44, 0x0f, 0x44, 0x6d, 0xc0]) p rules.condLoad
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x21e4) 5)) 4 := op
      have cond : KnownCondition (knownAt (pcAt 0x21e4)) 4 := by
        intro f hf
        cases f <;> revert hf <;> decide
      exact ⟨_, ⟨4, _, _, _, .cmov32Rex 0x44 (by decide) 5 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide),
        cond, ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x21e4)⟩)
    (Ops.pinned21e4 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s21e9 := High.covered (i := 0x21e9) (b := 0x21ee) (f := jumpForm)
    (bytes := [0xe9, 0x76, 0xff, 0xff, 0xff]) p rules.jump
    (Cert.jump (fun _ ip => .jmp32 0xffffff76 (by rw [ip]; decide)))
    (Ops.pinned21e9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join s21d1 (SiteRange.join s21d5 s21db)) (SiteRange.join s21de (SiteRange.join s21e4 s21e9))

theorem responseRange (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2101 0x21ee :=
  SiteRange.join
    (SiteRange.join
    (SiteRange.join (part2101 rules p) (part211c rules p))
    (SiteRange.join (part213a rules p) (part215f rules p)))
    (SiteRange.join
    (SiteRange.join (part2172 rules p) (part2186 rules p))
    (SiteRange.join (part21a1 rules p)
    (SiteRange.join (part21b7 rules p) (part21d1 rules p))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
