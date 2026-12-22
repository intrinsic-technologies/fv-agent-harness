import Harness.Proofs.ProcessAppSendRules
import Harness.Proofs.ProcessSlotRegAluSbb
import Harness.Proofs.ProcessTransportAppReadRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem pc179c (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x179c := by
  refine High.executes (f := ReadAlu.Form) (i := 0x179c) (bytes := [0x80, 0x3D, 0x85, 0xE9, 0x05, 0x00, 0x01])
    p rules.read ?_ (Ops.pinned179c (σ := Slot.Mem) (by decide))
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.rip 0x5e985).addr s (pcAt 0x179c + 7)) 1 := access
  let effect := cmpM8Imm8Effect s.RIP 7 (.rip 0x5e985) 1 s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x179c)) effect
  refine ⟨out,⟨_,_,_,effect,.cmp_m8_imm8 (.rip 0x5e985) (by decide) (by decide) (by decide) 0x1,
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact op.perms.1
  · exact (FlagSet.zf (known := out) rfl).project (by decide)

private theorem pc17b5 (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x17b5 := by
  refine High.executes (f := ReadAlu.Form) (i := 0x17b5) (bytes := [0x48, 0x3B, 0x05, 0x5C, 0xE9, 0x05, 0x00])
    p rules.read ?_ (Ops.pinned17b5 (σ := Slot.Mem) (by decide))
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.rip 0x5e95c).addr s (pcAt 0x17b5 + 7)) 8 := access
  let effect := cmpR64M64Effect s.RIP 0 (.rip 0x5e95c) s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x17b5)) effect
  refine ⟨out,⟨_,_,_,effect,.cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5e95c) (by decide) (by decide) (by decide),
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact op.perms.1
  · exact (FlagSet.single (i := 0) (known := out) rfl).project (by decide)

private theorem pc17be (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x17be := by
  refine High.executes (f := ReadAlu.Form) (i := 0x17be) (bytes := [0x48, 0x3B, 0x05, 0x5B, 0xE9, 0x05, 0x00])
    p rules.read ?_ (Ops.pinned17be (σ := Slot.Mem) (by decide))
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.rip 0x5e95b).addr s (pcAt 0x17be + 7)) 8 := access
  let effect := cmpR64M64Effect s.RIP 0 (.rip 0x5e95b) s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x17be)) effect
  refine ⟨out,⟨_,_,_,effect,.cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5e95b) (by decide) (by decide) (by decide),
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact op.perms.1
  · exact (FlagSet.single (i := 0) (known := out) rfl).project (by decide)

private theorem pc17ec (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x17ec := by
  refine High.executes (f := ReadAlu.Form) (i := 0x17ec) (bytes := [0x48, 0x3B, 0x05, 0x2D, 0xE9, 0x05, 0x00])
    p rules.read ?_ (Ops.pinned17ec (σ := Slot.Mem) (by decide))
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.rip 0x5e92d).addr s (pcAt 0x17ec + 7)) 8 := access
  let effect := cmpR64M64Effect s.RIP 0 (.rip 0x5e92d) s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x17ec)) effect
  refine ⟨out,⟨_,_,_,effect,.cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5e92d) (by decide) (by decide) (by decide),
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact op.perms.1
  · exact (FlagSet.single (i := 0) (known := out) rfl).project (by decide)

private theorem pc17f8 (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x17f8 := by
  refine High.executes (f := condForm) (i := 0x17f8) (bytes := [0x44, 0x0F, 0x43, 0xF9])
    p rules.cond ?_ (Ops.pinned17f8 (σ := Slot.Mem) (by decide))
  intro s _ _ _
  exact ⟨knownAt (pcAt 0x17f8),⟨3,.cmov32Rex 0x44 0xf9 (by decide) (by decide),
    (by intro f hf; cases f <;> revert hf <;> decide),rfl⟩,
    (FlagSet.empty _).project (by decide)⟩

private theorem pc17fc (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x17fc := by
  refine High.executes (f := ReadAlu.Form) (i := 0x17fc) (bytes := [0x48, 0x3B, 0x05, 0x15, 0xE9, 0x05, 0x00])
    p rules.read ?_ (Ops.pinned17fc (σ := Slot.Mem) (by decide))
  intro s _ ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s ((AddrMode.rip 0x5e915).addr s (pcAt 0x17fc + 7)) 8 := access
  let effect := cmpR64M64Effect s.RIP 0 (.rip 0x5e915) s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x17fc)) effect
  refine ⟨out,⟨_,_,_,effect,.cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5e915) (by decide) (by decide) (by decide),
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact op.perms.1
  · exact (FlagSet.single (i := 0) (known := out) rfl).project (by decide)

private theorem pc1803 (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x1803 := by
  refine High.executes (f := condForm) (i := 0x1803) (bytes := [0x44, 0x0F, 0x43, 0xF9])
    p rules.cond ?_ (Ops.pinned1803 (σ := Slot.Mem) (by decide))
  intro s _ _ _
  exact ⟨knownAt (pcAt 0x1803),⟨3,.cmov32Rex 0x44 0xf9 (by decide) (by decide),
    (by intro f hf; cases f <;> revert hf <;> decide),rfl⟩,
    (FlagSet.empty _).project (by decide)⟩

private theorem pc180d (sbb : RegSbbTransport) (p : Horizon r k t) :
    ExecutesSite r t 0x180d := by
  refine High.executes (f := regSbbForm) (i := 0x180d) (bytes := [0x19, 0xDB])
    p sbb ?_ (Ops.pinned180d (σ := Slot.Mem) (by decide))
  intro s _ _ _
  exact ⟨regAluFlags false (knownAt (pcAt 0x180d)),
    ⟨by decide,.sbb_r32_r32 0xdb (by decide),fun _ h => h.2⟩,
    (FlagSet.empty _).project (by decide)⟩

private theorem pc181e (rules : AppSend.Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x181e := by
  refine High.executes (f := retForm) (i := 0x181e) (bytes := [0xC3])
    p rules.ret ?_ (Ops.pinned181e (σ := Slot.Mem) (by decide))
  intro s _ _ access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have op : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := access
  exact ⟨knownAt (pcAt 0x181e),⟨rfl,⟨⟨rfl,op.1.perms.1⟩,op.2⟩,rfl⟩,
    (FlagSet.empty _).project (by decide)⟩

theorem forms (rules : AppSend.Rules) (sbb : RegSbbTransport) : AppReadSites := by
  intro r k t p _
  apply Starts.range
  exact {
    at178d := rules.stackSite p (i := 0x178d) (raw := [0x55])
      (Ops.pinned178d (σ := Slot.Mem) (by decide)) (fun s access =>
        .push 0x55 (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at178e := rules.moveSite p (i := 0x178e) (raw := [0x48, 0x89, 0xE5])
      (Ops.pinned178e (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))
    at1791 := rules.stackSite p (i := 0x1791) (raw := [0x41, 0x57])
      (Ops.pinned1791 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pushRex 0x41 0x57 (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1793 := rules.stackSite p (i := 0x1793) (raw := [0x41, 0x56])
      (Ops.pinned1793 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pushRex 0x41 0x56 (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1795 := rules.stackSite p (i := 0x1795) (raw := [0x53])
      (Ops.pinned1795 (σ := Slot.Mem) (by decide)) (fun s access =>
        .push 0x53 (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1796 := rules.stackSite p (i := 0x1796) (raw := [0x50])
      (Ops.pinned1796 (σ := Slot.Mem) (by decide)) (fun s access =>
        .push 0x50 (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1797 := rules.moveSite p (i := 0x1797) (raw := [0xBB, 0xFF, 0xFF, 0xFF, 0xFF])
      (Ops.pinned1797 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xbb (by decide) 0xffffffff)
    at179c := pc179c rules p
    at17a3 := rules.branchSite p (i := 0x17a3) (raw := [0x75, 0x6D])
      (Ops.pinned17a3 (σ := Slot.Mem) (by decide)) 5 0x6d
        (by intro f hf; cases f <;> revert hf <;> decide)
    at17a5 := rules.moveSite p (i := 0x17a5) (raw := [0x49, 0x89, 0xF6])
      (Ops.pinned17a5 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x49 0xf6 (by decide) (by decide))
    at17a8 := rules.moveSite p (i := 0x17a8) (raw := [0x49, 0x89, 0xFF])
      (Ops.pinned17a8 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x49 0xff (by decide) (by decide))
    at17ab := rules.callSite p (i := 0x17ab) (raw := [0xE8, 0xB4, 0xE9, 0xFF, 0xFF])
      (Ops.pinned17ab (σ := Slot.Mem) (by decide)) 0xffffe9b4
    at17b0 := rules.logicSite p (i := 0x17b0) (raw := [0x48, 0x85, 0xC0])
      (Ops.pinned17b0 (σ := Slot.Mem) (by decide)) (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))
    at17b3 := rules.branchSite p (i := 0x17b3) (raw := [0x74, 0x5D])
      (Ops.pinned17b3 (σ := Slot.Mem) (by decide)) 4 0x5d
        (by intro f hf; cases f <;> revert hf <;> decide)
    at17b5 := pc17b5 rules p
    at17bc := rules.branchSite p (i := 0x17bc) (raw := [0x73, 0x54])
      (Ops.pinned17bc (σ := Slot.Mem) (by decide)) 3 0x54
        (by intro f hf; cases f <;> revert hf <;> decide)
    at17be := pc17be rules p
    at17c5 := rules.branchSite p (i := 0x17c5) (raw := [0x73, 0x4B])
      (Ops.pinned17c5 (σ := Slot.Mem) (by decide)) 3 0x4b
        (by intro f hf; cases f <;> revert hf <;> decide)
    at17c7 := rules.moveSite p (i := 0x17c7) (raw := [0x48, 0x8D, 0x3D, 0x62, 0xE9, 0x15, 0x00])
      (Ops.pinned17c7 (σ := Slot.Mem) (by decide)) (.lea_r64 0x48 (by decide) 7 (.rip 0x15e962) (by decide) (by decide) (by decide))
    at17ce := rules.moveSite p (i := 0x17ce) (raw := [0x4C, 0x89, 0xFE])
      (Ops.pinned17ce (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4c 0xfe (by decide) (by decide))
    at17d1 := rules.moveSite p (i := 0x17d1) (raw := [0x4C, 0x89, 0xF2])
      (Ops.pinned17d1 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4c 0xf2 (by decide) (by decide))
    at17d4 := rules.callSite p (i := 0x17d4) (raw := [0xE8, 0x2C, 0xC9, 0x01, 0x00])
      (Ops.pinned17d4 (σ := Slot.Mem) (by decide)) 0x1c92c
    at17d9 := rules.logicSite p (i := 0x17d9) (raw := [0x85, 0xC0])
      (Ops.pinned17d9 (σ := Slot.Mem) (by decide)) (fun _ _ => .test_r32_r32 0xc0 (by decide))
    at17db := rules.branchSite p (i := 0x17db) (raw := [0x7E, 0x35])
      (Ops.pinned17db (σ := Slot.Mem) (by decide)) 14 0x35
        (by intro f hf; cases f <;> revert hf <;> decide)
    at17dd := rules.moveSite p (i := 0x17dd) (raw := [0x41, 0x89, 0xC7])
      (Ops.pinned17dd (σ := Slot.Mem) (by decide)) (.mov_r32_r32_rex 0x41 0xc7 (by decide) (by decide))
    at17e0 := rules.moveSite p (i := 0x17e0) (raw := [0x89, 0xC0])
      (Ops.pinned17e0 (σ := Slot.Mem) (by decide)) (.mov_r32_r32 0xc0 (by decide))
    at17e2 := rules.aluSite p (i := 0x17e2) (raw := [0x4C, 0x39, 0xF0])
      (Ops.pinned17e2 (σ := Slot.Mem) (by decide)) (.cmp_r64_r64 0x4c 0xf0 (by decide) (by decide))
    at17e5 := rules.branchSite p (i := 0x17e5) (raw := [0x77, 0x2B])
      (Ops.pinned17e5 (σ := Slot.Mem) (by decide)) 7 0x2b
        (by intro f hf; cases f <;> revert hf <;> decide)
    at17e7 := rules.callSite p (i := 0x17e7) (raw := [0xE8, 0x78, 0xE9, 0xFF, 0xFF])
      (Ops.pinned17e7 (σ := Slot.Mem) (by decide)) 0xffffe978
    at17ec := pc17ec rules p
    at17f3 := rules.moveSite p (i := 0x17f3) (raw := [0xB9, 0xFF, 0xFF, 0xFF, 0xFF])
      (Ops.pinned17f3 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xb9 (by decide) 0xffffffff)
    at17f8 := pc17f8 rules p
    at17fc := pc17fc rules p
    at1803 := pc1803 rules p
    at1807 := rules.logicSite p (i := 0x1807) (raw := [0x31, 0xDB])
      (Ops.pinned1807 (σ := Slot.Mem) (by decide)) (fun _ _ => .xor_r32_r32 0xdb (by decide))
    at1809 := rules.aluSite p (i := 0x1809) (raw := [0x48, 0x83, 0xF8, 0x01])
      (Ops.pinned1809 (σ := Slot.Mem) (by decide)) (.cmp_r64_imm8 0x48 0xf8 0x1 (by decide) (by decide) (by decide))
    at180d := pc180d sbb p
    at180f := rules.logicSite p (i := 0x180f) (raw := [0x44, 0x09, 0xFB])
      (Ops.pinned180f (σ := Slot.Mem) (by decide)) (fun _ _ => .or_r32_r32_rex 0x44 0xfb (by decide) (by decide))
    at1812 := rules.moveSite p (i := 0x1812) (raw := [0x89, 0xD8])
      (Ops.pinned1812 (σ := Slot.Mem) (by decide)) (.mov_r32_r32 0xd8 (by decide))
    at1814 := rules.aluSite p (i := 0x1814) (raw := [0x48, 0x83, 0xC4, 0x08])
      (Ops.pinned1814 (σ := Slot.Mem) (by decide)) (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    at1818 := rules.stackSite p (i := 0x1818) (raw := [0x5B])
      (Ops.pinned1818 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pop 0x5b (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at1819 := rules.stackSite p (i := 0x1819) (raw := [0x41, 0x5E])
      (Ops.pinned1819 (σ := Slot.Mem) (by decide)) (fun s access =>
        .popRex 0x41 0x5e (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at181b := rules.stackSite p (i := 0x181b) (raw := [0x41, 0x5F])
      (Ops.pinned181b (σ := Slot.Mem) (by decide)) (fun s access =>
        .popRex 0x41 0x5f (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at181d := rules.stackSite p (i := 0x181d) (raw := [0x5D])
      (Ops.pinned181d (σ := Slot.Mem) (by decide)) (fun s access =>
        .pop 0x5d (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at181e := pc181e rules p
  }

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
