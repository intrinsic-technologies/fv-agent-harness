import Harness.Proofs.ProcessAppSendRules
import Harness.Proofs.ProcessAppSendSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem verified (rules : Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x170d := by
  refine High.executes (f := ReadAlu.Form) (i := 0x170d) (bytes := [0x80, 0x3D, 0x14, 0xEA, 0x05, 0x00, 0x01])
    p rules.read ?_ (Ops.pinned170d (σ := Slot.Mem) (by decide))
  intro s phys ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have operand : OperandBytes s ((AddrMode.rip 0x5ea14).addr s (pcAt 0x170d + 7)) 1 := access
  let eff := cmpM8Imm8Effect s.RIP 7 (.rip 0x5ea14) 1 s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x170d)) eff
  refine ⟨out,⟨_,_,_,eff,.cmp_m8_imm8 (.rip 0x5ea14) (by decide) (by decide) (by decide) 1,
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact operand.perms.1
  · exact (FlagSet.zf (known := out) rfl).project (by decide)

private theorem deadline (rules : Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x1732 := by
  refine High.executes (f := ReadAlu.Form) (i := 0x1732) (bytes := [0x48, 0x3B, 0x05, 0xDF, 0xE9, 0x05, 0x00])
    p rules.read ?_ (Ops.pinned1732 (σ := Slot.Mem) (by decide))
  intro s phys ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have operand : OperandBytes s ((AddrMode.rip 0x5e9df).addr s (pcAt 0x1732 + 7)) 8 := access
  let eff := cmpR64M64Effect s.RIP 0 (.rip 0x5e9df) s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x1732)) eff
  refine ⟨out,⟨_,_,_,eff,.cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5e9df) (by decide) (by decide) (by decide),
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact operand.perms.1
  · exact (FlagSet.single (i := 0) (known := out) rfl).project (by decide)

private theorem expires (rules : Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x173b := by
  refine High.executes (f := ReadAlu.Form) (i := 0x173b) (bytes := [0x48, 0x3B, 0x05, 0xDE, 0xE9, 0x05, 0x00])
    p rules.read ?_ (Ops.pinned173b (σ := Slot.Mem) (by decide))
  intro s phys ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have operand : OperandBytes s ((AddrMode.rip 0x5e9de).addr s (pcAt 0x173b + 7)) 8 := access
  let eff := cmpR64M64Effect s.RIP 0 (.rip 0x5e9de) s
  let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x173b)) eff
  refine ⟨out,⟨_,_,_,eff,.cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5e9de) (by decide) (by decide) (by decide),
    ⟨rfl,?_⟩,fun _ h => h⟩,?_⟩
  · rw [ip]
    exact operand.perms.1
  · exact (FlagSet.single (i := 0) (known := out) rfl).project (by decide)

private theorem minimum (rules : Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x1752 := by
  refine High.executes (f := condForm) (i := 0x1752) (bytes := [0x4D, 0x0F, 0x42, 0xEE])
    p rules.cond ?_ (Ops.pinned1752 (σ := Slot.Mem) (by decide))
  intro s phys ip access
  exact ⟨knownAt (pcAt 0x1752),⟨2,.cmov64 0x4d 0xee (by decide) (by decide),
    (by intro f hf; cases f <;> revert hf <;> decide),rfl⟩,(FlagSet.empty _).project (by decide)⟩

private theorem returnSite (rules : Rules) (p : Horizon r k t) :
    ExecutesSite r t 0x178c := by
  refine High.executes (f := retForm) (i := 0x178c) (bytes := [0xC3])
    p rules.ret ?_ (Ops.pinned178c (σ := Slot.Mem) (by decide))
  intro s phys ip access
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    access
  exact ⟨knownAt (pcAt 0x178c),⟨rfl,⟨⟨rfl,operand.1.perms.1⟩,operand.2⟩,rfl⟩,
    (FlagSet.empty _).project (by decide)⟩

theorem forms (rules : Rules) : AppSendForms := by
  intro r k t p _
  apply Sites.range
  exact {
    at16fd := rules.stackSite p (i := 0x16fd) (raw := [0x55])
      (Ops.pinned16fd (σ := Slot.Mem) (by decide)) (fun s access =>
        .push 0x55 (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at16fe := rules.moveSite p (i := 0x16fe) (raw := [0x48, 0x89, 0xE5])
      (Ops.pinned16fe (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))
    at1701 := rules.stackSite p (i := 0x1701) (raw := [0x41, 0x57])
      (Ops.pinned1701 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pushRex 0x41 0x57 (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1703 := rules.stackSite p (i := 0x1703) (raw := [0x41, 0x56])
      (Ops.pinned1703 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pushRex 0x41 0x56 (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1705 := rules.stackSite p (i := 0x1705) (raw := [0x41, 0x55])
      (Ops.pinned1705 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pushRex 0x41 0x55 (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1707 := rules.stackSite p (i := 0x1707) (raw := [0x41, 0x54])
      (Ops.pinned1707 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pushRex 0x41 0x54 (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at1709 := rules.stackSite p (i := 0x1709) (raw := [0x53])
      (Ops.pinned1709 (σ := Slot.Mem) (by decide)) (fun s access =>
        .push 0x53 (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at170a := rules.stackSite p (i := 0x170a) (raw := [0x50])
      (Ops.pinned170a (σ := Slot.Mem) (by decide)) (fun s access =>
        .push 0x50 (by decide)
          (OperandBytes.perms (show OperandBytes s (pushAddr s) 8 from access)).2)
    at170b := rules.logicSite p (i := 0x170b) (raw := [0x31, 0xDB])
      (Ops.pinned170b (σ := Slot.Mem) (by decide)) (fun _ _ => .xor_r32_r32 0xdb (by decide))
    at170d := verified rules p
    at1714 := rules.branchSite p (i := 0x1714) (raw := [0x75, 0x66])
      (Ops.pinned1714 (σ := Slot.Mem) (by decide)) 5 0x66
        (by intro f hf; cases f <;> revert hf <;> decide)
    at1716 := rules.moveSite p (i := 0x1716) (raw := [0x49, 0x89, 0xF6])
      (Ops.pinned1716 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x49 0xf6 (by decide) (by decide))
    at1719 := rules.logicSite p (i := 0x1719) (raw := [0x48, 0x85, 0xF6])
      (Ops.pinned1719 (σ := Slot.Mem) (by decide)) (fun _ _ => .test_r64_r64 0x48 0xf6 (by decide) (by decide))
    at171c := rules.branchSite p (i := 0x171c) (raw := [0x74, 0x59])
      (Ops.pinned171c (σ := Slot.Mem) (by decide)) 4 0x59
        (by intro f hf; cases f <;> revert hf <;> decide)
    at171e := rules.moveSite p (i := 0x171e) (raw := [0x49, 0x89, 0xFF])
      (Ops.pinned171e (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x49 0xff (by decide) (by decide))
    at1721 := rules.moveSite p (i := 0x1721) (raw := [0x4C, 0x8D, 0x25, 0x08, 0xEA, 0x15, 0x00])
      (Ops.pinned1721 (σ := Slot.Mem) (by decide))
        (.lea_r64 0x4c (by decide) 4 (.rip 0x15ea08) (by decide) (by decide) (by decide))
    at1728 := rules.callSite p (i := 0x1728) (raw := [0xE8, 0x37, 0xEA, 0xFF, 0xFF])
      (Ops.pinned1728 (σ := Slot.Mem) (by decide)) 0xffffea37
    at172d := rules.logicSite p (i := 0x172d) (raw := [0x48, 0x85, 0xC0])
      (Ops.pinned172d (σ := Slot.Mem) (by decide)) (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))
    at1730 := rules.branchSite p (i := 0x1730) (raw := [0x74, 0x4A])
      (Ops.pinned1730 (σ := Slot.Mem) (by decide)) 4 0x4a
        (by intro f hf; cases f <;> revert hf <;> decide)
    at1732 := deadline rules p
    at1739 := rules.branchSite p (i := 0x1739) (raw := [0x73, 0x41])
      (Ops.pinned1739 (σ := Slot.Mem) (by decide)) 3 0x41
        (by intro f hf; cases f <;> revert hf <;> decide)
    at173b := expires rules p
    at1742 := rules.branchSite p (i := 0x1742) (raw := [0x73, 0x38])
      (Ops.pinned1742 (σ := Slot.Mem) (by decide)) 3 0x38
        (by intro f hf; cases f <;> revert hf <;> decide)
    at1744 := rules.moveSite p (i := 0x1744) (raw := [0xB8, 0x00, 0x40, 0x00, 0x00])
      (Ops.pinned1744 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xb8 (by decide) 0x4000)
    at1749 := rules.aluSite p (i := 0x1749) (raw := [0x49, 0x39, 0xC6])
      (Ops.pinned1749 (σ := Slot.Mem) (by decide)) (.cmp_r64_r64 0x49 0xc6 (by decide) (by decide))
    at174c := rules.moveSite p (i := 0x174c) (raw := [0x41, 0xBD, 0x00, 0x40, 0x00, 0x00])
      (Ops.pinned174c (σ := Slot.Mem) (by decide)) (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x4000)
    at1752 := minimum rules p
    at1756 := rules.moveSite p (i := 0x1756) (raw := [0x4C, 0x89, 0xE7])
      (Ops.pinned1756 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide))
    at1759 := rules.moveSite p (i := 0x1759) (raw := [0x4C, 0x89, 0xFE])
      (Ops.pinned1759 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4c 0xfe (by decide) (by decide))
    at175c := rules.moveSite p (i := 0x175c) (raw := [0x4C, 0x89, 0xEA])
      (Ops.pinned175c (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4c 0xea (by decide) (by decide))
    at175f := rules.callSite p (i := 0x175f) (raw := [0xE8, 0xA5, 0xCB, 0x01, 0x00])
      (Ops.pinned175f (σ := Slot.Mem) (by decide)) 0x1cba5
    at1764 := rules.logicSite p (i := 0x1764) (raw := [0x85, 0xC0])
      (Ops.pinned1764 (σ := Slot.Mem) (by decide)) (fun _ _ => .test_r32_r32 0xc0 (by decide))
    at1766 := rules.branchSite p (i := 0x1766) (raw := [0x7E, 0x14])
      (Ops.pinned1766 (σ := Slot.Mem) (by decide)) 14 0x14
        (by intro f hf; cases f <;> revert hf <;> decide)
    at1768 := rules.moveSite p (i := 0x1768) (raw := [0x89, 0xC0])
      (Ops.pinned1768 (σ := Slot.Mem) (by decide)) (.mov_r32_r32 0xc0 (by decide))
    at176a := rules.aluSite p (i := 0x176a) (raw := [0x49, 0x39, 0xC5])
      (Ops.pinned176a (σ := Slot.Mem) (by decide)) (.cmp_r64_r64 0x49 0xc5 (by decide) (by decide))
    at176d := rules.branchSite p (i := 0x176d) (raw := [0x72, 0x0D])
      (Ops.pinned176d (σ := Slot.Mem) (by decide)) 2 0x0d
        (by intro f hf; cases f <;> revert hf <;> decide)
    at176f := rules.aluSite p (i := 0x176f) (raw := [0x49, 0x01, 0xC7])
      (Ops.pinned176f (σ := Slot.Mem) (by decide)) (.add_r64_r64 0x49 0xc7 (by decide) (by decide))
    at1772 := rules.aluSite p (i := 0x1772) (raw := [0x49, 0x29, 0xC6])
      (Ops.pinned1772 (σ := Slot.Mem) (by decide)) (.sub_r64_r64 0x49 0xc6 (by decide) (by decide))
    at1775 := rules.branchSite p (i := 0x1775) (raw := [0x75, 0xB1])
      (Ops.pinned1775 (σ := Slot.Mem) (by decide)) 5 0xb1
        (by intro f hf; cases f <;> revert hf <;> decide)
    at1777 := rules.moveSite p (i := 0x1777) (raw := [0xBB, 0x01, 0x00, 0x00, 0x00])
      (Ops.pinned1777 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xbb (by decide) 0x1)
    at177c := rules.moveSite p (i := 0x177c) (raw := [0x89, 0xD8])
      (Ops.pinned177c (σ := Slot.Mem) (by decide)) (.mov_r32_r32 0xd8 (by decide))
    at177e := rules.aluSite p (i := 0x177e) (raw := [0x48, 0x83, 0xC4, 0x08])
      (Ops.pinned177e (σ := Slot.Mem) (by decide)) (.add_r64_imm8 0x48 0xc4 0x08 (by decide) (by decide) (by decide))
    at1782 := rules.stackSite p (i := 0x1782) (raw := [0x5B])
      (Ops.pinned1782 (σ := Slot.Mem) (by decide)) (fun s access =>
        .pop 0x5b (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at1783 := rules.stackSite p (i := 0x1783) (raw := [0x41, 0x5C])
      (Ops.pinned1783 (σ := Slot.Mem) (by decide)) (fun s access =>
        .popRex 0x41 0x5c (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at1785 := rules.stackSite p (i := 0x1785) (raw := [0x41, 0x5D])
      (Ops.pinned1785 (σ := Slot.Mem) (by decide)) (fun s access =>
        .popRex 0x41 0x5d (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at1787 := rules.stackSite p (i := 0x1787) (raw := [0x41, 0x5E])
      (Ops.pinned1787 (σ := Slot.Mem) (by decide)) (fun s access =>
        .popRex 0x41 0x5e (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at1789 := rules.stackSite p (i := 0x1789) (raw := [0x41, 0x5F])
      (Ops.pinned1789 (σ := Slot.Mem) (by decide)) (fun s access =>
        .popRex 0x41 0x5f (by decide) (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at178b := rules.stackSite p (i := 0x178b) (raw := [0x5D])
      (Ops.pinned178b (σ := Slot.Mem) (by decide)) (fun s access =>
        .pop 0x5d (by decide)
          (OperandBytes.perms (show OperandBytes s (stackPtr s) 8 from access)).1)
    at178c := returnSite rules p
  }

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
