import Harness.Proofs.ProcessTransportInitBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s : Slot.CPU} {ra : Word}

theorem ssl (p : Fr s 0x1ebaa 1 [ra]) : ∃ t, Tail s t 0x190 ra := by
  obtain ⟨a,push⟩ := ((point p).site (bs := [0x55]) (pinned1ebaa p.wide)).pushReg p.bank.room 0x1ebab 5 1
    (op1ebaa p.wide).step (op1ebaa p.wide).writes rfl rfl rfl
  have first : Leg s a := .make p push.rip (ServiceStep.ofStep (point p) (op1ebaa p.wide)
    ⟨p.rip,p.bank.room⟩ (pinned1ebaa p.wide) push.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [push.rip]; exact ((SafeReturn.library (by decide)).edge _).2.2))
  have fa := (Clock.pushedFrame p push).1
  obtain ⟨b,fb,hb,mb,gb⟩ := assign (op := op1ebab p.wide) fa 0x1ebae 5 (gpr a 4)
    (pinned1ebab p.wide) fa.rip rfl rfl (pos := Nat.zero_lt_succ _)
  obtain ⟨c,fc,hc,mc,gc⟩ := assign (op := op1ebae p.wide) fb 0x1ebb3 2 0x190
    (pinned1ebae p.wide) fb.rip rfl rfl (pos := Nat.zero_lt_succ _)
  obtain ⟨d,fd,hd,md,gd⟩ := assign (op := op1ebb3 p.wide) fc 0x1ebb5 6
    ((dword c 6 ^^^ dword c 6).setWidth 64) (pinned1ebb3 p.wide) fc.rip rfl rfl (pos := Nat.zero_lt_succ _)
  rw [BitVec.xor_self] at gd
  obtain ⟨e,fe,pop⟩ := Launch.Machine.popFrame fd
    (c := ⟨0x1ebb5,[0x5d]⟩) (pinned1ebb5 p.wide) 0x1ebb6 5 1
    (op1ebb5 p.wide).step (op1ebb5 p.wide).writes rfl rfl rfl
  have he : Leg d e := .make fd fe.rip (ServiceStep.ofStep (point fd) (op1ebb5 p.wide)
    ⟨fd.rip,fd.bank.used.1⟩ (pinned1ebb5 p.wide) pop.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [fe.rip]; exact ((SafeReturn.library (by decide)).edge _).2.2))
  obtain ⟨t,ft,ht,mt,gt⟩ := jump (op := op1ebb6 p.wide) fe
    (pinned1ebb6 p.wide) fe.rip rfl rfl (pos := Nat.zero_lt_succ _)
  exact ⟨t,body p push mb gb mc gc md gd pop ft mt gt
    (.cons first (.cons hb (.cons hc (.cons hd (.cons he (.one ht))))))⟩

theorem config (p : Fr s 0x1f26f 1 [ra]) : ∃ t, Tail s t 0xd0 ra := by
  obtain ⟨a,push⟩ := ((point p).site (bs := [0x55]) (pinned1f26f p.wide)).pushReg p.bank.room 0x1f270 5 1
    (op1f26f p.wide).step (op1f26f p.wide).writes rfl rfl rfl
  have first : Leg s a := .make p push.rip (ServiceStep.ofStep (point p) (op1f26f p.wide)
    ⟨p.rip,p.bank.room⟩ (pinned1f26f p.wide) push.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [push.rip]; exact ((SafeReturn.library (by decide)).edge _).2.2))
  have fa := (Clock.pushedFrame p push).1
  obtain ⟨b,fb,hb,mb,gb⟩ := assign (op := op1f270 p.wide) fa 0x1f273 5 (gpr a 4)
    (pinned1f270 p.wide) fa.rip rfl rfl (pos := Nat.zero_lt_succ _)
  obtain ⟨c,fc,hc,mc,gc⟩ := assign (op := op1f273 p.wide) fb 0x1f278 2 0xd0
    (pinned1f273 p.wide) fb.rip rfl rfl (pos := Nat.zero_lt_succ _)
  obtain ⟨d,fd,hd,md,gd⟩ := assign (op := op1f278 p.wide) fc 0x1f27a 6
    ((dword c 6 ^^^ dword c 6).setWidth 64) (pinned1f278 p.wide) fc.rip rfl rfl (pos := Nat.zero_lt_succ _)
  rw [BitVec.xor_self] at gd
  obtain ⟨e,fe,pop⟩ := Launch.Machine.popFrame fd
    (c := ⟨0x1f27a,[0x5d]⟩) (pinned1f27a p.wide) 0x1f27b 5 1
    (op1f27a p.wide).step (op1f27a p.wide).writes rfl rfl rfl
  have he : Leg d e := .make fd fe.rip (ServiceStep.ofStep (point fd) (op1f27a p.wide)
    ⟨fd.rip,fd.bank.used.1⟩ (pinned1f27a p.wide) pop.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [fe.rip]; exact ((SafeReturn.library (by decide)).edge _).2.2))
  obtain ⟨t,ft,ht,mt,gt⟩ := jump (op := op1f27b p.wide) fe
    (pinned1f27b p.wide) fe.rip rfl rfl (pos := Nat.zero_lt_succ _)
  exact ⟨t,body p push mb gb mc gc md gd pop ft mt gt
    (.cons first (.cons hb (.cons hc (.cons hd (.cons he (.one ht))))))⟩

theorem roots (p : Fr s 0x260f5 1 [ra]) : ∃ t, Tail s t 0x2e8 ra := by
  obtain ⟨a,push⟩ := ((point p).site (bs := [0x55]) (pinned260f5 p.wide)).pushReg p.bank.room 0x260f6 5 1
    (op260f5 p.wide).step (op260f5 p.wide).writes rfl rfl rfl
  have first : Leg s a := .make p push.rip (ServiceStep.ofStep (point p) (op260f5 p.wide)
    ⟨p.rip,p.bank.room⟩ (pinned260f5 p.wide) push.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [push.rip]; exact ((SafeReturn.library (by decide)).edge _).2.2))
  have fa := (Clock.pushedFrame p push).1
  obtain ⟨b,fb,hb,mb,gb⟩ := assign (op := op260f6 p.wide) fa 0x260f9 5 (gpr a 4)
    (pinned260f6 p.wide) fa.rip rfl rfl (pos := Nat.zero_lt_succ _)
  obtain ⟨c,fc,hc,mc,gc⟩ := assign (op := op260f9 p.wide) fb 0x260fe 2 0x2e8
    (pinned260f9 p.wide) fb.rip rfl rfl (pos := Nat.zero_lt_succ _)
  obtain ⟨d,fd,hd,md,gd⟩ := assign (op := op260fe p.wide) fc 0x26100 6
    ((dword c 6 ^^^ dword c 6).setWidth 64) (pinned260fe p.wide) fc.rip rfl rfl (pos := Nat.zero_lt_succ _)
  rw [BitVec.xor_self] at gd
  obtain ⟨e,fe,pop⟩ := Launch.Machine.popFrame fd
    (c := ⟨0x26100,[0x5d]⟩) (pinned26100 p.wide) 0x26101 5 1
    (op26100 p.wide).step (op26100 p.wide).writes rfl rfl rfl
  have he : Leg d e := .make fd fe.rip (ServiceStep.ofStep (point fd) (op26100 p.wide)
    ⟨fd.rip,fd.bank.used.1⟩ (pinned26100 p.wide) pop.step (pos := Nat.zero_lt_succ _)
    (flow := by rw [fe.rip]; exact ((SafeReturn.library (by decide)).edge _).2.2))
  obtain ⟨t,ft,ht,mt,gt⟩ := jump (op := op26101 p.wide) fe
    (pinned26101 p.wide) fe.rip rfl rfl (pos := Nat.zero_lt_succ _)
  exact ⟨t,body p push mb gb mc gc md gd pop ft mt gt
    (.cons first (.cons hb (.cons hc (.cons hd (.cons he (.one ht))))))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
