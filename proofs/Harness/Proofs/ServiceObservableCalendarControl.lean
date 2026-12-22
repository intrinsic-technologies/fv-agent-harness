import Harness.Proofs.ServiceObservableCalendarRegisters
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotMulFormReg

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (MulRegInput)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

private theorem branch (sim : JumpTransport) (p : Horizon r k t)
    (pin : Slice image i raw)
    (enc : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s raw)
    (len : siteLength i = raw.length := by rfl)
    (none : liveOut i = 0 := by decide) : ExecutesSite r t i :=
  execute (form := @jumpForm) sim p pin (fun s _ ip _ => ⟨enc s ip, noFlags none⟩) len

private theorem set (sim : CondStep) (p : Horizon r k t)
    (pin : Slice image i raw) (cc : BitVec 4)
    (enc : CondCode cc raw) (reads : KnownCondition (knownAt (pcAt i)) cc)
    (len : siteLength i = raw.length := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := sim (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc enc (by rw [h.ip]; exact reads) (bootPin r) (p.cov.mono h.lt)
    h.before.user h.user h.event h.before.clear h.before.mapped h.ready h.before.agree
    h.code h.step
  exact SiteOutput.ofAfter out (fun _ on => by rw [h.ip]; exact Enough.bit mask on)

private theorem multiply (sim : MulRegStep) (p : Horizon r k t)
    (pin : Slice image i raw) (enc : ∀ s : Slot.CPU, ∃ E, MulRegInput s raw E)
    (len : siteLength i = raw.length := by rfl)
    (none : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  obtain ⟨_,form⟩ := enc s
  have out := sim (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) form (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear h.before.mapped h.ready
    h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noFlags none)

theorem control (jump : JumpTransport) (test : CondStep) (p : Horizon r k t) : Control r t :=
  ⟨branch jump p (i := 0x1005) (raw := [0x0F, 0x84, 0x13, 0x02, 0x00, 0x00])
      (Ops.pinned1005 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc32 4 0x213
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x100e) (raw := [0x0F, 0x84, 0x0A, 0x02, 0x00, 0x00])
      (Ops.pinned100e (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc32 4 0x20a
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x1027) (raw := [0x0F, 0x87, 0xF1, 0x01, 0x00, 0x00])
      (Ops.pinned1027 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc32 7 0x1f1
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x1087) (raw := [0x74, 0x0C])
      (Ops.pinned1087 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 4 0xc
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x1091) (raw := [0x7F, 0x6D])
      (Ops.pinned1091 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 15 0x6d
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x1093) (raw := [0xEB, 0x7C])
      (Ops.pinned1093 (σ := Slot.Mem) (by decide)) (fun _ ip => .jmp8 0x7c (by rw [ip]; decide)),
    set test p (i := 0x10ba) (raw := [0x41, 0x0F, 0x95, 0xC1])
      (Ops.pinned10ba (σ := Slot.Mem) (by decide)) 5 (.set8Rex 0x41 0xc1 (by decide) (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide),
    branch jump p (i := 0x10be) (raw := [0x74, 0x0F])
      (Ops.pinned10be (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 4 0xf
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x10cb) (raw := [0x7D, 0x33])
      (Ops.pinned10cb (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 13 0x33
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x10cd) (raw := [0xEB, 0x58])
      (Ops.pinned10cd (σ := Slot.Mem) (by decide)) (fun _ ip => .jmp8 0x58 (by rw [ip]; decide)),
    branch jump p (i := 0x10f1) (raw := [0x7C, 0x34])
      (Ops.pinned10f1 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 12 0x34
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x110c) (raw := [0xE9, 0x70, 0xFF, 0xFF, 0xFF])
      (Ops.pinned110c (σ := Slot.Mem) (by decide)) (fun _ ip => .jmp32 0xffffff70 (by rw [ip]; decide)),
    set test p (i := 0x1123) (raw := [0x41, 0x0F, 0x95, 0xC1])
      (Ops.pinned1123 (σ := Slot.Mem) (by decide)) 5 (.set8Rex 0x41 0xc1 (by decide) (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide),
    set test p (i := 0x1144) (raw := [0x41, 0x0F, 0x94, 0xC2])
      (Ops.pinned1144 (σ := Slot.Mem) (by decide)) 4 (.set8Rex 0x41 0xc2 (by decide) (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide),
    branch jump p (i := 0x1160) (raw := [0x74, 0x29])
      (Ops.pinned1160 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 4 0x29
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    set test p (i := 0x1165) (raw := [0x0F, 0x94, 0xC0])
      (Ops.pinned1165 (σ := Slot.Mem) (by decide)) 4 (.set8 0xc0 (by decide) (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide),
    set test p (i := 0x1171) (raw := [0x0F, 0x94, 0xC3])
      (Ops.pinned1171 (σ := Slot.Mem) (by decide)) 4 (.set8 0xc3 (by decide) (by decide))
      (by intro f hf; cases f <;> revert hf <;> decide),
    branch jump p (i := 0x1187) (raw := [0x7D, 0xD0])
      (Ops.pinned1187 (σ := Slot.Mem) (by decide)) (fun _ ip => .jcc8 13 0xd0
        (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)),
    branch jump p (i := 0x1189) (raw := [0xEB, 0x05])
      (Ops.pinned1189 (σ := Slot.Mem) (by decide)) (fun _ ip => .jmp8 0x5 (by rw [ip]; decide))⟩

theorem products (mul : MulRegStep) (p : Horizon r k t) : Product r t :=
  ⟨multiply mul p (i := 0x1034) (raw := [0x48, 0x0F, 0xAF, 0xC2])
      (Ops.pinned1034 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR64R64 0x48 (by decide) 0xc2 (by decide)⟩),
    multiply mul p (i := 0x104a) (raw := [0x45, 0x69, 0xC0, 0x93, 0x24, 0x00, 0x00])
      (Ops.pinned104a (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm32Rex 0x45 (by decide) 0xc0 (by decide) 0x2493⟩),
    multiply mul p (i := 0x1095) (raw := [0x4D, 0x69, 0xD0, 0x1F, 0x85, 0xEB, 0x51])
      (Ops.pinned1095 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR64R64Imm32 0x4d (by decide) 0xd0 (by decide) 0x51eb851f⟩),
    multiply mul p (i := 0x10a3) (raw := [0x45, 0x6B, 0xC9, 0x64])
      (Ops.pinned10a3 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm8Rex 0x45 (by decide) 0xc9 (by decide) 0x64⟩),
    multiply mul p (i := 0x10d3) (raw := [0x45, 0x69, 0xD2, 0x90, 0x01, 0x00, 0x00])
      (Ops.pinned10d3 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm32Rex 0x45 (by decide) 0xd2 (by decide) 0x190⟩),
    multiply mul p (i := 0x1111) (raw := [0x4D, 0x69, 0xC8, 0x1F, 0x85, 0xEB, 0x51])
      (Ops.pinned1111 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR64R64Imm32 0x4d (by decide) 0xc8 (by decide) 0x51eb851f⟩),
    multiply mul p (i := 0x111c) (raw := [0x45, 0x6B, 0xC9, 0x64])
      (Ops.pinned111c (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm8Rex 0x45 (by decide) 0xc9 (by decide) 0x64⟩),
    multiply mul p (i := 0x112f) (raw := [0x4D, 0x69, 0xC0, 0x1F, 0x85, 0xEB, 0x51])
      (Ops.pinned112f (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR64R64Imm32 0x4d (by decide) 0xc0 (by decide) 0x51eb851f⟩),
    multiply mul p (i := 0x113a) (raw := [0x45, 0x69, 0xC0, 0x90, 0x01, 0x00, 0x00])
      (Ops.pinned113a (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm32Rex 0x45 (by decide) 0xc0 (by decide) 0x190⟩),
    multiply mul p (i := 0x11b0) (raw := [0x48, 0xF7, 0xE2])
      (Ops.pinned11b0 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.mulR64 0x48 0xe2 (by decide) (by decide) (by decide)⟩),
    multiply mul p (i := 0x11cb) (raw := [0x48, 0xF7, 0xE2])
      (Ops.pinned11cb (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.mulR64 0x48 0xe2 (by decide) (by decide) (by decide)⟩),
    multiply mul p (i := 0x11e6) (raw := [0x48, 0xF7, 0xE2])
      (Ops.pinned11e6 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.mulR64 0x48 0xe2 (by decide) (by decide) (by decide)⟩),
    multiply mul p (i := 0x11fd) (raw := [0x48, 0xF7, 0xE2])
      (Ops.pinned11fd (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.mulR64 0x48 0xe2 (by decide) (by decide) (by decide)⟩),
    multiply mul p (i := 0x1203) (raw := [0x6B, 0xC2, 0x3C])
      (Ops.pinned1203 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm8 0xc2 (by decide) 0x3c⟩),
    multiply mul p (i := 0x1206) (raw := [0x6B, 0xD7, 0x3C])
      (Ops.pinned1206 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,.imulR32R32Imm8 0xd7 (by decide) 0x3c⟩)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
