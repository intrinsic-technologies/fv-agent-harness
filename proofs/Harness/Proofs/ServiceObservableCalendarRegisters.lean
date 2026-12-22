import Harness.Proofs.ServiceObservableCalendarDispatch
import Harness.Proofs.ServiceElfOpsPlatform
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem execute
    {form : ∀ {home : Window.Home} {live : Window.Present}, Bindings → Bindings →
      (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}
    (sim : SlotTransportFor form) (p : Horizon r k t) (pin : Slice image i raw)
    (ok : ∀ (s : Slot.CPU) (phys : Bindings), s.RIP = pcAt i →
      (siteAccess i).Mapped s i raw.length →
      form JobChannel.Broker.Linked.Binary.Slot3.profile phys (knownAt (pcAt i)) s raw
        (liveOut i).getLsbD)
    (len : siteLength i = raw.length := by rfl) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  exact sim JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals r.initial j
    0 Slot.home Slot.pages r.boot s u raw (knownAt s.RIP) (liveOut i).getLsbD
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear h.before.root
    h.before.mapped h.ready h.before.agree (by rw [h.ip]; exact ok s _ h.ip h.operand) h.code
    h.step h.after

theorem noFlags {next : Nat → Bool} (none : liveOut i = 0) :
    ∀ bit, (liveOut i).getLsbD bit = true → next bit = true := by
  intro bit h
  rw [none] at h
  change (0#64).getLsbD bit = true at h
  rw [BitVec.getLsbD_zero] at h
  contradiction

private theorem transfer (m : BitVec 64) (out : Nat → Bool)
    (bits : ∀ bit : Fin 64, m.getLsbD bit.val = true → out bit.val = true) :
    ∀ bit, m.getLsbD bit = true → out bit = true := by
  intro bit on
  by_cases lt : bit < 64
  · exact bits ⟨bit,lt⟩ on
  rw [BitVec.getLsbD_of_ge _ _ (by omega)] at on
  contradiction

private theorem mov (sim : RegMove.SubsetReplay) (p : Horizon r k t)
    (pin : Slice image i raw) (enc : RegMove.Bytes raw)
    (len : siteLength i = raw.length := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i :=
  execute (form := @RegMove.subsetForm) sim p pin
    (fun _ _ _ _ => ⟨enc, fun _ on => Enough.bit mask on⟩) len

private theorem arith {cf : Bool} (sim : RegAluTransport) (p : Horizon r k t)
    (pin : Slice image i raw) (enc : RegAlu raw cf)
    (len : siteLength i = raw.length := by rfl)
    (mask : ∀ b : Fin 64, (liveOut i).getLsbD b.val = true →
      regAluFlags cf (knownAt (pcAt i)) b.val = true := by decide +kernel) :
    ExecutesSite r t i :=
  execute (form := @regAluForm) sim p pin
    (fun _ _ _ _ => ⟨cf,enc,fun b on => transfer _ _ mask b on.2⟩) len

private theorem logic (sim : RegLogicTransport) (p : Horizon r k t)
    (pin : Slice image i raw)
    (enc : ∀ s : Slot.CPU, ∃ out, RegLogicEncoding (knownAt (pcAt i)) s raw out ∧
      ∀ b, (liveOut i).getLsbD b = true → out b = true)
    (len : siteLength i = raw.length := by rfl) : ExecutesSite r t i :=
  execute (form := @regLogicForm) sim p pin (fun s _ _ _ => enc s) len

theorem moves (sim : RegMove.SubsetReplay) (p : Horizon r k t) : Move r t :=
  ⟨mov sim p (i := 0x1017) (raw := [0x48, 0x89, 0xCA])
      (Ops.pinned1017 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xca (by decide) (by decide)),
    mov sim p (i := 0x102d) (raw := [0x89, 0xCA])
      (Ops.pinned102d (σ := Slot.Mem) (by decide)) (.mov_r32_r32 0xca (by decide)),
    mov sim p (i := 0x102f) (raw := [0xB8, 0x07, 0x45, 0x2E, 0xC2])
      (Ops.pinned102f (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xb8 (by decide) 0xc22e4507),
    mov sim p (i := 0x103c) (raw := [0x8D, 0x50, 0x04])
      (Ops.pinned103c (σ := Slot.Mem) (by decide)) (.lea_r32 2 (.base 0 (.d8 0x4)) (by decide) (by decide) (by decide)),
    mov sim p (i := 0x103f) (raw := [0xBF, 0xFF, 0xFF, 0x00, 0x00])
      (Ops.pinned103f (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xbf (by decide) 0xffff),
    mov sim p (i := 0x1044) (raw := [0x41, 0x89, 0xD0])
      (Ops.pinned1044 (σ := Slot.Mem) (by decide)) (.mov_r32_r32_rex 0x41 0xd0 (by decide) (by decide)),
    mov sim p (i := 0x1062) (raw := [0x44, 0x8D, 0x04, 0xD5, 0x00, 0x00, 0x00, 0x00])
      (Ops.pinned1062 (σ := Slot.Mem) (by decide)) (.lea_r32_rex 0x44 (by decide) 0 (.abs (some 2) 3 0x0) (by decide) (by decide) (by decide)),
    mov sim p (i := 0x1077) (raw := [0xBA, 0xB2, 0x07, 0x00, 0x00])
      (Ops.pinned1077 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xba (by decide) 0x7b2),
    mov sim p (i := 0x107c) (raw := [0xBF, 0x4E, 0xF8, 0xFF, 0xFF])
      (Ops.pinned107c (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xbf (by decide) 0xfffff84e),
    mov sim p (i := 0x1081) (raw := [0x41, 0x89, 0xD0])
      (Ops.pinned1081 (σ := Slot.Mem) (by decide)) (.mov_r32_r32_rex 0x41 0xd0 (by decide) (by decide)),
    mov sim p (i := 0x109c) (raw := [0x4D, 0x89, 0xD1])
      (Ops.pinned109c (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4d 0xd1 (by decide) (by decide)),
    mov sim p (i := 0x10a7) (raw := [0x41, 0xBB, 0xB2, 0x07, 0x00, 0x00])
      (Ops.pinned10a7 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32_rex 0x41 0xbb (by decide) (by decide) 0x7b2),
    mov sim p (i := 0x10c0) (raw := [0x41, 0xBA, 0xFF, 0xFF, 0xFF, 0xFF])
      (Ops.pinned10c0 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32_rex 0x41 0xba (by decide) (by decide) 0xffffffff),
    mov sim p (i := 0x10e1) (raw := [0x41, 0xBB, 0x00, 0x00, 0x00, 0x00])
      (Ops.pinned10e1 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32_rex 0x41 0xbb (by decide) (by decide) 0x0),
    mov sim p (i := 0x10f7) (raw := [0x41, 0xBA, 0x00, 0x00, 0x00, 0x00])
      (Ops.pinned10f7 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32_rex 0x41 0xba (by decide) (by decide) 0x0),
    mov sim p (i := 0x1128) (raw := [0x48, 0x89, 0xE5])
      (Ops.pinned1128 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)),
    mov sim p (i := 0x114b) (raw := [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF])
      (Ops.pinned114b (σ := Slot.Mem) (by decide)) (.mov_r64_imm32 0x48 0xc7 (by decide) (by decide) (by decide) 0xffffffff),
    mov sim p (i := 0x1152) (raw := [0x4C, 0x8D, 0x0D, 0x8D, 0x67, 0x02, 0x00])
      (Ops.pinned1152 (σ := Slot.Mem) (by decide)) (.lea_r64 0x4c (by decide) 1 (.rip 0x2678d) (by decide) (by decide) (by decide)),
    mov sim p (i := 0x1159) (raw := [0x41, 0x89, 0xC0])
      (Ops.pinned1159 (σ := Slot.Mem) (by decide)) (.mov_r32_r32_rex 0x41 0xc0 (by decide) (by decide)),
    mov sim p (i := 0x1179) (raw := [0x0F, 0xB6, 0xDB])
      (Ops.pinned1179 (σ := Slot.Mem) (by decide)) (.movzx_r32_r8 0xdb (by decide) (by decide)),
    mov sim p (i := 0x1182) (raw := [0x44, 0x89, 0xC0])
      (Ops.pinned1182 (σ := Slot.Mem) (by decide)) (.mov_r32_r32_rex 0x44 0xc0 (by decide) (by decide)),
    mov sim p (i := 0x118b) (raw := [0xBF, 0x0C, 0x00, 0x00, 0x00])
      (Ops.pinned118b (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xbf (by decide) 0xc),
    mov sim p (i := 0x119f) (raw := [0x48, 0x89, 0xC8])
      (Ops.pinned119f (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xc8 (by decide) (by decide)),
    mov sim p (i := 0x11a6) (raw := [0x48, 0xBA, 0x81, 0x6F, 0x5E, 0x4D, 0x3C, 0x2B, 0x1A, 0x09])
      (Ops.pinned11a6 (σ := Slot.Mem) (by decide)) (.mov_r64_imm64 0x48 0xba (by decide) (by decide) 0x91a2b3c4d5e6f81),
    mov sim p (i := 0x11b3) (raw := [0x48, 0x89, 0xD7])
      (Ops.pinned11b3 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xd7 (by decide) (by decide)),
    mov sim p (i := 0x11be) (raw := [0x48, 0xBA, 0xAB, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0x0A])
      (Ops.pinned11be (σ := Slot.Mem) (by decide)) (.mov_r64_imm64 0x48 0xba (by decide) (by decide) 0xaaaaaaaaaaaaaab),
    mov sim p (i := 0x11c8) (raw := [0x48, 0x89, 0xF8])
      (Ops.pinned11c8 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xf8 (by decide) (by decide)),
    mov sim p (i := 0x11d1) (raw := [0x8D, 0x04, 0x52])
      (Ops.pinned11d1 (σ := Slot.Mem) (by decide)) (.lea_r32 0 (.sib 2 (some 2) 1 .none) (by decide) (by decide) (by decide)),
    mov sim p (i := 0x11d9) (raw := [0x48, 0xBA, 0x89, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88])
      (Ops.pinned11d9 (σ := Slot.Mem) (by decide)) (.mov_r64_imm64 0x48 0xba (by decide) (by decide) 0x8888888888888889),
    mov sim p (i := 0x11e3) (raw := [0x48, 0x89, 0xC8])
      (Ops.pinned11e3 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xc8 (by decide) (by decide)),
    mov sim p (i := 0x11e9) (raw := [0x48, 0x89, 0xD7])
      (Ops.pinned11e9 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xd7 (by decide) (by decide)),
    mov sim p (i := 0x11f0) (raw := [0x48, 0xBA, 0x89, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x08])
      (Ops.pinned11f0 (σ := Slot.Mem) (by decide)) (.mov_r64_imm64 0x48 0xba (by decide) (by decide) 0x888888888888889),
    mov sim p (i := 0x11fa) (raw := [0x48, 0x89, 0xF8])
      (Ops.pinned11fa (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xf8 (by decide) (by decide)),
    mov sim p (i := 0x1219) (raw := [0x48, 0x89, 0xF0])
      (Ops.pinned1219 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xf0 (by decide) (by decide))⟩

theorem logical (sim : RegLogicTransport) (p : Horizon r k t) : Logical r t :=
  ⟨logic sim p (i := 0x1000) (raw := [0x31, 0xC0])
      (Ops.pinned1000 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.xor_r32_r32 0xc0 (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1002) (raw := [0x48, 0x85, 0xFF])
      (Ops.pinned1002 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.test_r64_r64 0x48 0xff (by decide) (by decide)),transfer _ _ (by decide +kernel)⟩),
    logic sim p (i := 0x100b) (raw := [0x48, 0x85, 0xF6])
      (Ops.pinned100b (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.test_r64_r64 0x48 0xf6 (by decide) (by decide)),transfer _ _ (by decide +kernel)⟩),
    logic sim p (i := 0x101a) (raw := [0x48, 0xC1, 0xEA, 0x08])
      (Ops.pinned101a (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x48 0xea 0x8 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x101e) (raw := [0x31, 0xC0])
      (Ops.pinned101e (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.xor_r32_r32 0xc0 (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1038) (raw := [0x48, 0xC1, 0xE8, 0x30])
      (Ops.pinned1038 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x48 0xe8 0x30 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1047) (raw := [0x41, 0x21, 0xF8])
      (Ops.pinned1047 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.and_r32_r32_rex 0x41 0xf8 (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1051) (raw := [0x41, 0xC1, 0xE8, 0x10])
      (Ops.pinned1051 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r32_imm8_rex 0x41 0xe8 0x10 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1058) (raw := [0x21, 0xFA])
      (Ops.pinned1058 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.and_r32_r32 0xfa (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x105a) (raw := [0xD1, 0xEA])
      (Ops.pinned105a (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r32_one 0xea (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x105f) (raw := [0xC1, 0xEA, 0x02])
      (Ops.pinned105f (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r32_imm8 0xea 0x2 (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1072) (raw := [0x21, 0xFA])
      (Ops.pinned1072 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.and_r32_r32 0xfa (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1084) (raw := [0xF6, 0xC2, 0x03])
      (Ops.pinned1084 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.test_r8_imm8_low 0xc2 0x3 (by decide) (by decide) (by decide)),transfer _ _ (by decide +kernel)⟩),
    logic sim p (i := 0x1089) (raw := [0x45, 0x31, 0xD2])
      (Ops.pinned1089 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.xor_r32_r32_rex 0x45 0xd2 (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x109f) (raw := [0x49, 0xC1, 0xE9, 0x25])
      (Ops.pinned109f (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x49 0xe9 0x25 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x10cf) (raw := [0x49, 0xC1, 0xEA, 0x27])
      (Ops.pinned10cf (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x49 0xea 0x27 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1118) (raw := [0x49, 0xC1, 0xE9, 0x25])
      (Ops.pinned1118 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x49 0xe9 0x25 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1136) (raw := [0x49, 0xC1, 0xE8, 0x27])
      (Ops.pinned1136 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x49 0xe8 0x27 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1148) (raw := [0x45, 0x08, 0xCA])
      (Ops.pinned1148 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.or_r8_r8_rex 0x45 0xca (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1162) (raw := [0xF6, 0xC2, 0x03])
      (Ops.pinned1162 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.test_r8_imm8_low 0xc2 0x3 (by decide) (by decide) (by decide)),transfer _ _ (by decide +kernel)⟩),
    logic sim p (i := 0x116e) (raw := [0x48, 0x85, 0xFF])
      (Ops.pinned116e (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.test_r64_r64 0x48 0xff (by decide) (by decide)),transfer _ _ (by decide +kernel)⟩),
    logic sim p (i := 0x1174) (raw := [0x44, 0x20, 0xD3])
      (Ops.pinned1174 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.and_r8_r8_rex 0x44 0xd3 (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1177) (raw := [0x20, 0xC3])
      (Ops.pinned1177 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.and_r8_r8 0xc3 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x11a2) (raw := [0x48, 0xC1, 0xE8, 0x04])
      (Ops.pinned11a2 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x48 0xe8 0x4 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x11ba) (raw := [0x48, 0xC1, 0xEF, 0x03])
      (Ops.pinned11ba (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x48 0xef 0x3 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x11ce) (raw := [0xC1, 0xE2, 0x03])
      (Ops.pinned11ce (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shl_r32_imm8 0xe2 0x3 (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x11ec) (raw := [0x48, 0xC1, 0xEF, 0x05])
      (Ops.pinned11ec (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_imm8 0x48 0xef 0x5 (by decide) (by decide) (by decide)),noFlags (by decide)⟩),
    logic sim p (i := 0x1200) (raw := [0x48, 0xD1, 0xEA])
      (Ops.pinned1200 (σ := Slot.Mem) (by decide)) (fun _ => ⟨_,(.shr_r64_one 0x48 0xea (by decide) (by decide) (by decide)),noFlags (by decide)⟩)⟩

theorem arithmetic (sim : RegAluTransport) (p : Horizon r k t) : Arithmetic r t :=
  ⟨arith sim p (cf := false) (i := 0x1020) (raw := [0x48, 0x81, 0xFA, 0x56, 0x86, 0xF4, 0x00])
      (Ops.pinned1020 (σ := Slot.Mem) (by decide)) (.cmp_r64_imm32 0x48 0xfa 0xf48656 (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x1055) (raw := [0x44, 0x29, 0xC2])
      (Ops.pinned1055 (σ := Slot.Mem) (by decide)) (.sub_r32_r32_rex 0x44 0xc2 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x105c) (raw := [0x44, 0x01, 0xC2])
      (Ops.pinned105c (σ := Slot.Mem) (by decide)) (.add_r32_r32_rex 0x44 0xc2 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x106a) (raw := [0x44, 0x29, 0xC2])
      (Ops.pinned106a (σ := Slot.Mem) (by decide)) (.sub_r32_r32_rex 0x44 0xc2 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x106d) (raw := [0x01, 0xC2])
      (Ops.pinned106d (σ := Slot.Mem) (by decide)) (.add_r32_r32 0xc2 (by decide)),
    arith sim p (cf := false) (i := 0x106f) (raw := [0x83, 0xC2, 0x04])
      (Ops.pinned106f (σ := Slot.Mem) (by decide)) (.add_r32_imm8 0xc2 0x4 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x108c) (raw := [0x3D, 0x6C, 0x01, 0x00, 0x00])
      (Ops.pinned108c (σ := Slot.Mem) (by decide)) (.cmp_eax_imm32 0x16c),
    arith sim p (cf := false) (i := 0x10ad) (raw := [0x45, 0x29, 0xCB])
      (Ops.pinned10ad (σ := Slot.Mem) (by decide)) (.sub_r32_r32_rex 0x45 0xcb (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x10b0) (raw := [0x41, 0x01, 0xD3])
      (Ops.pinned10b0 (σ := Slot.Mem) (by decide)) (.add_r32_r32_rex 0x41 0xd3 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x10b3) (raw := [0x41, 0x81, 0xFB, 0xB2, 0x07, 0x00, 0x00])
      (Ops.pinned10b3 (σ := Slot.Mem) (by decide)) (.cmp_r32_imm32_rex 0x41 0xfb 0x7b2 (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x10c6) (raw := [0x3D, 0x6E, 0x01, 0x00, 0x00])
      (Ops.pinned10c6 (σ := Slot.Mem) (by decide)) (.cmp_eax_imm32 0x16e),
    arith sim p (cf := false) (i := 0x10da) (raw := [0x41, 0x01, 0xFA])
      (Ops.pinned10da (σ := Slot.Mem) (by decide)) (.add_r32_r32_rex 0x41 0xfa (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x10dd) (raw := [0x41, 0x83, 0xFA, 0x01])
      (Ops.pinned10dd (σ := Slot.Mem) (by decide)) (.cmp_r32_imm8_rex 0x41 0xfa 0x1 (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x10ee) (raw := [0x44, 0x39, 0xD8])
      (Ops.pinned10ee (σ := Slot.Mem) (by decide)) (.cmp_r32_r32_rex 0x44 0xd8 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x10f3) (raw := [0x41, 0x83, 0xFA, 0x01])
      (Ops.pinned10f3 (σ := Slot.Mem) (by decide)) (.cmp_r32_imm8_rex 0x41 0xfa 0x1 (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x1100) (raw := [0x44, 0x01, 0xD0])
      (Ops.pinned1100 (σ := Slot.Mem) (by decide)) (.add_r32_r32_rex 0x44 0xd0 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x1103) (raw := [0x05, 0x93, 0xFE, 0xFF, 0xFF])
      (Ops.pinned1103 (σ := Slot.Mem) (by decide)) (.add_eax_imm32 0xfffffe93),
    arith sim p (cf := true) (i := 0x1108) (raw := [0xFF, 0xC2])
      (Ops.pinned1108 (σ := Slot.Mem) (by decide)) (.inc_r32 0xc2 (by decide) (by decide)),
    arith sim p (cf := true) (i := 0x110a) (raw := [0xFF, 0xCF])
      (Ops.pinned110a (σ := Slot.Mem) (by decide)) (.dec_r32 0xcf (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x1120) (raw := [0x44, 0x39, 0xCA])
      (Ops.pinned1120 (σ := Slot.Mem) (by decide)) (.cmp_r32_r32_rex 0x44 0xca (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x1141) (raw := [0x44, 0x01, 0xC7])
      (Ops.pinned1141 (σ := Slot.Mem) (by decide)) (.add_r32_r32_rex 0x44 0xc7 (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x115c) (raw := [0x48, 0x83, 0xFF, 0x0B])
      (Ops.pinned115c (σ := Slot.Mem) (by decide)) (.cmp_r64_imm8 0x48 0xff 0xb (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x117c) (raw := [0x44, 0x01, 0xDB])
      (Ops.pinned117c (σ := Slot.Mem) (by decide)) (.add_r32_r32_rex 0x44 0xdb (by decide) (by decide)),
    arith sim p (cf := true) (i := 0x117f) (raw := [0x48, 0xFF, 0xC7])
      (Ops.pinned117f (σ := Slot.Mem) (by decide)) (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x1185) (raw := [0x29, 0xD8])
      (Ops.pinned1185 (σ := Slot.Mem) (by decide)) (.sub_r32_r32 0xd8 (by decide)),
    arith sim p (cf := false) (i := 0x1190) (raw := [0x81, 0xC2, 0x94, 0xF8, 0xFF, 0xFF])
      (Ops.pinned1190 (σ := Slot.Mem) (by decide)) (.add_r32_imm32 0xc2 0xfffff894 (by decide) (by decide)),
    arith sim p (cf := true) (i := 0x119c) (raw := [0x41, 0xFF, 0xC0])
      (Ops.pinned119c (σ := Slot.Mem) (by decide)) (.inc_r32_rex 0x41 0xc0 (by decide) (by decide) (by decide)),
    arith sim p (cf := false) (i := 0x11d4) (raw := [0x29, 0xC7])
      (Ops.pinned11d4 (σ := Slot.Mem) (by decide)) (.sub_r32_r32 0xc7 (by decide)),
    arith sim p (cf := false) (i := 0x1209) (raw := [0x29, 0xC7])
      (Ops.pinned1209 (σ := Slot.Mem) (by decide)) (.sub_r32_r32 0xc7 (by decide)),
    arith sim p (cf := false) (i := 0x120e) (raw := [0x29, 0xD1])
      (Ops.pinned120e (σ := Slot.Mem) (by decide)) (.sub_r32_r32 0xd1 (by decide))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
