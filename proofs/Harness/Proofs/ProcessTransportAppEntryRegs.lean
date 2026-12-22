import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem preservedMask {pc : BitVec 64} (ip : pc = pcAt i)
    (mask : Enough (needed (pcAt i)) (liveOut i)) :
    ∀ n, (liveOut i).getLsbD n = true → knownAt pc n = true := by
  rw [ip]
  exact fun _ h => mask.bit h

theorem statusMask {known : Nat → Bool}
    (mask : Enough 193 (liveOut i)) (cf : known 0 = true)
    (zf : known 6 = true) (sf : known 7 = true) :
    ∀ n, (liveOut i).getLsbD n = true → known n = true :=
  ((FlagSet.cfZf cf zf).union (FlagSet.sf sf)).project mask

private theorem moveSite (step : RegMove.Transport) (p : Horizon r k t)
    (pin : Slice image i raw) (form : RegMove.Bytes raw)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step form (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (preservedMask h.ip mask)

private theorem arithmeticSite (step : RegAluSteps) (p : Horizon r k t)
    (pin : Slice image i raw) (form : RegAlu raw false)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 193 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) form
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (statusMask (known := regAluFlags false (knownAt s.RIP)) mask rfl rfl rfl)

private theorem logicSite (step : RegLogicSteps) (p : Horizon r k t)
    (pin : Slice image i raw)
    (form : ∀ s : Slot.CPU, RegLogicEncoding (knownAt s.RIP) s raw (logicKnown (knownAt s.RIP)))
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 193 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (form s)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (statusMask (known := logicKnown (knownAt s.RIP)) mask rfl rfl rfl)

private theorem shiftSite (step : RegLogicSteps) (p : Horizon r k t)
    (pin : Slice image i raw) (size : siteLength i = raw.length := by rfl)
    (encoding : raw = [0x48, 0xc1, 0xe0, 4] := by rfl)
    (mask : Enough 193 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := (h.bytes pin size).trans encoding
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.shl_r64_imm8 0x48 0xe0 4 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (statusMask (known := shiftKnown (knownAt s.RIP) 4) mask rfl rfl rfl)

theorem at12d7 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x12d7 :=
  moveSite step p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned12d7 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

theorem at12df (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x12df :=
  moveSite step p (raw := [0x48, 0x89, 0xC1])
    (Ops.pinned12df (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xc1 (by decide) (by decide))

theorem at12e2 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x12e2 :=
  logicSite step p (raw := [0x31, 0xC0])
    (Ops.pinned12e2 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xc0 (by decide))

theorem at12ed (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x12ed :=
  logicSite step p (raw := [0x48, 0x85, 0xC9])
    (Ops.pinned12ed (σ := Slot.Mem) (by decide))
    (fun _ => .test_r64_r64 0x48 0xc9 (by decide) (by decide))

theorem at12f2 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x12f2 :=
  moveSite step p (raw := [0x48, 0xBA, 0xFF, 0x4F, 0x71, 0x0F, 0xE4, 0xFF, 0xFF, 0xFF])
    (Ops.pinned12f2 (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xba (by decide) (by decide) 0xffffffe40f714fff)

theorem at12fc (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x12fc :=
  arithmeticSite step p (raw := [0x48, 0x39, 0xD1])
    (Ops.pinned12fc (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xd1 (by decide) (by decide))

theorem at130a (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x130a :=
  moveSite step p (raw := [0x48, 0xB8, 0x00, 0xB0, 0x8E, 0xF0, 0x1B, 0x00, 0x00, 0x00])
    (Ops.pinned130a (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xb8 (by decide) (by decide) 0x1bf08eb000)

theorem at1314 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1314 :=
  arithmeticSite step p (raw := [0x48, 0x01, 0xC1])
    (Ops.pinned1314 (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x48 0xc1 (by decide) (by decide))

theorem at131e (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x131e :=
  moveSite step p (raw := [0xB8, 0x01, 0x00, 0x00, 0x00])
    (Ops.pinned131e (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xb8 (by decide) 0x1)

theorem at1326 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1326 :=
  moveSite step p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned1326 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

theorem at1332 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1332 :=
  arithmeticSite step p (raw := [0x48, 0x83, 0xEC, 0x18])
    (Ops.pinned1332 (σ := Slot.Mem) (by decide))
    (.sub_r64_imm8 0x48 0xec 0x18 (by decide) (by decide) (by decide))

theorem at1336 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1336 :=
  moveSite step p (raw := [0x49, 0x89, 0xFE])
    (Ops.pinned1336 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xfe (by decide) (by decide))

theorem at133e (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x133e :=
  logicSite step p (raw := [0x31, 0xDB])
    (Ops.pinned133e (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xdb (by decide))

theorem at134d (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x134d :=
  moveSite step p (raw := [0x49, 0x89, 0xC7])
    (Ops.pinned134d (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xc7 (by decide) (by decide))

theorem at1350 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1350 :=
  logicSite step p (raw := [0x48, 0x85, 0xC0])
    (Ops.pinned1350 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))

theorem at1359 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1359 :=
  logicSite step p (raw := [0x31, 0xDB])
    (Ops.pinned1359 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xdb (by decide))

theorem at135b (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x135b :=
  logicSite step p (raw := [0x31, 0xFF])
    (Ops.pinned135b (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xff (by decide))

theorem at1362 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1362 :=
  logicSite step p (raw := [0x48, 0x85, 0xC0])
    (Ops.pinned1362 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))

theorem at136b (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x136b :=
  moveSite step p (raw := [0x48, 0xB8, 0xC0, 0x11, 0xCD, 0x03, 0xF9, 0xFF, 0xFF, 0xFF])
    (Ops.pinned136b (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xb8 (by decide) (by decide) 0xfffffff903cd11c0)

theorem at1375 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1375 :=
  arithmeticSite step p (raw := [0x49, 0x39, 0xC7])
    (Ops.pinned1375 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x49 0xc7 (by decide) (by decide))

theorem at1385 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1385 :=
  logicSite step p (raw := [0x48, 0x85, 0xC0])
    (Ops.pinned1385 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))

theorem at138a (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x138a :=
  arithmeticSite step p (raw := [0x49, 0x39, 0xC7])
    (Ops.pinned138a (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x49 0xc7 (by decide) (by decide))

theorem at1394 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1394 :=
  moveSite step p (raw := [0x48, 0xB8, 0x3F, 0x42, 0x0F, 0x00, 0x00, 0x00, 0x00, 0x00])
    (Ops.pinned1394 (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xb8 (by decide) (by decide) 0xf423f)

theorem at139e (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x139e := by
  intro j s u bytes h
  have pin : Slice image 0x139e [0x48, 0xF7, 0xD0] :=
    Ops.pinned139e (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.not_r64 0x48 0xd0 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at13af (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x13af :=
  moveSite step p (raw := [0x48, 0xB8, 0x00, 0xAC, 0x23, 0xFC, 0x06, 0x00, 0x00, 0x00])
    (Ops.pinned13af (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xb8 (by decide) (by decide) 0x6fc23ac00)

theorem at13b9 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x13b9 :=
  arithmeticSite step p (raw := [0x49, 0x01, 0xC7])
    (Ops.pinned13b9 (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x49 0xc7 (by decide) (by decide))

theorem at13c3 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x13c3 :=
  moveSite step p (raw := [0x48, 0x8D, 0x3D, 0x66, 0xED, 0x05, 0x00])
    (Ops.pinned13c3 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 7 (.rip 0x5ed66) (by decide) (by decide) (by decide))

theorem at13ca (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x13ca :=
  moveSite step p (raw := [0xBE, 0x00, 0x00, 0x10, 0x00])
    (Ops.pinned13ca (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xbe (by decide) 0x100000)

theorem at13fd (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x13fd :=
  logicSite step p (raw := [0x85, 0xC0])
    (Ops.pinned13fd (σ := Slot.Mem) (by decide))
    (fun _ => .test_r32_r32 0xc0 (by decide))

theorem at1405 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1405 :=
  moveSite step p (raw := [0x48, 0x8D, 0x3D, 0xB4, 0xEE, 0x15, 0x00])
    (Ops.pinned1405 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 7 (.rip 0x15eeb4) (by decide) (by decide) (by decide))

theorem at140c (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x140c :=
  logicSite step p (raw := [0x31, 0xDB])
    (Ops.pinned140c (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xdb (by decide))

theorem at140e (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x140e :=
  logicSite step p (raw := [0x31, 0xF6])
    (Ops.pinned140e (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xf6 (by decide))

theorem at1410 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1410 :=
  logicSite step p (raw := [0x31, 0xD2])
    (Ops.pinned1410 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xd2 (by decide))

theorem at1412 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1412 :=
  logicSite step p (raw := [0x31, 0xC9])
    (Ops.pinned1412 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xc9 (by decide))

theorem at1419 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1419 :=
  logicSite step p (raw := [0x85, 0xC0])
    (Ops.pinned1419 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r32_r32 0xc0 (by decide))

theorem at1421 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1421 :=
  moveSite step p (raw := [0x41, 0xB4, 0x01])
    (Ops.pinned1421 (σ := Slot.Mem) (by decide))
    (.mov_r8_imm8_rex 0x41 (by decide) 0xb4 (by decide) 0x1)

theorem at1424 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1424 :=
  logicSite step p (raw := [0x31, 0xC0])
    (Ops.pinned1424 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xc0 (by decide))

theorem at1426 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1426 :=
  moveSite step p (raw := [0x4C, 0x8D, 0x2D, 0xE3, 0xCB, 0x02, 0x00])
    (Ops.pinned1426 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x4c (by decide) 5 (.rip 0x2cbe3) (by decide) (by decide) (by decide))

theorem at142d (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x142d :=
  moveSite step p (raw := [0x4C, 0x8D, 0x3D, 0x5C, 0xEF, 0x15, 0x00])
    (Ops.pinned142d (σ := Slot.Mem) (by decide))
    (.lea_r64 0x4c (by decide) 7 (.rip 0x15ef5c) (by decide) (by decide) (by decide))

theorem at1434 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1434 :=
  shiftSite step p (raw := [0x48, 0xC1, 0xE0, 0x04])
    (Ops.pinned1434 (σ := Slot.Mem) (by decide))

theorem at1441 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1441 :=
  moveSite step p (raw := [0x4C, 0x89, 0xFF])
    (Ops.pinned1441 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xff (by decide) (by decide))

theorem at1449 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1449 :=
  logicSite step p (raw := [0x85, 0xC0])
    (Ops.pinned1449 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r32_r32 0xc0 (by decide))

theorem at1451 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1451 :=
  moveSite step p (raw := [0xB8, 0x01, 0x00, 0x00, 0x00])
    (Ops.pinned1451 (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xb8 (by decide) 0x1)

theorem at1456 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1456 :=
  logicSite step p (raw := [0x31, 0xDB])
    (Ops.pinned1456 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xdb (by decide))

theorem at1458 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1458 :=
  logicSite step p (raw := [0x41, 0xF6, 0xC4, 0x01])
    (Ops.pinned1458 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r8_imm8 0x41 0xc4 0x1 (by decide) (by decide) (by decide))

theorem at145c (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x145c :=
  moveSite step p (raw := [0x41, 0xBC, 0x00, 0x00, 0x00, 0x00])
    (Ops.pinned145c (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32_rex 0x41 0xbc (by decide) (by decide) 0x0)

theorem at1464 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1464 :=
  moveSite step p (raw := [0x4C, 0x8D, 0x3D, 0x55, 0xEE, 0x15, 0x00])
    (Ops.pinned1464 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x4c (by decide) 7 (.rip 0x15ee55) (by decide) (by decide) (by decide))

theorem at146b (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x146b :=
  moveSite step p (raw := [0x48, 0xB8, 0x04, 0x03, 0x00, 0x00, 0x04, 0x03, 0x00, 0x00])
    (Ops.pinned146b (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xb8 (by decide) (by decide) 0x30400000304)

theorem at147c (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x147c :=
  moveSite step p (raw := [0x4C, 0x89, 0xFF])
    (Ops.pinned147c (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xff (by decide) (by decide))

theorem at147f (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x147f :=
  moveSite step p (raw := [0xBE, 0x02, 0x00, 0x00, 0x00])
    (Ops.pinned147f (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xbe (by decide) 0x2)

theorem at1489 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1489 :=
  moveSite step p (raw := [0x48, 0x8D, 0x35, 0x00, 0xEF, 0x15, 0x00])
    (Ops.pinned1489 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 6 (.rip 0x15ef00) (by decide) (by decide) (by decide))

theorem at1490 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1490 :=
  moveSite step p (raw := [0x4C, 0x89, 0xFF])
    (Ops.pinned1490 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xff (by decide) (by decide))

theorem at1493 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1493 :=
  logicSite step p (raw := [0x31, 0xD2])
    (Ops.pinned1493 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xd2 (by decide))

theorem at149a (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x149a :=
  moveSite step p (raw := [0x48, 0x8D, 0x35, 0x74, 0x01, 0x00, 0x00])
    (Ops.pinned149a (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 6 (.rip 0x174) (by decide) (by decide) (by decide))

theorem at14a1 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14a1 :=
  moveSite step p (raw := [0x4C, 0x89, 0xFF])
    (Ops.pinned14a1 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xff (by decide) (by decide))

theorem at14a4 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x14a4 :=
  logicSite step p (raw := [0x31, 0xD2])
    (Ops.pinned14a4 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xd2 (by decide))

theorem at14ab (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14ab :=
  moveSite step p (raw := [0x48, 0x8D, 0x35, 0x7E, 0xCB, 0x02, 0x00])
    (Ops.pinned14ab (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 6 (.rip 0x2cb7e) (by decide) (by decide) (by decide))

theorem at14b2 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14b2 :=
  moveSite step p (raw := [0x4C, 0x89, 0xFF])
    (Ops.pinned14b2 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xff (by decide) (by decide))

theorem at14ba (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x14ba :=
  logicSite step p (raw := [0x85, 0xC0])
    (Ops.pinned14ba (σ := Slot.Mem) (by decide))
    (fun _ => .test_r32_r32 0xc0 (by decide))

theorem at14c2 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14c2 :=
  moveSite step p (raw := [0x48, 0x8D, 0x3D, 0x67, 0xEC, 0x15, 0x00])
    (Ops.pinned14c2 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 7 (.rip 0x15ec67) (by decide) (by decide) (by decide))

theorem at14c9 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14c9 :=
  moveSite step p (raw := [0x48, 0x8D, 0x35, 0xF0, 0xED, 0x15, 0x00])
    (Ops.pinned14c9 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 6 (.rip 0x15edf0) (by decide) (by decide) (by decide))

theorem at14d5 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x14d5 :=
  logicSite step p (raw := [0x85, 0xC0])
    (Ops.pinned14d5 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r32_r32 0xc0 (by decide))

theorem at14dd (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14dd :=
  moveSite step p (raw := [0x48, 0x8D, 0x3D, 0x4C, 0xEC, 0x15, 0x00])
    (Ops.pinned14dd (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 7 (.rip 0x15ec4c) (by decide) (by decide) (by decide))

theorem at14e4 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14e4 :=
  moveSite step p (raw := [0x48, 0x8D, 0x35, 0x6B, 0x5C, 0x02, 0x00])
    (Ops.pinned14e4 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 6 (.rip 0x25c6b) (by decide) (by decide) (by decide))

theorem at14f0 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x14f0 :=
  logicSite step p (raw := [0x85, 0xC0])
    (Ops.pinned14f0 (σ := Slot.Mem) (by decide))
    (fun _ => .test_r32_r32 0xc0 (by decide))

theorem at14f8 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14f8 :=
  moveSite step p (raw := [0x48, 0x8D, 0x3D, 0x31, 0xEC, 0x15, 0x00])
    (Ops.pinned14f8 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 7 (.rip 0x15ec31) (by decide) (by decide) (by decide))

theorem at14ff (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x14ff :=
  moveSite step p (raw := [0x48, 0x8D, 0x15, 0x2A, 0x01, 0x00, 0x00])
    (Ops.pinned14ff (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 2 (.rip 0x12a) (by decide) (by decide) (by decide))

theorem at1506 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1506 :=
  moveSite step p (raw := [0x48, 0x8D, 0x0D, 0x78, 0x01, 0x00, 0x00])
    (Ops.pinned1506 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 1 (.rip 0x178) (by decide) (by decide) (by decide))

theorem at150d (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x150d :=
  logicSite step p (raw := [0x31, 0xDB])
    (Ops.pinned150d (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xdb (by decide))

theorem at150f (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x150f :=
  logicSite step p (raw := [0x31, 0xF6])
    (Ops.pinned150f (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32 0xf6 (by decide))

theorem at1511 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1511 :=
  logicSite step p (raw := [0x45, 0x31, 0xC0])
    (Ops.pinned1511 (σ := Slot.Mem) (by decide))
    (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
