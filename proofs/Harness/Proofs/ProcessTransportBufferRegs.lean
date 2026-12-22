import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotCondSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem moveSite {i : Nat} {raw : List UInt8} (move : RegMove.Transport)
    (p : Horizon r k t) (pin : Slice image i raw) (form : RegMove.Bytes raw)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := move form (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  rw [h.ip]
  exact fun _ hit => mask.bit hit

private theorem arithmeticSite {i : Nat} {raw : List UInt8} {keep : Bool} (alu : RegAluSteps)
    (p : Horizon r k t) (pin : Slice image i raw) (form : RegAlu raw keep)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough (if keep then 64 else 65) (liveOut i) := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := alu (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) form (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have flags : FlagSet (if keep then 64 else 65) (regAluFlags keep (knownAt s.RIP)) := by
    cases keep
    · exact FlagSet.cfZf rfl rfl
    · exact FlagSet.zf rfl
  exact SiteOutput.ofAfter out (flags.project mask)

theorem at198 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x198 :=
  moveSite move p (raw := [0x4C, 0x8D, 0x48, 0x01])
    (Ops.pinned198 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x4c (by decide) 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem at19c (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x19c :=
  moveSite move p (raw := [0x49, 0x89, 0xC2])
    (Ops.pinned19c (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xc2 (by decide) (by decide))

theorem at19f (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x19f := by
  intro j s u bytes h
  have pin : Slice image 0x19f [0x49, 0xF7, 0xD2] :=
    Ops.pinned19f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.not_r64 0x49 0xd2 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1a2 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1a2 :=
  arithmeticSite alu p (raw := [0x4D, 0x01, 0xC2])
    (Ops.pinned1a2 (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x4d 0xc2 (by decide) (by decide))

theorem at1a5 (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1a5 := by
  intro j s u bytes h
  have pin : Slice image 0x1a5 [0x31, 0xC9] :=
    Ops.pinned1a5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xc9 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1a7 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1a7 :=
  arithmeticSite alu p (raw := [0x4D, 0x39, 0xC8])
    (Ops.pinned1a7 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x4d 0xc8 (by decide) (by decide))

theorem at1aa (condition : CondStep) (p : Horizon r k t) : ExecutesSite r t 0x1aa := by
  intro j s u bytes h
  have pin : Slice image 0x1aa [0x49, 0x0F, 0x47, 0xCA] :=
    Ops.pinned1aa (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 7 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := condition (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    7 (.cmov64 0x49 0xca (by decide) (by decide)) reads
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1ae (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1ae :=
  arithmeticSite alu p (raw := [0x48, 0x39, 0xD1])
    (Ops.pinned1ae (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xd1 (by decide) (by decide))

theorem at1ba (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1ba :=
  moveSite move p (raw := [0x48, 0x89, 0xCA])
    (Ops.pinned1ba (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xca (by decide) (by decide))

theorem at1bd (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1bd := by
  intro j s u bytes h
  have pin : Slice image 0x1bd [0x48, 0x85, 0xD2] :=
    Ops.pinned1bd (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xd2 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem at1c3 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1c3 :=
  moveSite move p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned1c3 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

theorem at1c9 (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1c9 := by
  intro j s u bytes h
  have pin : Slice image 0x1c9 [0x31, 0xC9] :=
    Ops.pinned1c9 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xc9 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at1d3 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1d3 :=
  arithmeticSite alu p (raw := [0x48, 0xFF, 0xC1])
    (Ops.pinned1d3 (σ := Slot.Mem) (by decide))
    (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide))

theorem at1d6 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1d6 :=
  arithmeticSite alu p (raw := [0x48, 0x39, 0xCA])
    (Ops.pinned1d6 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xca (by decide) (by decide))

theorem at1e0 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x1e0 :=
  arithmeticSite alu p (raw := [0x48, 0x01, 0xD0])
    (Ops.pinned1e0 (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x48 0xd0 (by decide) (by decide))

theorem at1e9 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1e9 :=
  moveSite move p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned1e9 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

theorem at1ec (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1ec :=
  moveSite move p (raw := [0x48, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF])
    (Ops.pinned1ec (σ := Slot.Mem) (by decide))
    (.mov_r64_imm32 0x48 0xc2 (by decide) (by decide) (by decide) 0xffffffff)

theorem at1f8 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x1f8 :=
  moveSite move p (raw := [0x48, 0x8D, 0x52, 0x01])
    (Ops.pinned1f8 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 2 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide))

theorem at205 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x205 :=
  moveSite move p (raw := [0x48, 0x89, 0xE5])
    (Ops.pinned205 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

theorem at208 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x208 :=
  arithmeticSite alu p (raw := [0x48, 0x83, 0xEC, 0x20])
    (Ops.pinned208 (σ := Slot.Mem) (by decide))
    (.sub_r64_imm8 0x48 0xec 0x20 (by decide) (by decide) (by decide))

theorem at20c (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x20c :=
  moveSite move p (raw := [0x49, 0x89, 0xF0])
    (Ops.pinned20c (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xf0 (by decide) (by decide))

theorem at20f (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x20f :=
  moveSite move p (raw := [0x48, 0x8D, 0x75, 0xF5])
    (Ops.pinned20f (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 6 (.base 5 (.d8 0xf5)) (by decide) (by decide) (by decide))

theorem at213 (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x213 := by
  intro j s u bytes h
  have pin : Slice image 0x213 [0x31, 0xC9] :=
    Ops.pinned213 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xc9 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at215 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x215 :=
  moveSite move p (raw := [0x49, 0xB9, 0xCD, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC])
    (Ops.pinned215 (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x49 0xb9 (by decide) (by decide) 0xcccccccccccccccd)

theorem at21f (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x21f :=
  moveSite move p (raw := [0x49, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00])
    (Ops.pinned21f (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x49 0xba (by decide) (by decide) 0x100000000)

theorem at229 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x229 :=
  moveSite move p (raw := [0x4C, 0x89, 0xC0])
    (Ops.pinned229 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x4c 0xc0 (by decide) (by decide))

theorem at22f (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x22f :=
  arithmeticSite alu p (raw := [0x4C, 0x01, 0xD1])
    (Ops.pinned22f (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x4c 0xd1 (by decide) (by decide))

theorem at232 (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x232 := by
  intro j s u bytes h
  have pin : Slice image 0x232 [0x48, 0xC1, 0xEA, 0x03] :=
    Ops.pinned232 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.shr_r64_imm8 0x48 0xea 0x3 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at236 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x236 :=
  moveSite move p (raw := [0x8D, 0x04, 0x12])
    (Ops.pinned236 (σ := Slot.Mem) (by decide))
    (.lea_r32 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))

theorem at239 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x239 :=
  moveSite move p (raw := [0x8D, 0x04, 0x80])
    (Ops.pinned239 (σ := Slot.Mem) (by decide))
    (.lea_r32 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))

theorem at23c (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x23c :=
  moveSite move p (raw := [0x45, 0x89, 0xC3])
    (Ops.pinned23c (σ := Slot.Mem) (by decide))
    (.mov_r32_r32_rex 0x45 0xc3 (by decide) (by decide))

theorem at23f (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x23f :=
  arithmeticSite alu p (raw := [0x41, 0x29, 0xC3])
    (Ops.pinned23f (σ := Slot.Mem) (by decide))
    (.sub_r32_r32_rex 0x41 0xc3 (by decide) (by decide))

theorem at242 (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x242 := by
  intro j s u bytes h
  have pin : Slice image 0x242 [0x41, 0x80, 0xCB, 0x30] :=
    Ops.pinned242 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.or_r8_imm8_rex 0x41 0xcb 0x30 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at24a (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x24a :=
  arithmeticSite alu p (raw := [0x48, 0xFF, 0xCE])
    (Ops.pinned24a (σ := Slot.Mem) (by decide))
    (.dec_r64 0x48 0xce (by decide) (by decide) (by decide))

theorem at24d (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x24d :=
  arithmeticSite alu p (raw := [0x49, 0x83, 0xF8, 0x09])
    (Ops.pinned24d (σ := Slot.Mem) (by decide))
    (.cmp_r64_imm8 0x49 0xf8 0x9 (by decide) (by decide) (by decide))

theorem at251 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x251 :=
  moveSite move p (raw := [0x49, 0x89, 0xD0])
    (Ops.pinned251 (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x49 0xd0 (by decide) (by decide))

theorem at256 (logic : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x256 := by
  intro j s u bytes h
  have pin : Slice image 0x256 [0x48, 0xC1, 0xF9, 0x20] :=
    Ops.pinned256 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.sar_r64_imm8 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at25a (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x25a :=
  moveSite move p (raw := [0x48, 0x89, 0xCA])
    (Ops.pinned25a (σ := Slot.Mem) (by decide))
    (.mov_r64_r64 0x48 0xca (by decide) (by decide))

theorem at262 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x262 :=
  arithmeticSite alu p (raw := [0x48, 0x83, 0xC4, 0x20])
    (Ops.pinned262 (σ := Slot.Mem) (by decide))
    (.add_r64_imm8 0x48 0xc4 0x20 (by decide) (by decide) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
