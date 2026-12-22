import Harness.Proofs.ProcessTransportPollSitesMove
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotWriteAluSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding WriteAlu)

theorem operand {j n : Nat} {am : AddrMode} {s u : Slot.CPU}
    (h : SiteInput r t i j s u bs) (access : siteAccess i = .data n am) :
    OperandBytes s (am.addr s (offsetBy s.RIP bs.length)) n := by
  have ok := h.operand
  rw [access] at ok
  rw [h.ip]
  exact ok

theorem loadNarrow (step : LoadForms) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    {am : AddrMode} {n : Nat} {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (op : LoadForm bs am bs.length n dst update)
    (access : siteAccess i = .data (n / 8) am) (empty : liveOut i = 0) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) op
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, (operand h access).perms.1⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem storeNarrow (step : StoreSteps) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    {am : AddrMode} {n : Nat} {src : Operand n ⊕ BitVec n}
    (op : StoreEncoding am bs.length bs n src)
    (access : siteAccess i = .data (n / 8) am) (empty : liveOut i = 0) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) op
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, (operand h access).perms.2⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem extend (step : ExtendTransport) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) {n : Nat}
    (op : ExtendEncoding reg am n bs) (access : siteAccess i = .data n am)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  exact step JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u bs (knownAt s.RIP) (liveOut i).getLsbD
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear h.before.root
    h.before.mapped h.ready h.before.agree
    ⟨discarded empty _,reg,am,n,hv,op,(operand h access).span⟩ h.code h.step h.after

theorem readAlu (step : ReadAlu.Transport) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    (am : AddrMode) (n : Nat) (access : siteAccess i = .data n am)
    (op : ∀ s : Slot.CPU, ∃ eff, ReadAlu.Encoding s am bs.length n bs eff ∧
      FlagSet (liveOut i) (_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt s.RIP) eff)) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  obtain ⟨eff,encoding,flags⟩ := op s
  exact step JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u bs (knownAt s.RIP) (liveOut i).getLsbD
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear h.before.root
    h.before.mapped h.ready h.before.agree
    ⟨am,bs.length,n,eff,encoding,⟨rfl,(operand h access).perms.1⟩,flags⟩ h.code h.step h.after

theorem update (step : WriteAluStep) (p : Horizon r k t)
    (op : WriteAlu) (rex : UInt8) (hr : RexWPrefix rex.toBitVec)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (pin : Slice image i (op.bytes rex am))
    (size : siteLength i = (op.bytes rex am).length)
    (len : (op.bytes rex am).length = 3 + am.tail.length)
    (access : siteAccess i = .data 8 am) (empty : liveOut i = 0) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have bytes := operand h access
  rw [len] at bytes
  have write := bytes.perms.2
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    op rex hr am hv hx hb (bootPin r) (p.cov.mono h.lt) h.before.user h.user
    h.event h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code ⟨rfl,write,write.mem⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem at7b0 (step : WriteAluStep) (p : Horizon r k t) : ExecutesSite r t 0x7b0 :=
  update step p .inc 0x48 (by decide) (.rip 0x2eb29) (by decide) (by decide) (by decide)
    (Ops.pinned7b0 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)

theorem at7c1 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x7c1 :=
  extend (i := 0x7c1) (bs := [0x0f,0xb7,0x0d,0x54,0xf1,0x05,0x00]) step p
    (Ops.pinned7c1 (σ := Slot.Mem) (by decide)) rfl
    1 (.rip 0x5f154) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at7db (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x7db :=
  extend (i := 0x7db) (bs := [0x0f,0xb6,0x0d,0x3c,0xf1,0x05,0x00]) step p
    (Ops.pinned7db (σ := Slot.Mem) (by decide)) rfl
    1 (.rip 0x5f13c) (by decide)
    (.plain 0xb6 1 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at7f0 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x7f0 :=
  readAlu (i := 0x7f0) (bs := [0x80,0x3d,0x30,0xf1,0x05,0x00,0x06]) step p
    (Ops.pinned7f0 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x5f130) 1 rfl
    (fun _ => ⟨_, .cmp_m8_imm8 (.rip 0x5f130) (by decide) (by decide) (by decide) 0x6,
      FlagSet.zf rfl⟩)

theorem at7fd (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x7fd :=
  loadNarrow (i := 0x7fd) (bs := [0x8b,0x15,0x27,0xf1,0x05,0x00]) step p
    (Ops.pinned7fd (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 2 (.rip 0x5f127) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at805 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x805 :=
  readAlu (i := 0x805) (bs := [0x3b,0x15,0x85,0xea,0x02,0x00]) step p
    (Ops.pinned805 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2ea85) 4 rfl
    (fun _ => ⟨_, .cmp_r32_m32 2 (.rip 0x2ea85) (by decide) (by decide) (by decide),
      FlagSet.zf rfl⟩)

theorem at811 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x811 :=
  loadNarrow (i := 0x811) (bs := [0x8b,0x15,0x17,0xf1,0x05,0x00]) step p
    (Ops.pinned811 (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 2 (.rip 0x5f117) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at819 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x819 :=
  readAlu (i := 0x819) (bs := [0x3b,0x15,0x6d,0xea,0x02,0x00]) step p
    (Ops.pinned819 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2ea6d) 4 rfl
    (fun _ => ⟨_, .cmp_r32_m32 2 (.rip 0x2ea6d) (by decide) (by decide) (by decide),
      FlagSet.zf rfl⟩)

theorem at834 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x834 :=
  extend (i := 0x834) (bs := [0x0f,0xb7,0x15,0xe5,0xf0,0x05,0x00]) step p
    (Ops.pinned834 (σ := Slot.Mem) (by decide)) rfl
    2 (.rip 0x5f0e5) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at85e (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x85e :=
  extend (i := 0x85e) (bs := [0x0f,0xb7,0x44,0x19,0x0e]) step p
    (Ops.pinned85e (σ := Slot.Mem) (by decide)) rfl
    0 (.sib 1 (some 3) 0 (.d8 0xe)) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at867 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x867 :=
  readAlu (i := 0x867) (bs := [0x66,0x3b,0x05,0x26,0xea,0x02,0x00]) step p
    (Ops.pinned867 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2ea26) 2 rfl
    (fun _ => ⟨_, .cmp_r16_m16 0 (.rip 0x2ea26) (by decide) (by decide) (by decide),
      FlagSet.zf rfl⟩)

theorem at87c (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x87c :=
  extend (i := 0x87c) (bs := [0x0f,0xb7,0x46,0x02]) step p
    (Ops.pinned87c (σ := Slot.Mem) (by decide)) rfl
    0 (.base 6 (.d8 0x2)) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at884 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x884 :=
  readAlu (i := 0x884) (bs := [0x66,0x3b,0x05,0x0d,0xea,0x02,0x00]) step p
    (Ops.pinned884 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2ea0d) 2 rfl
    (fun _ => ⟨_, .cmp_r16_m16 0 (.rip 0x2ea0d) (by decide) (by decide) (by decide),
      FlagSet.zf rfl⟩)

theorem at891 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x891 :=
  extend (i := 0x891) (bs := [0x44,0x0f,0xb6,0x6c,0x19,0x1a]) step p
    (Ops.pinned891 (σ := Slot.Mem) (by decide)) rfl
    5 (.sib 1 (some 3) 0 (.d8 0x1a)) (by decide)
    (.rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at8b8 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x8b8 :=
  extend (i := 0x8b8) (bs := [0x0f,0xb6,0x4e,0x0d]) step p
    (Ops.pinned8b8 (σ := Slot.Mem) (by decide)) rfl
    1 (.base 6 (.d8 0xd)) (by decide)
    (.plain 0xb6 1 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at8c5 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x8c5 :=
  loadNarrow (i := 0x8c5) (bs := [0x44,0x8b,0x46,0x04]) step p
    (Ops.pinned8c5 (σ := Slot.Mem) (by decide)) rfl
    (.r32Rex 0x44 (by decide) 0 (.base 6 (.d8 0x4)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at8c9 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x8c9 :=
  loadNarrow (i := 0x8c9) (bs := [0x8b,0x7e,0x08]) step p
    (Ops.pinned8c9 (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 7 (.base 6 (.d8 0x8)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at8d1 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x8d1 :=
  readAlu (i := 0x8d1) (bs := [0x83,0x3d,0xec,0xe9,0x02,0x00,0x01]) step p
    (Ops.pinned8d1 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2e9ec) 4 rfl
    (fun _ => ⟨_, .cmp_m32_imm8 (.rip 0x2e9ec) (by decide) (by decide) (by decide) 0x1,
      FlagSet.zf rfl⟩)

theorem at8e9 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x8e9 :=
  loadNarrow (i := 0x8e9) (bs := [0x8b,0x05,0xad,0xe9,0x02,0x00]) step p
    (Ops.pinned8e9 (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 0 (.rip 0x2e9ad) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at904 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x904 :=
  extend (i := 0x904) (bs := [0x0f,0xb6,0x0c,0x06]) step p
    (Ops.pinned904 (σ := Slot.Mem) (by decide)) rfl
    1 (.sib 6 (some 0) 0 .none) (by decide)
    (.plain 0xb6 1 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at916 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x916 :=
  loadNarrow (i := 0x916) (bs := [0x8a,0x4c,0x06,0x01]) step p
    (Ops.pinned916 (σ := Slot.Mem) (by decide)) rfl
    (.r8 1 (.sib 6 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at91c (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x91c :=
  loadNarrow (i := 0x91c) (bs := [0x8a,0x4c,0x06,0x01]) step p
    (Ops.pinned91c (σ := Slot.Mem) (by decide)) rfl
    (.r8 1 (.sib 6 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at925 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x925 :=
  extend (i := 0x925) (bs := [0x0f,0xb7,0x4c,0x06,0x02]) step p
    (Ops.pinned925 (σ := Slot.Mem) (by decide)) rfl
    1 (.sib 6 (some 0) 0 (.d8 0x2)) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at92e (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x92e :=
  storeNarrow (i := 0x92e) (bs := [0x66,0x89,0x0d,0xd3,0xd6,0x02,0x00]) step p
    (Ops.pinned92e (σ := Slot.Mem) (by decide)) rfl
    (.mov_m16_r16 1 (.rip 0x2d6d3) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at951 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x951 :=
  extend (i := 0x951) (bs := [0x0f,0xb7,0x05,0xb0,0xd6,0x02,0x00]) step p
    (Ops.pinned951 (σ := Slot.Mem) (by decide)) rfl
    0 (.rip 0x2d6b0) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at96b (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x96b :=
  storeNarrow (i := 0x96b) (bs := [0x66,0xc7,0x05,0x94,0xd6,0x02,0x00,0xb4,0x05]) step p
    (Ops.pinned96b (σ := Slot.Mem) (by decide)) rfl
    (.mov_m16_imm16 (.rip 0x2d694) (by decide) (by decide) (by decide) 0x5b4) rfl (by decide)

theorem at977 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x977 :=
  storeNarrow (i := 0x977) (bs := [0x44,0x89,0x05,0x8e,0xef,0x05,0x00]) step p
    (Ops.pinned977 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32 0x44 (by decide) 0 (.rip 0x5ef8e) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at97e (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x97e :=
  storeNarrow (i := 0x97e) (bs := [0x89,0x3d,0x38,0xe9,0x02,0x00]) step p
    (Ops.pinned97e (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 7 (.rip 0x2e938) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at984 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x984 :=
  extend (i := 0x984) (bs := [0x0f,0xb7,0x46,0x0e]) step p
    (Ops.pinned984 (σ := Slot.Mem) (by decide)) rfl
    0 (.base 6 (.d8 0xe)) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at98c (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x98c :=
  storeNarrow (i := 0x98c) (bs := [0x89,0x3d,0x2e,0xe9,0x02,0x00]) step p
    (Ops.pinned98c (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 7 (.rip 0x2e92e) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at995 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x995 :=
  storeNarrow (i := 0x995) (bs := [0x89,0x05,0x1d,0xe9,0x02,0x00]) step p
    (Ops.pinned995 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 0 (.rip 0x2e91d) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at99b (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x99b :=
  storeNarrow (i := 0x99b) (bs := [0xc7,0x05,0x1f,0xe9,0x02,0x00,0x02,0x00,0x00,0x00]) step p
    (Ops.pinned99b (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_imm32 (.rip 0x2e91f) (by decide) (by decide) (by decide) 0x2) rfl (by decide)

theorem at9aa (step : WriteAluStep) (p : Horizon r k t) : ExecutesSite r t 0x9aa :=
  update step p .inc 0x48 (by decide) (.rip 0x2e937) (by decide) (by decide) (by decide)
    (Ops.pinned9aa (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)

theorem at9c8 (step : ExtendTransport) (p : Horizon r k t) : ExecutesSite r t 0x9c8 :=
  extend (i := 0x9c8) (bs := [0x0f,0xb7,0x46,0x0e]) step p
    (Ops.pinned9c8 (σ := Slot.Mem) (by decide)) rfl
    0 (.base 6 (.d8 0xe)) (by decide)
    (.plain 0xb7 2 (by decide) (by decide) (by decide)) rfl (by decide)

theorem at9d3 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x9d3 :=
  storeNarrow (i := 0x9d3) (bs := [0x89,0x05,0xdf,0xe8,0x02,0x00]) step p
    (Ops.pinned9d3 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 0 (.rip 0x2e8df) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at9dd (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x9dd :=
  storeNarrow (i := 0x9dd) (bs := [0x44,0x89,0x45,0xd0]) step p
    (Ops.pinned9dd (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at9e1 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x9e1 :=
  storeNarrow (i := 0x9e1) (bs := [0x89,0x4d,0xd4]) step p
    (Ops.pinned9e1 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at9e9 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x9e9 :=
  loadNarrow (i := 0x9e9) (bs := [0x8b,0x45,0xd4]) step p
    (Ops.pinned9e9 (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at9ec (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0x9ec :=
  loadNarrow (i := 0x9ec) (bs := [0x44,0x8b,0x5d,0xd0]) step p
    (Ops.pinned9ec (σ := Slot.Mem) (by decide)) rfl
    (.r32Rex 0x44 (by decide) 3 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl (by decide)

theorem at9fe (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x9fe :=
  readAlu (i := 0x9fe) (bs := [0x44,0x3b,0x1d,0x07,0xef,0x05,0x00]) step p
    (Ops.pinned9fe (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x5ef07) 4 rfl
    (fun _ => ⟨_, .cmp_r32_m32_rex 0x44 (by decide) 3 (.rip 0x5ef07) (by decide) (by decide) (by decide),
      FlagSet.zf rfl⟩)

theorem ata3c (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xa3c :=
  loadNarrow (i := 0xa3c) (bs := [0x41,0x8a,0x3c,0x32]) step p
    (Ops.pinneda3c (σ := Slot.Mem) (by decide)) rfl
    (.r8Rex 0x41 (by decide) 7 (.sib 10 (some 6) 0 .none) (by decide) (by decide) (by decide)) rfl (by decide)

theorem ata48 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xa48 :=
  storeNarrow (i := 0xa48) (bs := [0x43,0x88,0x3c,0x08]) step p
    (Ops.pinneda48 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m8_r8_rex 0x43 (by decide) 7 (.sib 8 (some 9) 0 .none) (by decide) (by decide) (by decide)) rfl (by decide)

theorem ata61 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xa61 :=
  storeNarrow (i := 0xa61) (bs := [0x44,0x89,0x1d,0xa4,0xee,0x05,0x00]) step p
    (Ops.pinneda61 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32 0x44 (by decide) 3 (.rip 0x5eea4) (by decide) (by decide) (by decide)) rfl (by decide)

theorem ata68 (step : WriteAluStep) (p : Horizon r k t) : ExecutesSite r t 0xa68 :=
  update step p (.add 0) 0x48 (by decide) (.rip 0x2e899) (by decide) (by decide) (by decide)
    (Ops.pinneda68 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)

theorem ata6f (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0xa6f :=
  readAlu (i := 0xa6f) (bs := [0xf6,0x45,0xd4,0x01]) step p
    (Ops.pinneda6f (σ := Slot.Mem) (by decide)) rfl
    (.base 5 (.d8 0xd4)) 1 rfl
    (fun _ => ⟨_, .test_m8_imm8 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0x1,
      FlagSet.zf rfl⟩)

theorem ata75 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0xa75 :=
  readAlu (i := 0xa75) (bs := [0x83,0x3d,0x48,0xe8,0x02,0x00,0x02]) step p
    (Ops.pinneda75 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2e848) 4 rfl
    (fun _ => ⟨_, .cmp_m32_imm8 (.rip 0x2e848) (by decide) (by decide) (by decide) 0x2,
      FlagSet.zf rfl⟩)

theorem ata81 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xa81 :=
  storeNarrow (i := 0xa81) (bs := [0x44,0x89,0x1d,0x84,0xee,0x05,0x00]) step p
    (Ops.pinneda81 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32 0x44 (by decide) 3 (.rip 0x5ee84) (by decide) (by decide) (by decide)) rfl (by decide)

theorem ata88 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xa88 :=
  storeNarrow (i := 0xa88) (bs := [0xc7,0x05,0x32,0xe8,0x02,0x00,0x03,0x00,0x00,0x00]) step p
    (Ops.pinneda88 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_imm32 (.rip 0x2e832) (by decide) (by decide) (by decide) 0x3) rfl (by decide)

theorem ata94 (step : WriteAluStep) (p : Horizon r k t) : ExecutesSite r t 0xa94 :=
  update step p .inc 0x48 (by decide) (.rip 0x2e85d) (by decide) (by decide) (by decide)
    (Ops.pinneda94 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)

theorem ata9b (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xa9b :=
  loadNarrow (i := 0xa9b) (bs := [0x8b,0x3d,0x1b,0xe8,0x02,0x00]) step p
    (Ops.pinneda9b (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 7 (.rip 0x2e81b) (by decide) (by decide) (by decide)) rfl (by decide)

theorem atab9 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xab9 :=
  loadNarrow (i := 0xab9) (bs := [0x8b,0x05,0x01,0xe8,0x02,0x00]) step p
    (Ops.pinnedab9 (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 0 (.rip 0x2e801) (by decide) (by decide) (by decide)) rfl (by decide)

theorem atabf (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0xabf :=
  readAlu (i := 0xabf) (bs := [0x3b,0x05,0xf7,0xe7,0x02,0x00]) step p
    (Ops.pinnedabf (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2e7f7) 4 rfl
    (fun _ => ⟨_, .cmp_r32_m32 0 (.rip 0x2e7f7) (by decide) (by decide) (by decide),
      FlagSet.zf rfl⟩)

theorem atad0 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0xad0 :=
  readAlu (i := 0xad0) (bs := [0x48,0x3b,0x05,0x39,0xf6,0x05,0x00]) step p
    (Ops.pinnedad0 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x5f639) 8 rfl
    (fun _ => ⟨_, .cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5f639) (by decide) (by decide) (by decide),
      FlagSet.single (i := 0) rfl⟩)

theorem atadd (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xadd :=
  loadNarrow (i := 0xadd) (bs := [0x8b,0x05,0xe5,0xe7,0x02,0x00]) step p
    (Ops.pinnedadd (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 0 (.rip 0x2e7e5) (by decide) (by decide) (by decide)) rfl (by decide)

theorem atae6 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xae6 :=
  storeNarrow (i := 0xae6) (bs := [0x89,0x0d,0xdc,0xe7,0x02,0x00]) step p
    (Ops.pinnedae6 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 1 (.rip 0x2e7dc) (by decide) (by decide) (by decide)) rfl (by decide)

theorem atb11 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xb11 :=
  storeNarrow (i := 0xb11) (bs := [0xc7,0x05,0xa9,0xe7,0x02,0x00,0x04,0x00,0x00,0x00]) step p
    (Ops.pinnedb11 (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_imm32 (.rip 0x2e7a9) (by decide) (by decide) (by decide) 0x4) rfl (by decide)

theorem atb2f (step : WriteAluStep) (p : Horizon r k t) : ExecutesSite r t 0xb2f :=
  update step p .inc 0x48 (by decide) (.rip 0x2e7ba) (by decide) (by decide) (by decide)
    (Ops.pinnedb2f (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)

theorem atb36 (step : LoadForms) (p : Horizon r k t) : ExecutesSite r t 0xb36 :=
  loadNarrow (i := 0xb36) (bs := [0x8b,0x05,0x84,0xe7,0x02,0x00]) step p
    (Ops.pinnedb36 (σ := Slot.Mem) (by decide)) rfl
    (.r32Low 0 (.rip 0x2e784) (by decide) (by decide) (by decide)) rfl (by decide)

theorem atb3c (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0xb3c :=
  storeNarrow (i := 0xb3c) (bs := [0x89,0x05,0x7a,0xe7,0x02,0x00]) step p
    (Ops.pinnedb3c (σ := Slot.Mem) (by decide)) rfl
    (.mov_m32_r32_low 0 (.rip 0x2e77a) (by decide) (by decide) (by decide)) rfl (by decide)

theorem atb64 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0xb64 :=
  readAlu (i := 0xb64) (bs := [0x48,0x03,0x05,0x65,0xe7,0x02,0x00]) step p
    (Ops.pinnedb64 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x2e765) 8 rfl
    (fun _ => ⟨_, .add_r64_m64 0x48 (by decide) 0 (.rip 0x2e765) (by decide) (by decide) (by decide),
      FlagSet.empty _⟩)

theorem at12b9 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x12b9 :=
  readAlu (i := 0x12b9) (bs := [0x48,0x3b,0x05,0x58,0xee,0x05,0x00]) step p
    (Ops.pinned12b9 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x5ee58) 8 rfl
    (fun _ => ⟨_, .cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5ee58) (by decide) (by decide) (by decide),
      FlagSet.single (i := 0) rfl⟩)

theorem at12c3 (step : ReadAlu.Transport) (p : Horizon r k t) : ExecutesSite r t 0x12c3 :=
  readAlu (i := 0x12c3) (bs := [0x48,0x3b,0x05,0x56,0xee,0x05,0x00]) step p
    (Ops.pinned12c3 (σ := Slot.Mem) (by decide)) rfl
    (.rip 0x5ee56) 8 rfl
    (fun _ => ⟨_, .cmp_r64_m64 0x48 (by decide) 0 (.rip 0x5ee56) (by decide) (by decide) (by decide),
      FlagSet.single (i := 0) rfl⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
