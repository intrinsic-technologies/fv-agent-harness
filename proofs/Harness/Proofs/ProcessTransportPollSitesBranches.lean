import Harness.Proofs.ProcessTransportPollSitesMove
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec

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

theorem jump (step : JumpTransport) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    (encode : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt s.RIP) s bs)
    (flow : Enough (needed (pcAt i)) (liveOut i)) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  exact step JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u bs (knownAt s.RIP) (liveOut i).getLsbD
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear h.before.root
    h.before.mapped h.ready h.before.agree ⟨encode s h.ip, inherited h.ip flow⟩ h.code h.step h.after

theorem conditional (step : CondStep) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length) (cc : BitVec 4)
    (op : CondCode cc bs) (reads : KnownCondition (knownAt (pcAt i)) cc)
    (flow : Enough (needed (pcAt i)) (liveOut i)) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc op (by rw [h.ip]; exact reads)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (inherited h.ip flow)

theorem at775 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x775 :=
  jump (i := 0x775) (bs := [0x0f,0x84,0x7f,0x03,0x00,0x00]) step p
    (Ops.pinned775 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 4 0x37f (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at79b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x79b :=
  jump (i := 0x79b) (bs := [0x0f,0x84,0x18,0x03,0x00,0x00]) step p
    (Ops.pinned79b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 4 0x318 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at7a4 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x7a4 :=
  jump (i := 0x7a4) (bs := [0x0f,0x84,0x0f,0x03,0x00,0x00]) step p
    (Ops.pinned7a4 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 4 0x30f (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at7aa (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x7aa :=
  jump (i := 0x7aa) (bs := [0x0f,0x88,0x53,0x03,0x00,0x00]) step p
    (Ops.pinned7aa (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 8 0x353 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at7bb (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x7bb :=
  jump (i := 0x7bb) (bs := [0x0f,0x82,0xe9,0x01,0x00,0x00]) step p
    (Ops.pinned7bb (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 2 0x1e9 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at7d5 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x7d5 :=
  jump (i := 0x7d5) (bs := [0x0f,0x85,0xcf,0x01,0x00,0x00]) step p
    (Ops.pinned7d5 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x1cf (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at7ea (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x7ea :=
  jump (i := 0x7ea) (bs := [0x0f,0x85,0xba,0x01,0x00,0x00]) step p
    (Ops.pinned7ea (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x1ba (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at7f7 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x7f7 :=
  jump (i := 0x7f7) (bs := [0x0f,0x85,0xad,0x01,0x00,0x00]) step p
    (Ops.pinned7f7 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x1ad (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at80b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x80b :=
  jump (i := 0x80b) (bs := [0x0f,0x85,0x99,0x01,0x00,0x00]) step p
    (Ops.pinned80b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x199 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at81f (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x81f :=
  jump (i := 0x81f) (bs := [0x0f,0x85,0x85,0x01,0x00,0x00]) step p
    (Ops.pinned81f (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x185 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at82e (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x82e :=
  jump (i := 0x82e) (bs := [0x0f,0x82,0x76,0x01,0x00,0x00]) step p
    (Ops.pinned82e (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 2 0x176 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at84b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x84b :=
  jump (i := 0x84b) (bs := [0x0f,0x87,0x59,0x01,0x00,0x00]) step p
    (Ops.pinned84b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 7 0x159 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at858 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x858 :=
  jump (i := 0x858) (bs := [0x0f,0x87,0x4c,0x01,0x00,0x00]) step p
    (Ops.pinned858 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 7 0x14c (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at86e (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x86e :=
  jump (i := 0x86e) (bs := [0x0f,0x85,0x36,0x01,0x00,0x00]) step p
    (Ops.pinned86e (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x136 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at88b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x88b :=
  jump (i := 0x88b) (bs := [0x0f,0x85,0x19,0x01,0x00,0x00]) step p
    (Ops.pinned88b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x119 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8a3 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8a3 :=
  jump (i := 0x8a3) (bs := [0x0f,0x82,0x01,0x01,0x00,0x00]) step p
    (Ops.pinned8a3 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 2 0x101 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8b2 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8b2 :=
  jump (i := 0x8b2) (bs := [0x0f,0x82,0xf2,0x00,0x00,0x00]) step p
    (Ops.pinned8b2 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 2 0xf2 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8bf (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8bf :=
  jump (i := 0x8bf) (bs := [0x0f,0x85,0xc9,0x02,0x00,0x00]) step p
    (Ops.pinned8bf (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x2c9 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8d8 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8d8 :=
  jump (i := 0x8d8) (bs := [0x0f,0x85,0xe5,0x00,0x00,0x00]) step p
    (Ops.pinned8d8 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0xe5 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8e3 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8e3 :=
  jump (i := 0x8e3) (bs := [0x0f,0x85,0xc8,0x00,0x00,0x00]) step p
    (Ops.pinned8e3 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0xc8 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8f3 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8f3 :=
  jump (i := 0x8f3) (bs := [0x0f,0x85,0xb8,0x00,0x00,0x00]) step p
    (Ops.pinned8f3 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0xb8 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at8fd (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x8fd :=
  jump (i := 0x8fd) (bs := [0x72,0x52]) step p
    (Ops.pinned8fd (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 2 0x52 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at90b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x90b :=
  jump (i := 0x90b) (bs := [0x74,0x34]) step p
    (Ops.pinned90b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0x34 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at910 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x910 :=
  jump (i := 0x910) (bs := [0x74,0x0a]) step p
    (Ops.pinned910 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0xa (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at914 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x914 :=
  jump (i := 0x914) (bs := [0x74,0x3b]) step p
    (Ops.pinned914 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0x3b (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at91a (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x91a :=
  jump (i := 0x91a) (bs := [0xeb,0x1d]) step p
    (Ops.pinned91a (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp8 0x1d (by rw [ip]; decide)) (by decide)

theorem at923 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x923 :=
  jump (i := 0x923) (bs := [0x75,0x14]) step p
    (Ops.pinned923 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 5 0x14 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at937 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x937 :=
  jump (i := 0x937) (bs := [0xeb,0x05]) step p
    (Ops.pinned937 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp8 0x5 (by rw [ip]; decide)) (by decide)

theorem at93c (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x93c :=
  jump (i := 0x93c) (bs := [0x72,0x13]) step p
    (Ops.pinned93c (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 2 0x13 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at94f (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x94f :=
  jump (i := 0x94f) (bs := [0x76,0xb3]) step p
    (Ops.pinned94f (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 6 0xb3 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at95b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x95b :=
  jump (i := 0x95b) (bs := [0x0f,0x84,0x39,0x02,0x00,0x00]) step p
    (Ops.pinned95b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 4 0x239 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at969 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x969 :=
  jump (i := 0x969) (bs := [0x72,0x09]) step p
    (Ops.pinned969 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 2 0x9 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at9a5 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x9a5 :=
  jump (i := 0x9a5) (bs := [0xe9,0xf7,0x00,0x00,0x00]) step p
    (Ops.pinned9a5 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp32 0xf7 (by rw [ip]; decide)) (by decide)

theorem at9b8 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x9b8 :=
  jump (i := 0x9b8) (bs := [0x0f,0x85,0xc7,0xfd,0xff,0xff]) step p
    (Ops.pinned9b8 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0xfffffdc7 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at9be (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x9be :=
  jump (i := 0x9be) (bs := [0xe9,0xf6,0x00,0x00,0x00]) step p
    (Ops.pinned9be (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp32 0xf6 (by rw [ip]; decide)) (by decide)

theorem at9c6 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x9c6 :=
  jump (i := 0x9c6) (bs := [0x74,0xe9]) step p
    (Ops.pinned9c6 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0xe9 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at9f7 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x9f7 :=
  jump (i := 0x9f7) (bs := [0x75,0x05]) step p
    (Ops.pinned9f7 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 5 0x5 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem at9fc (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0x9fc :=
  jump (i := 0x9fc) (bs := [0x74,0xb3]) step p
    (Ops.pinned9fc (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0xb3 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ata05 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xa05 :=
  jump (i := 0xa05) (bs := [0x0f,0x85,0x89,0x00,0x00,0x00]) step p
    (Ops.pinneda05 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 5 0x89 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ata1d (step : CondStep) (p : Horizon r k t) : ExecutesSite r t 0xa1d :=
  conditional (i := 0xa1d) (bs := [0x49,0x0f,0x42,0xc7]) step p
    (Ops.pinneda1d (σ := Slot.Mem) (by decide)) rfl
    2 (.cmov64 0x49 0xc7 (by decide) (by decide)) (by unfold KnownCondition; decide) (by decide)

theorem ata2b (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xa2b :=
  jump (i := 0xa2b) (bs := [0x74,0x27]) step p
    (Ops.pinneda2b (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0x27 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ata52 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xa52 :=
  jump (i := 0xa52) (bs := [0x75,0xe8]) step p
    (Ops.pinneda52 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 5 0xe8 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ata73 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xa73 :=
  jump (i := 0xa73) (bs := [0x74,0x26]) step p
    (Ops.pinneda73 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 4 0x26 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ata7c (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xa7c :=
  jump (i := 0xa7c) (bs := [0x75,0x1d]) step p
    (Ops.pinneda7c (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 5 0x1d (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ata92 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xa92 :=
  jump (i := 0xa92) (bs := [0xeb,0x07]) step p
    (Ops.pinneda92 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp8 0x7 (by rw [ip]; decide)) (by decide)

theorem atab1 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xab1 :=
  jump (i := 0xab1) (bs := [0x0f,0x89,0xfa,0xfe,0xff,0xff]) step p
    (Ops.pinnedab1 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 9 0xfffffefa (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem atab7 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xab7 :=
  jump (i := 0xab7) (bs := [0xeb,0x62]) step p
    (Ops.pinnedab7 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp8 0x62 (by rw [ip]; decide)) (by decide)

theorem atac5 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xac5 :=
  jump (i := 0xac5) (bs := [0x0f,0x84,0xb0,0x00,0x00,0x00]) step p
    (Ops.pinnedac5 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 4 0xb0 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem atad7 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xad7 :=
  jump (i := 0xad7) (bs := [0x0f,0x82,0x9e,0x00,0x00,0x00]) step p
    (Ops.pinnedad7 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc32 2 0x9e (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ataef (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xaef :=
  jump (i := 0xaef) (bs := [0x7c,0x3e]) step p
    (Ops.pinnedaef (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 12 0x3e (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem ataf8 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xaf8 :=
  jump (i := 0xaf8) (bs := [0xeb,0x10]) step p
    (Ops.pinnedaf8 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp8 0x10 (by rw [ip]; decide)) (by decide)

theorem atb01 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xb01 :=
  jump (i := 0xb01) (bs := [0xeb,0x07]) step p
    (Ops.pinnedb01 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp8 0x7 (by rw [ip]; decide)) (by decide)

theorem atb54 (step : CondStep) (p : Horizon r k t) : ExecutesSite r t 0xb54 :=
  conditional (i := 0xb54) (bs := [0x48,0x0f,0x43,0xc1]) step p
    (Ops.pinnedb54 (σ := Slot.Mem) (by decide)) rfl
    3 (.cmov64 0x48 0xc1 (by decide) (by decide)) (by unfold KnownCondition; decide) (by decide)

theorem atb79 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xb79 :=
  jump (i := 0xb79) (bs := [0x78,0xa0]) step p
    (Ops.pinnedb79 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jcc8 8 0xa0 (by rw [ip]; unfold KnownCondition; decide)
      (fun _ => by rw [ip]; decide)) (by decide)

theorem atb89 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xb89 :=
  jump (i := 0xb89) (bs := [0xe9,0x5d,0x01,0x00,0x00]) step p
    (Ops.pinnedb89 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp32 0x15d (by rw [ip]; decide)) (by decide)

theorem atb95 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xb95 :=
  jump (i := 0xb95) (bs := [0xe9,0x70,0xff,0xff,0xff]) step p
    (Ops.pinnedb95 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp32 0xffffff70 (by rw [ip]; decide)) (by decide)

theorem atba1 (step : JumpTransport) (p : Horizon r k t) : ExecutesSite r t 0xba1 :=
  jump (i := 0xba1) (bs := [0xe9,0x64,0xff,0xff,0xff]) step p
    (Ops.pinnedba1 (σ := Slot.Mem) (by decide)) rfl
    (fun _ ip => .jmp32 0xffffff64 (by rw [ip]; decide)) (by decide)

theorem at12b6 (step : CondStep) (p : Horizon r k t) : ExecutesSite r t 0x12b6 :=
  conditional (i := 0x12b6) (bs := [0x0f,0x95,0xc1]) step p
    (Ops.pinned12b6 (σ := Slot.Mem) (by decide)) rfl
    5 (.set8 0xc1 (by decide) (by decide)) (by unfold KnownCondition; decide) (by decide)

theorem at12c0 (step : CondStep) (p : Horizon r k t) : ExecutesSite r t 0x12c0 :=
  conditional (i := 0x12c0) (bs := [0x0f,0x92,0xc2]) step p
    (Ops.pinned12c0 (σ := Slot.Mem) (by decide)) rfl
    2 (.set8 0xc2 (by decide) (by decide)) (by unfold KnownCondition; decide) (by decide)

theorem at12ca (step : CondStep) (p : Horizon r k t) : ExecutesSite r t 0x12ca :=
  conditional (i := 0x12ca) (bs := [0x0f,0x92,0xc0]) step p
    (Ops.pinned12ca (σ := Slot.Mem) (by decide)) rfl
    2 (.set8 0xc0 (by decide) (by decide)) (by unfold KnownCondition; decide) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
