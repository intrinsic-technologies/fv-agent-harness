import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotMulFormReg
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem memory
    {form : ∀ {home : Window.Home} {live : Window.Present}, (guest phys : Bindings) →
      (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}
    (run : SlotTransportFor form) (p : Horizon r k t) {bs : List UInt8}
    (pin : Slice image i bs)
    (make : ∀ (phys : Bindings) (s : Slot.CPU), s.RIP = pcAt i →
      (siteAccess i).Mapped s i bs.length →
      form JobChannel.Broker.Linked.Binary.Slot3.profile phys (knownAt s.RIP) s bs (knownAt s.RIP))
    (size : siteLength i = bs.length := by rfl)
    (mask : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals
    r.initial j 0 Slot.home Slot.pages r.boot s u bs (knownAt s.RIP) (knownAt s.RIP)
    (p.cov.mono h.lt) h.before.user h.user h.event h.irqMask h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree (make _ s h.ip h.operand)
    h.code h.step h.after
  apply SiteOutput.ofAfter out
  intro bit live
  rw [mask] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

private theorem readAt {s : Slot.CPU} (am : AddrMode) (len width : Nat)
    (ip : s.RIP = pcAt i) (data : (siteAccess i).Mapped s i len)
    (site : siteAccess i = .data width am := by rfl) :
    DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) width s := by
  rw [site] at data
  have span : OperandBytes s (am.addr s (pcAt i + BitVec.ofNat 64 len)) width := data
  refine ⟨rfl,?_⟩
  rw [ip]
  exact span.perms.1

private theorem writeAt {s : Slot.CPU} (am : AddrMode) (len width : Nat)
    (ip : s.RIP = pcAt i) (data : (siteAccess i).Mapped s i len)
    (site : siteAccess i = .data width am := by rfl) :
    DataStorePre s.RIP (storeAddrAt s.RIP am len) width s := by
  rw [site] at data
  have span : OperandBytes s (am.addr s (pcAt i + BitVec.ofNat 64 len)) width := data
  refine ⟨rfl,?_⟩
  rw [ip]
  exact span.perms.2

theorem ate06 (run : MovLoadTransport) (p : Horizon r k t) : ExecutesSite r t 0xe06 := by
  intro j before u bytes h
  refine memory (form := movLoadForm) run p (i := 0xe06) (bs := [0x48, 0x8B, 0x05, 0x9B, 0xE4, 0x02, 0x00])
    (Ops.pinnede06 (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold movLoadForm
  clear phys
  have pre := readAt (.rip 0x2e49b) 7 8 ip data
  exact ⟨0x48,0,(.rip 0x2e49b),by decide,by decide,rfl,rfl,rfl,
    pre,fun _ ok => ok⟩

theorem ate12 (run : LoadTransport) (p : Horizon r k t) : ExecutesSite r t 0xe12 := by
  intro j before u bytes h
  refine memory (form := loadForm) run p (i := 0xe12) (bs := [0x8B, 0x05, 0xAC, 0xE4, 0x02, 0x00])
    (Ops.pinnede12 (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold loadForm
  clear phys
  have pre := readAt (.rip 0x2e4ac) 6 4 ip data
  exact ⟨_,_,_,_,_,.r32Low 0 (.rip 0x2e4ac) (by decide) (by decide) (by decide),
    pre,rfl⟩

theorem ate4a (run : MovStoreTransport) (p : Horizon r k t) : ExecutesSite r t 0xe4a := by
  intro j before u bytes h
  refine memory (form := movStoreForm) run p (i := 0xe4a) (bs := [0x48, 0x89, 0x05, 0xAF, 0xD1, 0x02, 0x00])
    (Ops.pinnede4a (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold movStoreForm
  clear phys
  have pre := writeAt (.rip 0x2d1af) 7 8 ip data
  exact ⟨0x48,0,(.rip 0x2d1af),by decide,by decide,rfl,rfl,rfl,
    pre,fun _ ok => ok⟩

theorem ate60 (run : MovLoadTransport) (p : Horizon r k t) : ExecutesSite r t 0xe60 := by
  intro j before u bytes h
  refine memory (form := movLoadForm) run p (i := 0xe60) (bs := [0x48, 0x8B, 0x0D, 0x49, 0xE4, 0x02, 0x00])
    (Ops.pinnede60 (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold movLoadForm
  clear phys
  have pre := readAt (.rip 0x2e449) 7 8 ip data
  exact ⟨0x48,1,(.rip 0x2e449),by decide,by decide,rfl,rfl,rfl,
    pre,fun _ ok => ok⟩

theorem ate7b (run : LoadTransport) (p : Horizon r k t) : ExecutesSite r t 0xe7b := by
  intro j before u bytes h
  refine memory (form := loadForm) run p (i := 0xe7b) (bs := [0x40, 0x8A, 0x3C, 0x37])
    (Ops.pinnede7b (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold loadForm
  clear phys
  have pre := readAt (.sib 7 (some 6) 0 .none) 4 1 ip data
  exact ⟨_,_,_,_,_,.r8Rex 0x40 (by decide) 7 (.sib 7 (some 6) 0 .none) (by decide) (by decide) (by decide),
    pre,rfl⟩

theorem ate7f (run : StoreTransport) (p : Horizon r k t) : ExecutesSite r t 0xe7f := by
  intro j before u bytes h
  refine memory (form := storeForm) run p (i := 0xe7f) (bs := [0x41, 0x88, 0x3C, 0x16])
    (Ops.pinnede7f (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold storeForm
  clear phys
  have pre := writeAt (.sib 14 (some 2) 0 .none) 4 1 ip data
  exact ⟨_,_,_,_,.mov_m8_r8_rex 0x41 (by decide) 7 (.sib 14 (some 2) 0 .none) (by decide) (by decide) (by decide),
    pre,rfl⟩

theorem ate90 (run : MovStoreTransport) (p : Horizon r k t) : ExecutesSite r t 0xe90 := by
  intro j before u bytes h
  refine memory (form := movStoreForm) run p (i := 0xe90) (bs := [0x48, 0x89, 0x0D, 0x19, 0xE4, 0x02, 0x00])
    (Ops.pinnede90 (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold movStoreForm
  clear phys
  have pre := writeAt (.rip 0x2e419) 7 8 ip data
  exact ⟨0x48,1,(.rip 0x2e419),by decide,by decide,rfl,rfl,rfl,
    pre,fun _ ok => ok⟩

theorem ate9d (run : MovStoreTransport) (p : Horizon r k t) : ExecutesSite r t 0xe9d := by
  intro j before u bytes h
  refine memory (form := movStoreForm) run p (i := 0xe9d) (bs := [0x48, 0x89, 0x0D, 0x04, 0xE4, 0x02, 0x00])
    (Ops.pinnede9d (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold movStoreForm
  clear phys
  have pre := writeAt (.rip 0x2e404) 7 8 ip data
  exact ⟨0x48,1,(.rip 0x2e404),by decide,by decide,rfl,rfl,rfl,
    pre,fun _ ok => ok⟩

theorem atec2 (run : LoadTransport) (p : Horizon r k t) : ExecutesSite r t 0xec2 := by
  intro j before u bytes h
  refine memory (form := loadForm) run p (i := 0xec2) (bs := [0x8B, 0x3D, 0xF4, 0xE3, 0x02, 0x00])
    (Ops.pinnedec2 (σ := Slot.Mem) (by decide)) ?_ rfl (by decide) h
  intro phys s ip data
  unfold loadForm
  clear phys
  have pre := readAt (.rip 0x2e3f4) 6 4 ip data
  exact ⟨_,_,_,_,_,.r32Low 7 (.rip 0x2e3f4) (by decide) (by decide) (by decide),
    pre,rfl⟩

theorem atdf5 (run : MulRegStep) (p : Horizon r k t) : ExecutesSite r t 0xdf5 := by
  intro j s u bytes h
  have pin : Slice image 0xdf5 [0x4c,0x69,0xe3,0x40,0x42,0x0f,0] :=
    Ops.pinneddf5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.imulR64R64Imm32 0x4c (by decide) 0xe3 rfl 0xf4240)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem atee5 (run : RetStep) (p : Horizon r k t) : ExecutesSite r t 0xee5 := by
  intro j s u bytes h
  have pin : Slice image 0xee5 [0xc3] := Ops.pinnedee5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have ret : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl,ret.1.perms.1⟩,ret.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
