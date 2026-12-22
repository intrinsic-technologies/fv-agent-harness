import Harness.Proofs.ProcessTransportPollSites
import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ProcessSlotForms
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec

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

theorem pinned (pin : Slice image i bs) (size : siteLength i = bs.length)
    (run : ∀ {j : Nat} {s u : Slot.CPU}, SiteInput r t i j s u bs → SiteOutput r i j u) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  exact run h

theorem inherited {s : Slot.CPU} (ip : s.RIP = pcAt i)
    (flow : Enough (needed (pcAt i)) (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt s.RIP bit = true := by
  rw [ip]
  exact fun _ live => Enough.bit flow live

theorem discarded (noFlags : liveOut i = 0) (known : Nat → Bool) :
    ∀ bit, (liveOut i).getLsbD bit = true → known bit = true := by
  intro bit live
  rw [noFlags] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem stack (step : StackStep) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    (access : AccessAt) (mapped : siteAccess i = access)
    (op : ∀ s : Slot.CPU, access.Mapped s i bs.length → StackForm s bs)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have operand := h.operand
  rw [mapped] at operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (op s operand)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem call (step : CallRelStep) (p : Horizon r k t) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length)
    (access : siteAccess i = .push)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have operand := h.operand
  rw [access] at operand
  have write : OperandBytes s (pushAddr s) 8 := operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) disp
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl,write.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem register (p : Horizon r k t) (rex modrm : UInt8)
    (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (pin : Slice image i [rex,0x89,modrm]) (size : siteLength i = 3)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) rex modrm hr hm
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (discarded empty _)

private theorem serviceBase (v : Nat) (_ : Window.IsMapped Slot.pages v) :
    Window.base Slot.home v = slotByte 0 v := by
  unfold Window.base RingThree.word slotByte
  rw [BitVec.ofNat_add]
  rfl

theorem load (p : Horizon r k t) (rex : UInt8) (hr : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (pin : Slice image i (rex :: 0x8b :: am.modrm reg :: am.tail))
    (size : siteLength i = 3 + am.tail.length) (access : siteAccess i = .data 8 am)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  apply pinned pin (size.trans (Nat.add_comm 3 am.tail.length))
  intro j s u h
  have operand := h.operand
  rw [access, ← h.size, size] at operand
  have read : OperandBytes s (am.addr s (pcAt i + BitVec.ofNat 64 (3 + am.tail.length))) 8 :=
    operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceBase rex hr reg am hv hx hb
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact read.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem store (step : MovStoreStep) (p : Horizon r k t)
    (rex : UInt8) (hr : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (pin : Slice image i (rex :: 0x89 :: am.modrm reg :: am.tail))
    (size : siteLength i = 3 + am.tail.length) (access : siteAccess i = .data 8 am)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  apply pinned pin (size.trans (Nat.add_comm 3 am.tail.length))
  intro j s u h
  have operand := h.operand
  rw [access, ← h.size, size] at operand
  have write : OperandBytes s (am.addr s (pcAt i + BitVec.ofNat 64 (3 + am.tail.length))) 8 :=
    operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex hr reg am hv hx hb
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact write.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem at75d (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x75d :=
  stack (i := 0x75d) (bs := [0x55]) step p
    (Ops.pinned75d (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .push 0x55 (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at75e (p : Horizon r k t) : ExecutesSite r t 0x75e :=
  register p 0x48 0xe5 (by decide) (by decide)
    (Ops.pinned75e (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem at761 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x761 :=
  stack (i := 0x761) (bs := [0x41,0x57]) step p
    (Ops.pinned761 (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .pushRex 0x41 0x57 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at763 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x763 :=
  stack (i := 0x763) (bs := [0x41,0x56]) step p
    (Ops.pinned763 (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .pushRex 0x41 0x56 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at765 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x765 :=
  stack (i := 0x765) (bs := [0x41,0x55]) step p
    (Ops.pinned765 (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .pushRex 0x41 0x55 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at767 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x767 :=
  stack (i := 0x767) (bs := [0x41,0x54]) step p
    (Ops.pinned767 (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .pushRex 0x41 0x54 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at769 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x769 :=
  stack (i := 0x769) (bs := [0x53]) step p
    (Ops.pinned769 (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .push 0x53 (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at76e (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x76e :=
  call step p 0xb37 (Ops.pinned76e (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem at78f (p : Horizon r k t) : ExecutesSite r t 0x78f :=
  register p 0x48 0xde (by decide) (by decide)
    (Ops.pinned78f (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem at792 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x792 :=
  call step p 0x74f (Ops.pinned792 (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem at8ac (p : Horizon r k t) : ExecutesSite r t 0x8ac :=
  register p 0x4d 0xe7 (by decide) (by decide)
    (Ops.pinned8ac (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem at9d9 (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0x9d9 :=
  store step p 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)
    (Ops.pinned9d9 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem at9f0 (p : Horizon r k t) : ExecutesSite r t 0x9f0 :=
  load p 0x4c (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)
    (Ops.pinned9f0 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem ata0b (p : Horizon r k t) : ExecutesSite r t 0xa0b :=
  load p 0x48 (by decide) 1 (.rip 0x2e896) (by decide) (by decide) (by decide)
    (Ops.pinneda0b (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem ata30 (p : Horizon r k t) : ExecutesSite r t 0xa30 :=
  load p 0x48 (by decide) 2 (.rip 0x2e879) (by decide) (by decide) (by decide)
    (Ops.pinneda30 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem ata57 (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0xa57 :=
  store step p 0x48 (by decide) 1 (.rip 0x2e84a) (by decide) (by decide) (by decide)
    (Ops.pinneda57 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem ataaa (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xaaa :=
  call step p 0xfffff945 (Ops.pinnedaaa (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem atacb (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xacb :=
  call step p 0xfffff694 (Ops.pinnedacb (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem atb0a (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0xb0a :=
  store step p 0x48 (by decide) 0 (.rip 0x2d4ef) (by decide) (by decide) (by decide)
    (Ops.pinnedb0a (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem atb24 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb24 :=
  stack (i := 0xb24) (bs := [0x5b]) step p
    (Ops.pinnedb24 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .pop 0x5b (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb25 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb25 :=
  stack (i := 0xb25) (bs := [0x41,0x5c]) step p
    (Ops.pinnedb25 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5c (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb27 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb27 :=
  stack (i := 0xb27) (bs := [0x41,0x5d]) step p
    (Ops.pinnedb27 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5d (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb29 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb29 :=
  stack (i := 0xb29) (bs := [0x41,0x5e]) step p
    (Ops.pinnedb29 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5e (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb2b (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb2b :=
  stack (i := 0xb2b) (bs := [0x41,0x5f]) step p
    (Ops.pinnedb2b (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5f (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb2d (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb2d :=
  stack (i := 0xb2d) (bs := [0x5d]) step p
    (Ops.pinnedb2d (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb42 (p : Horizon r k t) : ExecutesSite r t 0xb42 :=
  load p 0x48 (by decide) 0 (.rip 0x2e787) (by decide) (by decide) (by decide)
    (Ops.pinnedb42 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem atb58 (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0xb58 :=
  store step p 0x48 (by decide) 0 (.rip 0x2e771) (by decide) (by decide) (by decide)
    (Ops.pinnedb58 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem atb5f (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xb5f :=
  call step p 0xfffff600 (Ops.pinnedb5f (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem atb6b (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0xb6b :=
  store step p 0x48 (by decide) 0 (.rip 0x5f59e) (by decide) (by decide) (by decide)
    (Ops.pinnedb6b (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem atb72 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xb72 :=
  call step p 0x174 (Ops.pinnedb72 (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem atb7f (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb7f :=
  stack (i := 0xb7f) (bs := [0x5b]) step p
    (Ops.pinnedb7f (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .pop 0x5b (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb80 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb80 :=
  stack (i := 0xb80) (bs := [0x41,0x5c]) step p
    (Ops.pinnedb80 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5c (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb82 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb82 :=
  stack (i := 0xb82) (bs := [0x41,0x5d]) step p
    (Ops.pinnedb82 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5d (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb84 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb84 :=
  stack (i := 0xb84) (bs := [0x41,0x5e]) step p
    (Ops.pinnedb84 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5e (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb86 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb86 :=
  stack (i := 0xb86) (bs := [0x41,0x5f]) step p
    (Ops.pinnedb86 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .popRex 0x41 0x5f (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem atb88 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xb88 :=
  stack (i := 0xb88) (bs := [0x5d]) step p
    (Ops.pinnedb88 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
