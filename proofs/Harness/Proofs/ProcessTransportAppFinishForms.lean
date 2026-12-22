import Harness.Proofs.ProcessTransportAppFinishSites
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotStoreForms

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure AppFinishSteps : Prop where
  move : RegMove.Transport
  alu : RegAluSteps
  logic : RegLogicSteps
  stack : StackStep
  call : CallRelStep
  ret : RetStep
  branch : JccRel8Step
  skip : JccRel32Step
  byte : ReadAlu.CmpM8Imm8
  deadline : ReadAlu.CmpR64M64
  store : StoreSteps

namespace AppFinishSteps

variable {r : KernelRun} {k t i : Nat}

private theorem empty {known : Nat → Bool} (mask : liveOut i = 0) :
    ∀ bit, (liveOut i).getLsbD bit = true → known bit = true := by
  rw [mask]
  exact FlagSet.empty _

private theorem one {known : Nat → Bool} {n : Nat}
    (mask : liveOut i = (1#64 <<< n)) (ok : known n = true) :
    ∀ bit, (liveOut i).getLsbD bit = true → known bit = true := by
  rw [mask]
  exact FlagSet.single ok

private theorem relative (q : AppFinishSteps) (p : Horizon r k t)
    (disp : BitVec 32) (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (access : siteAccess i = .push := by rfl)
    (bound : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have span : OperandBytes s (pushAddr s) 8 := operand
  have out := q.call (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) disp
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact bound) ⟨rfl, span.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (empty mask)

private theorem register (q : AppFinishSteps) (p : Horizon r k t)
    {raw : List UInt8} (form : RegMove.Bytes raw) (pin : Slice image i raw)
    (size : siteLength i = raw.length := by rfl)
    (mask : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := q.move form (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty mask)

private theorem at181f (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x181f := by
  intro j s u bytes h
  have pin : Slice image 0x181f [0x80, 0x3d, 0x06, 0xe9, 0x05, 0x00, 0x01] :=
    Ops.pinned181f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5e906).addr s (pcAt 0x181f + 7)) 1 := h.operand
  have out := q.byte (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x5e906) (by decide) (by decide) (by decide) 0x1
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (one (n := 6) (by decide) rfl)

private theorem at1826 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1826 := by
  intro j s u bytes h
  have pin : Slice image 0x1826 [0x0f, 0x85, 0x9f, 0x00, 0x00, 0x00] :=
    Ops.pinned1826 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := q.skip (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x9f reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at182c (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x182c := by
  intro j s u bytes h
  have pin : Slice image 0x182c [0x55] :=
    Ops.pinned182c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := q.stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at182d (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x182d :=
  register q p (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))
    (Ops.pinned182d (σ := Slot.Mem) (by decide))

private theorem at1830 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1830 := by
  intro j s u bytes h
  have pin : Slice image 0x1830 [0x53] :=
    Ops.pinned1830 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := q.stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x53 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at1831 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1831 := by
  intro j s u bytes h
  have pin : Slice image 0x1831 [0x50] :=
    Ops.pinned1831 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := q.stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x50 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at1832 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1832 := by
  intro j s u bytes h
  have pin : Slice image 0x1832 [0x80, 0x3d, 0xef, 0xe8, 0x05, 0x00, 0x01] :=
    Ops.pinned1832 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5e8ef).addr s (pcAt 0x1832 + 7)) 1 := h.operand
  have out := q.byte (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x5e8ef) (by decide) (by decide) (by decide) 0x1
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (one (n := 6) (by decide) rfl)

private theorem at1839 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1839 := by
  intro j s u bytes h
  have pin : Slice image 0x1839 [0x75, 0x28] :=
    Ops.pinned1839 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := q.branch (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x28 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at183b (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x183b :=
  relative q p 0xffffe924 (Ops.pinned183b (σ := Slot.Mem) (by decide))

private theorem at1840 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1840 := by
  intro j s u bytes h
  have pin : Slice image 0x1840 [0x48, 0x85, 0xc0] :=
    Ops.pinned1840 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := q.logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xc0 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (one (n := 6) (by decide) rfl)

private theorem at1843 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1843 := by
  intro j s u bytes h
  have pin : Slice image 0x1843 [0x74, 0x1e] :=
    Ops.pinned1843 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 4 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := q.branch (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x1e reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at1845 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1845 := by
  intro j s u bytes h
  have pin : Slice image 0x1845 [0x48, 0x3b, 0x05, 0xcc, 0xe8, 0x05, 0x00] :=
    Ops.pinned1845 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5e8cc).addr s (pcAt 0x1845 + 7)) 8 := h.operand
  have out := q.deadline (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5e8cc) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (one (n := 0) (by decide) rfl)

private theorem at184c (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x184c := by
  intro j s u bytes h
  have pin : Slice image 0x184c [0x73, 0x15] :=
    Ops.pinned184c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 3 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := q.branch (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 0x15 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at184e (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x184e := by
  intro j s u bytes h
  have pin : Slice image 0x184e [0x48, 0x3b, 0x05, 0xcb, 0xe8, 0x05, 0x00] :=
    Ops.pinned184e (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5e8cb).addr s (pcAt 0x184e + 7)) 8 := h.operand
  have out := q.deadline (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5e8cb) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (one (n := 0) (by decide) rfl)

private theorem at1855 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1855 := by
  intro j s u bytes h
  have pin : Slice image 0x1855 [0x73, 0x0c] :=
    Ops.pinned1855 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 3 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := q.branch (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 0xc reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at1857 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1857 :=
  register q p (.lea_r64 0x48 (by decide) 7 (.rip 0x15e8d2) (by decide) (by decide) (by decide))
    (Ops.pinned1857 (σ := Slot.Mem) (by decide))

private theorem at185e (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x185e :=
  relative q p 0x1cb50 (Ops.pinned185e (σ := Slot.Mem) (by decide))

private theorem at1863 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1863 := by
  intro j s u bytes h
  have pin : Slice image 0x1863 [0xc6, 0x05, 0xbe, 0xe8, 0x05, 0x00, 0x00] :=
    Ops.pinned1863 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5e8be).addr s (pcAt 0x1863 + 7)) 1 := h.operand
  have out := q.store (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_imm8 (.rip 0x5e8be) (by decide) (by decide) (by decide) 0x0)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at186a (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x186a := by
  intro j s u bytes h
  have pin : Slice image 0x186a [0x80, 0x3d, 0x07, 0xee, 0x15, 0x00, 0x01] :=
    Ops.pinned186a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x15ee07).addr s (pcAt 0x186a + 7)) 1 := h.operand
  have out := q.byte (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x15ee07) (by decide) (by decide) (by decide) 0x1
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (one (n := 6) (by decide) rfl)

private theorem at1871 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1871 := by
  intro j s u bytes h
  have pin : Slice image 0x1871 [0x75, 0x05] :=
    Ops.pinned1871 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) 5 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := q.branch (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x5 reads (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at1878 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1878 := by
  intro j s u bytes h
  have pin : Slice image 0x1878 [0x31, 0xdb] :=
    Ops.pinned1878 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := q.logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xdb (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at187a (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x187a := by
  intro j s u bytes h
  have pin : Slice image 0x187a [0x88, 0x1d, 0xf8, 0xed, 0x15, 0x00] :=
    Ops.pinned187a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x15edf8).addr s (pcAt 0x187a + 6)) 1 := h.operand
  have out := q.store (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_r8 3 (by decide) (.rip 0x15edf8) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at1880 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1880 :=
  register q p (.lea_r64 0x48 (by decide) 7 (.rip 0x15e8a9) (by decide) (by decide) (by decide))
    (Ops.pinned1880 (σ := Slot.Mem) (by decide))

private theorem at1887 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1887 :=
  relative q p 0x1d8fd (Ops.pinned1887 (σ := Slot.Mem) (by decide))

private theorem at188c (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x188c :=
  register q p (.lea_r64 0x48 (by decide) 7 (.rip 0x15ea2d) (by decide) (by decide) (by decide))
    (Ops.pinned188c (σ := Slot.Mem) (by decide))

private theorem at1893 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1893 :=
  relative q p 0x1da8c (Ops.pinned1893 (σ := Slot.Mem) (by decide))

private theorem at1898 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x1898 :=
  register q p (.lea_r64 0x48 (by decide) 7 (.rip 0x15eaf1) (by decide) (by decide) (by decide))
    (Ops.pinned1898 (σ := Slot.Mem) (by decide))

private theorem at189f (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x189f :=
  relative q p 0x24862 (Ops.pinned189f (σ := Slot.Mem) (by decide))

private theorem at18a4 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18a4 :=
  relative q p 0x13e8e (Ops.pinned18a4 (σ := Slot.Mem) (by decide))

private theorem at18a9 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18a9 :=
  relative q p 0xfae2 (Ops.pinned18a9 (σ := Slot.Mem) (by decide))

private theorem at18ae (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18ae :=
  register q p (.lea_r64 0x48 (by decide) 7 (.rip 0x5e87b) (by decide) (by decide) (by decide))
    (Ops.pinned18ae (σ := Slot.Mem) (by decide))

private theorem at18b5 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18b5 :=
  register q p (.mov_r32_imm32 0xbe (by decide) 0x100000)
    (Ops.pinned18b5 (σ := Slot.Mem) (by decide))

private theorem at18ba (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18ba :=
  relative q p 0x10a05 (Ops.pinned18ba (σ := Slot.Mem) (by decide))

private theorem at18bf (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18bf := by
  intro j s u bytes h
  have pin : Slice image 0x18bf [0x88, 0x1d, 0x67, 0xe8, 0x05, 0x00] :=
    Ops.pinned18bf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5e867).addr s (pcAt 0x18bf + 6)) 1 := h.operand
  have out := q.store (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_r8 3 (by decide) (.rip 0x5e867) (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at18c5 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18c5 := by
  intro j s u bytes h
  have pin : Slice image 0x18c5 [0x48, 0x83, 0xc4, 0x08] :=
    Ops.pinned18c5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := q.alu (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at18c9 (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18c9 := by
  intro j s u bytes h
  have pin : Slice image 0x18c9 [0x5b] :=
    Ops.pinned18c9 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := q.stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5b (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at18ca (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18ca := by
  intro j s u bytes h
  have pin : Slice image 0x18ca [0x5d] :=
    Ops.pinned18ca (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := q.stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem at18cb (q : AppFinishSteps) (p : Horizon r k t) : ExecutesSite r t 0x18cb := by
  intro j s u bytes h
  have pin : Slice image 0x18cb [0xc3] :=
    Ops.pinned18cb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := q.ret (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out (empty (by decide))

private theorem before (q : AppFinishSteps) (p : Horizon r k t) :
    SiteRange r t 0x181f 0x1873 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x1826) (at181f q p) (by decide +kernel))
          (SiteRange.one (b := 0x182c) (at1826 q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x182d) (at182c q p) (by decide +kernel))
          (SiteRange.join
            (SiteRange.one (b := 0x1830) (at182d q p) (by decide +kernel))
            (SiteRange.one (b := 0x1831) (at1830 q p) (by decide +kernel)))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x1832) (at1831 q p) (by decide +kernel))
          (SiteRange.one (b := 0x1839) (at1832 q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x183b) (at1839 q p) (by decide +kernel))
          (SiteRange.join
            (SiteRange.one (b := 0x1840) (at183b q p) (by decide +kernel))
            (SiteRange.one (b := 0x1843) (at1840 q p) (by decide +kernel))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x1845) (at1843 q p) (by decide +kernel))
          (SiteRange.one (b := 0x184c) (at1845 q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x184e) (at184c q p) (by decide +kernel))
          (SiteRange.join
            (SiteRange.one (b := 0x1855) (at184e q p) (by decide +kernel))
            (SiteRange.one (b := 0x1857) (at1855 q p) (by decide +kernel)))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x185e) (at1857 q p) (by decide +kernel))
          (SiteRange.one (b := 0x1863) (at185e q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x186a) (at1863 q p) (by decide +kernel))
          (SiteRange.join
            (SiteRange.one (b := 0x1871) (at186a q p) (by decide +kernel))
            (SiteRange.one (b := 0x1873) (at1871 q p) (by decide +kernel)))))))

private theorem resume (q : AppFinishSteps) (p : Horizon r k t) :
    SiteRange r t 0x1878 0x18cc :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x187a) (at1878 q p) (by decide +kernel))
          (SiteRange.one (b := 0x1880) (at187a q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x1887) (at1880 q p) (by decide +kernel))
          (SiteRange.one (b := 0x188c) (at1887 q p) (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x1893) (at188c q p) (by decide +kernel))
          (SiteRange.one (b := 0x1898) (at1893 q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x189f) (at1898 q p) (by decide +kernel))
          (SiteRange.join
            (SiteRange.one (b := 0x18a4) (at189f q p) (by decide +kernel))
            (SiteRange.one (b := 0x18a9) (at18a4 q p) (by decide +kernel))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x18ae) (at18a9 q p) (by decide +kernel))
          (SiteRange.one (b := 0x18b5) (at18ae q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x18ba) (at18b5 q p) (by decide +kernel))
          (SiteRange.one (b := 0x18bf) (at18ba q p) (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x18c5) (at18bf q p) (by decide +kernel))
          (SiteRange.one (b := 0x18c9) (at18c5 q p) (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x18ca) (at18c9 q p) (by decide +kernel))
          (SiteRange.join
            (SiteRange.one (b := 0x18cb) (at18ca q p) (by decide +kernel))
            (SiteRange.one (b := 0x18cc) (at18cb q p) (by decide +kernel)))))))

theorem sites (q : AppFinishSteps) : AppFinishSites := by
  intro r k t p _
  exact ⟨before q p, resume q p⟩

end AppFinishSteps
end JobChannel.HTTPS.Agent.ServiceElf.Transport
