import Harness.Proofs.ProcessTransportSendWrites
import Harness.Proofs.ProcessTransportBioStack
import Harness.Proofs.ProcessTransportBioTime
import Harness.Proofs.ProcessTransportBioEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t a : X86.State σ} {i j k n : Nat} {vs : List Word} {val : Word}

structure Work (root s : X86.State σ) (i n : Nat) (vs : List Word) : Prop where
  slots : ∃ a, Kept root a ∧ Fr s i n (xsave a (pcAt 0x166c :: vs))
  depth : (stackPtr s).toNat + 56 = (stackPtr root).toNat
  high : (stackPtr root).toNat ≤ (stackPtr root + 8).toNat
  top : stackTop root = pcAt 0x166c
  writes : SendWrites root s (stackPtr root).toNat 344

theorem Work.here (h : Work root s i n vs) : At s i := by
  obtain ⟨_,_,p⟩ := h.slots
  exact atFrame p

theorem Work.begin (p : Fr root 0xc22 (n+7) (pcAt 0x166c :: vs))
    (q : CertPath root a 0xc3b) (sp : stackPtr a = stackPtr root) (kept : Kept root a)
    (save : Saves a s 0xc49 n 56 (xsave a (pcAt 0x166c :: vs))) :
    Work root s 0xc49 n vs := by
  have room := p.bank.used.1.low
  have big : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have high : (stackPtr root).toNat ≤ (stackPtr root+8).toNat := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have low := save.frame.bank.free.low
  refine ⟨⟨a,kept,save.frame⟩,by rw [save.sp,sp],high,p.bank.top,?_⟩
  have ch := save.delta
  rw [sp] at ch
  have above : 0x100060128 ≤ floor := by decide
  have dist := save.sp
  rw [sp] at dist
  exact (SendWrites.still q.mem).join
    (.stack ch (by omega) (by omega) (Nat.le_refl _))

theorem Work.next (h : Work root s i n vs) (p : At t j) (sp : stackPtr t = stackPtr s)
    (d : SendWrites s t (stackPtr s).toNat 288) :
    Work root t j n vs := by
  obtain ⟨a,keep,f⟩ := h.slots
  have depth := h.depth
  exact ⟨⟨a,keep,p.mapped,p.wide,p.ready,p.ip,f.bank.next sp d.toChange (Nat.le_refl _)⟩,
    by rw [sp]; exact depth,h.high,h.top,h.writes.join (d.expand (by omega) (by omega))⟩

theorem Work.along (h : Work root s i n vs) (p : CertPath s t j)
    (sp : stackPtr t = stackPtr s) : Work root t j n vs :=
  h.next p.toAt sp (.still p.mem)

variable [StackModel σ]

theorem Work.returnCode (h : Work root s i n vs) (p : CertPath s t 0xcdc)
    (r : gpr t = setReg (gpr s) 0 val) :
    ∃ u, CertWalk s u ∧ Binary.Returned root u Secure.dataStart ∧
      u.external = s.external ∧ gpr u 0 = val := by
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [r]; rfl
  obtain ⟨a,kept,f⟩ := (h.along p sp).slots
  obtain ⟨u,pu,w,stack,m,ans,keep⟩ := xleave f
    (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide)
  have eq : stackPtr s + 56 = stackPtr root := by
    have e := congrArg (BitVec.ofNat 64) h.depth
    simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at e
    exact e
  have mem := m.trans p.mem
  refine ⟨u,p.walk.join w,⟨pu.ready,pu.rip.trans h.top.symm,?_,
    fun a ha => (keep a ha).trans (kept a ha),
    (h.writes.toChange.then (.still mem)).expand (Nat.le_refl _) h.high⟩,
    mem,by rw [ans,r]; rfl⟩
  rw [stack,sp,← eq]
  simp only [BitVec.add_assoc]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
