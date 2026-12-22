import Harness.Proofs.ProcessTransportBioResult
import Harness.Proofs.ProcessTransportBioGate

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t root : X86.State σ} {env : Environment σ}
    {n : Nat} {ra : Word} {reading : Clock.Reading}

variable [DataModel σ] [StackModel σ] [Separate σ]

theorem Dispatch.finish (d : Dispatch env root s n ra reading)
    (caller : Launch.Machine.Frame root 0x1630 (n+4) [ra]) (enough : 5 ≤ n)
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra) (returned : Binary.Returned s t dataStart) :
    ∃ u, CertWalk t u ∧ Binary.Returned root u dataStart ∧ u.external = t.external ∧
      gpr u 0 = answer (gpr t 0) (gpr root 2) := by
  have p := d.point
  have dist := d.dist
  have high := stackBound caller
  have bound : (stackPtr root).toNat + 8 ≤ 2^64 :=
    Nat.le_trans caller.bank.used.1.low MemoryLayout.limit_le
  have size : (stackPtr s+8).toNat = (stackPtr s).toNat+8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have h : Launch.Machine.Frame t 0x166c 0 (saved root ra) :=
    ⟨p.next returned.delta (by decide),p.wide,returned.ready,
      returned.rip.trans p.bank.top,p.bank.pop returned.rsp returned.delta (Nat.le_refl _)⟩
  obtain ⟨b,pb,kb,result⟩ := checkResult (atFrame h)
  have sb : stackPtr b = stackPtr t := kb 4 (by decide)
  have q := afterFrame h pb sb
  obtain ⟨u,wu,r,ip,sp,mem,ans,bx,bp,r14,k⟩ := leave q limit safe
  have same := mem.trans pb.mem
  have large : dataStart ≤ (stackPtr root).toNat - 72 :=
    Nat.le_trans (by decide : dataStart ≤ floor) (by omega)
  have delta : Binary.Change root u dataStart (stackPtr root + 8).toNat := by
    rw [BitVec.toNat_add_of_lt (by change (stackPtr root).toNat+8 < 2^64; have := caller.bank.used.1.low; have big : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room; omega)]
    exact ((d.delta.expand large (Nat.le_add_right _ _)).then
      (returned.delta.expand (Nat.le_refl _) (by rw [size]; omega))).then (.still same)
  refine ⟨u,pb.walk.join wu,⟨r,ip.trans caller.bank.top.symm,
    by rw [sp,sb,returned.rsp,d.sp],?_,delta⟩,same,?_⟩
  · intro j hj
    have rest : ∀ r ∈ ([12,13,15] : List Reg), gpr u r = gpr root r := by
      intro r hr
      have disj : ∀ i ∈ ([12,13,15] : List Reg), i ∉ ([3,4,5,14] : List Reg) ∧
          i ∉ ([0,1,2] : List Reg) ∧ i ∈ preserved := by decide
      obtain ⟨h1,h2,h3⟩ := disj r hr
      rw [k r h1,kb r h2,returned.saved r h3,d.kept r hr]
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact bx
    · exact bp
    · exact rest 12 (by decide)
    · exact rest 13 (by decide)
    · exact r14
    · exact rest 15 (by decide)
  · rw [ans,result,returned.saved 3 (by decide),d.bx]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
