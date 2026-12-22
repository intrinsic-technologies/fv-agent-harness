import Harness.Proofs.AppWalkRoute
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ServiceMainDecisions

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops ServiceElf.Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem readOnly {s : Slot.CPU} {i j : Nat} (h : At s i)
    (op : ToolsArgs.Instruction Slot.Mem) (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dst : (op.effect s).rip = pcAt j) (put : (op.effect s).writes = [])
    (edge : SafeEdge i (pcAt j)) (safe : j = 0x4aef ∨ j = 0x4af5 ∨ j = 0x4bf6)
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ u, CertPath s u j ∧ ProtectedWalk s u ∧ gpr u = gpr s ∧ (op.effect s).Holds s u := by
  obtain ⟨u,st,ready,e,mem⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at mem
  have same : u.external = s.external := mem
  have ip := e.rip.trans dst
  have step := CertStep.ofStep h op pre pin lo (by rw [ip]; exact edge) st off site
  have target : ProtectedTarget u := by
    unfold ProtectedTarget
    rw [ip]
    have miss : pcAt j ≠ pcAt 0x18cc := by rcases safe with rfl | rfl | rfl <;> decide
    refine ⟨?_,?_,fun bad => (miss bad).elim⟩ <;>
      rcases safe with rfl | rfl | rfl <;> decide
  refine ⟨u,(CertPath.start h).next step ready ip same,
    .one step (.still same) target,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem protectedTest {s : Slot.CPU} (h : At s 0x4aed) :
    ∃ u, CertPath s u (if (dword s 0).toNat = 0 then 0x4bf6 else 0x4af5) ∧
      ProtectedWalk s u ∧ gpr u = gpr s := by
  obtain ⟨a,pa,wa,ga,f⟩ := readOnly (j := 0x4aef) h (op4aed h.wide) (pinned4aed h.wide)
    h.ip rfl rfl (by decide) (.inl rfl)
  obtain ⟨t,pt,wt,gt,_⟩ := readOnly (j := if CoreTransfer.cond a 4 then 0x4bf6 else 0x4af5)
    pa.toAt (op4aef h.wide) (pinned4aef h.wide) pa.ip
    (by change (if CoreTransfer.cond a 4 then pcAt 0x4bf6 else pcAt 0x4af5) = _; split <;> rfl)
    rfl (by split <;> decide) (by split <;> decide)
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := f.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  have eq : (dword s 0 == 0) = true ↔ (dword s 0).toNat = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj]; rfl
  simp only [eq] at pt
  exact ⟨t,pa.join pt,wa.join wt,gt.trans ga⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
