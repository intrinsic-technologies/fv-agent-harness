import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceMainDecisions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s : X86.State σ}

private theorem postEdge {i : Nat} {op : ToolsArgs.Instruction σ}
    (here : At s i) (j : Nat) (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dst : (op.effect s).rip = pcAt j)
    (empty : (op.effect s).writes = []) (safe : SafeEdge i (pcAt j))
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertStep s t ∧ CertPath s t j ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,ready,effect,memory⟩ := Ops.advance (i := op) pin here.mapped here.ready pre
  have target := effect.rip.trans dst
  have edge : CertStep s t :=
    .ofStep here op pre pin lo (by rw [target]; exact safe) step off site
  rw [empty] at memory
  refine ⟨t,edge,(CertPath.start here).next edge ready target memory,?_,effect⟩
  exact funext fun reg => effect.agrees.agree (.reg reg) (by
    cases flags : (op.effect s).flags <;> simp [Effect.components,empty,flags]) rfl

theorem postTest [DataModel σ] (here : At s 0x4aed) :
    ∃ a v, CertStep s a ∧ At a 0x4aef ∧ CertStep a v ∧
      CertPath s v (if (dword s 0).toNat = 0 then 0x4bf6 else 0x4af5) ∧ gpr v = gpr s := by
  obtain ⟨a,test,pa,ga,flags⟩ := postEdge (op := op4aed here.wide) here 0x4aef
    (pinned4aed here.wide) here.ip rfl rfl (by decide)
  obtain ⟨v,jump,pv,gv,_⟩ := postEdge (op := op4aef here.wide) pa.toAt
    (if cond a 4 then 0x4bf6 else 0x4af5) (pinned4aef here.wide) pa.ip
    (by change (if cond a 4 then pcAt 0x4bf6 else pcAt 0x4af5) = _
        cases cond a 4 <;> rfl) rfl (by split <;> decide)
  have zero : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) :=
    flags.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,zero,BitVec.and_self] at pv
  have eq : (dword s 0 == 0) = true ↔ (dword s 0).toNat = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj]; rfl
  simp only [eq] at pv
  exact ⟨a,v,test,pa.toAt,jump,pa.join pv,gv.trans ga⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
