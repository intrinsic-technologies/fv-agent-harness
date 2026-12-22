import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollPorts
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem ports (p : At s 0x85e) (access : GlobalAccess s) (ip : IpSize s)
    (buf : gpr s 3 = Global.rxf) :
    ∃ t, (StablePath 0 s t 0x9aa ∨ StablePath 0 s t 0x891 ∧ TcpAt t) ∧ Keep s t [0,6] := by
  have off := ip.offset
  have src := ip.address buf 14 (by decide)
  change (gpr s 1 + (gpr s 3 <<< 0) + 14).toNat = 0x10005f910 + (gpr s 1).toNat + 14 at src
  have read : DataReadable s (gpr s 1 + (gpr s 3 <<< 0) + 14) 2 :=
    access.read (by unfold NetRange; omega)
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op85e p.wide) 0x863 0 _
    (pinned85e p.wide) ⟨p.ip,read⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op863 p.wide) 0x867 0 _
    (pinned863 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,_⟩ := pb.plain (op := op867 p.wide) 0x86e
    (pinned867 p.wide) ⟨pb.ip,(access.same pb.mem).read (x := 0x10002f294) (by decide)⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op86e p.wide) 0x9aa 0x874 5
    (pinned86e p.wide) pc.ip rfl rfl
  have kd : Keep s d [0,6] := by
    intro r free
    have ne : r ≠ 0 := by intro eq; subst r; exact free (by decide)
    rw [gd,gc,gb,ga]
    simp only [setReg,ne,ite_false]
  split at pd
  · exact ⟨d,.inl pd,kd⟩
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op874 p.wide) 0x878 6
    (gpr d 1 + (gpr d 3 <<< 0) + 0) (pinned874 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op878 p.wide) 0x87c 6 (gpr e 6 + 14)
    (pinned878 p.wide) pe.ip rfl rfl
  have pos : (gpr f 6).toNat = 0x10005f910 + (gpr s 1).toNat + 14 := by
    rw [gf,ge,kd 1 (by decide),kd 3 (by decide)]
    change ((gpr s 1 + (gpr s 3 <<< 0) + 0#64) + 14).toNat = _
    rw [BitVec.add_zero]
    exact src
  have dest : DataReadable f (gpr f 6 + 2) 2 := by
    apply (access.same pf.mem).read
    unfold NetRange
    have eq : (gpr f 6 + 2).toNat = (gpr f 6).toNat + 2 :=
      BitVec.toNat_add_of_lt (by change (gpr f 6).toNat + 2 < 2^64; omega)
    rw [eq]
    omega
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op87c p.wide) 0x880 0 _
    (pinned87c p.wide) ⟨pf.ip,dest⟩ rfl rfl
  obtain ⟨h,ph,gh⟩ := pg.edit (op := op880 p.wide) 0x884 0 _
    (pinned880 p.wide) pg.ip rfl rfl
  obtain ⟨i,pi,gi,_⟩ := ph.plain (op := op884 p.wide) 0x88b
    (pinned884 p.wide) ⟨ph.ip,(access.same ph.mem).read (x := Global.lport) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pi.branch (op := op88b p.wide) 0x9aa 0x891 5
    (pinned88b p.wide) pi.ip rfl rfl
  have keep : Keep s t [0,6] := by
    intro r free
    have ne : r ≠ 0 ∧ r ≠ 6 := by simpa using free
    rw [gt,gi,gh,gg,gf,ge]
    simp only [setReg,ne.1,ne.2,ite_false]
    exact kd r free
  split at pt
  · exact ⟨t,.inl pt,keep⟩
  refine ⟨t,.inr ⟨pt,?_,(keep 3 (by decide)).trans buf,?_⟩,keep⟩
  · constructor
    · rw [keep 1 (by decide)]; exact ip.offset
    · rw [keep 12 (by decide)]; exact ip.total
    · rw [keep 1 (by decide),keep 12 (by decide)]; exact ip.room
  · rw [keep 1 (by decide),gt,gi,gh,gg]
    exact pos

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
