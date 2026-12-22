import Harness.Proofs.ProcessTransportSwap
import Harness.Proofs.ProcessTransportIpPrefix

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {lo hi : Nat}

theorem localAddress [Separate σ] (p : At s 0x4d5) (r : TxSpace s)
    (rd : DataReadable s (config+12) 4) :
    let x := memLoad s.external (config+12) 32
    ∃ t, At t 0x4ed ∧ Placed s t (txf+26) (be32 x.toNat) ∧
      dword t 9 = x ∧ dword t 0 = x >>> 16 ∧ Keep s t [9,0,1] := by
  let x := memLoad s.external (config+12) 32
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op4d5 p.wide) 0x4dc 9
    (x.setWidth 64) (pinned4d5 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4dc p.wide) 0x4df 0
    ((dword a 9).setWidth 64) (pinned4dc p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op4df p.wide) 0x4e2 0
    ((dword b 0 >>> 16).setWidth 64) (pinned4df p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op4e2 p.wide) 0x4e5 1
    ((dword c 9).setWidth 64) (pinned4e2 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op4e5 p.wide) 0x4e7 1
    ((bswapSpec (dword d 1)).setWidth 64) (pinned4e5 p.wide) pd.ip rfl rfl
  have w := r.same pe.mem 26 4 (by decide)
  obtain ⟨t,pt,st⟩ := packetStore (op := op4e7 p.wide) pe.toAt 0x4ed (txf+26) (dword e 1)
    w (by decide) (pinned4e7 p.wide) ⟨pe.ip,w⟩ rfl rfl
  have av : dword a 9 = x := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have bv : dword b 0 = x := by unfold dword; rw [gb,av]; exact CoreTransfer.low32 _
  have cv : dword c 9 = x := by
    have same : gpr c 9 = gpr a 9 := by rw [gc,gb]; rfl
    unfold dword
    rw [same]
    exact av
  have dv : dword d 1 = x := by unfold dword; rw [gd,cv]; exact CoreTransfer.low32 _
  have ev : dword e 1 = bswapSpec x := by unfold dword; rw [ge,dv]; exact CoreTransfer.low32 _
  have done := (placed st).before pe
  rw [ev,littleSwap] at done
  refine ⟨t,pt,done,?_,?_,?_⟩
  · unfold dword
    rw [st.regs,ge,gd]
    exact cv
  · unfold dword
    rw [st.regs,ge,gd,gc,bv]
    exact CoreTransfer.low32 _
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.regs,ge]
    simp only [setReg,free.2.2,ite_false]
    rw [gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

theorem remoteAddress [Separate σ] (p : At s 0x4ed) (r : TxSpace s)
    (rd : DataReadable s (config+16) 4) :
    let x := memLoad s.external (config+16) 32
    ∃ t, At t 0x505 ∧ Placed s t (txf+30) (be32 x.toNat) ∧
      dword t 10 = x ∧ dword t 6 = x >>> 16 ∧ Keep s t [10,6,1] := by
  let x := memLoad s.external (config+16) 32
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op4ed p.wide) 0x4f4 10
    (x.setWidth 64) (pinned4ed p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4f4 p.wide) 0x4f7 6
    ((dword a 10).setWidth 64) (pinned4f4 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op4f7 p.wide) 0x4fa 6
    ((dword b 6 >>> 16).setWidth 64) (pinned4f7 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op4fa p.wide) 0x4fd 1
    ((dword c 10).setWidth 64) (pinned4fa p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op4fd p.wide) 0x4ff 1
    ((bswapSpec (dword d 1)).setWidth 64) (pinned4fd p.wide) pd.ip rfl rfl
  have w := r.same pe.mem 30 4 (by decide)
  obtain ⟨t,pt,st⟩ := packetStore (op := op4ff p.wide) pe.toAt 0x505 (txf+30) (dword e 1)
    w (by decide) (pinned4ff p.wide) ⟨pe.ip,w⟩ rfl rfl
  have av : dword a 10 = x := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have bv : dword b 6 = x := by unfold dword; rw [gb,av]; exact CoreTransfer.low32 _
  have cv : dword c 10 = x := by
    have same : gpr c 10 = gpr a 10 := by rw [gc,gb]; rfl
    unfold dword
    rw [same]
    exact av
  have dv : dword d 1 = x := by unfold dword; rw [gd,cv]; exact CoreTransfer.low32 _
  have ev : dword e 1 = bswapSpec x := by unfold dword; rw [ge,dv]; exact CoreTransfer.low32 _
  have done := (placed st).before pe
  rw [ev,littleSwap] at done
  refine ⟨t,pt,done,?_,?_,?_⟩
  · unfold dword
    rw [st.regs,ge,gd]
    exact cv
  · unfold dword
    rw [st.regs,ge,gd,gc,bv]
    exact CoreTransfer.low32 _
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.regs,ge]
    simp only [setReg,free.2.2,ite_false]
    rw [gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

omit [DataModel σ] in
theorem ipInit (p : At s 0x505) :
    ∃ t, CertPath s t 0x50e ∧ dword t 7 = 0 ∧ gpr t 8 = -2 ∧ Keep s t [7,8] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op505 p.wide) 0x507 7
    ((dword s 7 ^^^ dword s 7).setWidth 64) (pinned505 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op507 p.wide) 0x50e 8 (-2)
    (pinned507 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt]; rfl,?_⟩
  · unfold dword
    rw [gt,ga]
    change ((dword s 7 ^^^ dword s 7).setWidth 64).setWidth 32 = _
    simp
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ga]
    simp only [setReg,free.1,free.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
