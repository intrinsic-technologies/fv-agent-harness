import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportConnectReset
import Harness.Proofs.ServiceElfClockAsk
import Harness.Proofs.ServiceHttpBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ} {x : Word} {ra : Word}

omit [Separate σ] in
theorem selectPort (p : At s 0x2cf) (rd : DataReadable s (gpr s 5 + (-30#64)) 2) :
    ∃ t, CertPath s t 0x2f3 ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op2cf p.wide) 0x2d3 0
    ((memLoad s.external (gpr s 5 + (-30#64)) 16).setWidth 64)
    (pinned2cf p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2d3 p.wide) 0x2d7 0
    (mergeGPR 16 (((gpr a 0).setWidth 16).rotateLeft 8) (gpr a 0))
    (pinned2d3 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2d7 p.wide) 0x2da 1
    (((gpr b 0).setWidth 16).setWidth 64) (pinned2d7 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op2da p.wide) 0x2dd 1
    ((dword c 1 >>> 7).setWidth 64) (pinned2da p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op2dd p.wide) 0x2e3 1
    ((BitVec.ofInt 32 ((dword d 1).toInt * (525#32).toInt)).setWidth 64)
    (pinned2dd p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op2e3 p.wide) 0x2e6 1
    ((dword e 1 >>> 16).setWidth 64) (pinned2e3 p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op2e6 p.wide) 0x2ec 1
    ((BitVec.ofInt 32 ((dword f 1).toInt * (16000#32).toInt)).setWidth 64)
    (pinned2e6 p.wide) pf.ip rfl rfl
  obtain ⟨h,ph,gh⟩ := pg.edit (op := op2ec p.wide) 0x2ee 0
    ((dword g 0 - dword g 1).setWidth 64) (pinned2ec p.wide) pg.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := ph.edit (op := op2ee p.wide) 0x2f3 0
    ((dword h 0 ||| 0xc000).setWidth 64) (pinned2ee p.wide) ph.ip rfl rfl
  refine ⟨t,pt,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gh,gg,gf,ge,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

omit [Separate σ] in
theorem readSequence (p : At s 0x2fa) (rd : DataReadable s (gpr s 5 + (-28#64)) 4) :
    ∃ t, CertPath s t 0x2ff ∧ Keep s t [0] ∧
      dword t 0 = bswapSpec (memLoad s.external (gpr s 5 + (-28#64)) 32) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op2fa p.wide) 0x2fd 0
    ((memLoad s.external (gpr s 5 + (-28#64)) 32).setWidth 64)
    (pinned2fa p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op2fd p.wide) 0x2ff 0
    ((bswapSpec (dword a 0)).setWidth 64) (pinned2fd p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    simp only [List.mem_singleton] at free
    rw [gt]
    simp only [setReg,free,ite_false,ga]
  · unfold dword
    rw [gt]
    simp [setReg,dword,ga]

structure SeedResult (s t : X86.State σ) : Prop where
  path : CertWalk s t
  here : At t 0x352
  regs : Keep s t [0,1]
  stores : ∃ u v, Binary.Change s u 0x10002f298 0x10002f2b8 ∧
    Binary.Change u v 0x10002e008 0x10002e00a ∧
    Binary.Change v t 0x10002f2b8 0x10002f2d8
  reset : ResetState t (bswapSpec (memLoad s.external (gpr s 5 + (-28#64)) 32))

theorem initConnection (p : At s 0x2cf) (a : ResetAccess s) (zero : gpr s 14 = 0)
    (port : DataWritable s 0x10002f298 2) (r0 : DataReadable s (gpr s 5 + (-30#64)) 2)
    (r2 : DataReadable s (gpr s 5 + (-28#64)) 4)
    (above : 0x10002f29a ≤ (gpr s 5 + (-28#64)).toNat) :
    ∃ t, SeedResult s t := by
  obtain ⟨b,pb,kb⟩ := selectPort p r0
  have w := port.of_external_eq pb.mem
  obtain ⟨c,pc,sc⟩ := packetStore pb.toAt (op := op2f3 p.wide) 0x2fa 0x10002f298
    ((gpr b 0).setWidth 16) w (by decide) (pinned2f3 p.wide) ⟨pb.ip,w⟩ rfl rfl
  have ch : Binary.Change s c 0x10002f298 0x10002f29a :=
    (Binary.Change.still pb.mem).then sc.change
  have bp : gpr c 5 = gpr s 5 := by rw [sc.regs,kb 5 (by decide)]
  obtain ⟨d,pd,kd,seq⟩ := readSequence pc (by rw [bp]; exact ch.read r2)
  have cd := ch.then (.still pd.mem)
  have keep : Keep s d [0,1] := by
    intro j free
    rw [kd j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free; simpa only [List.mem_singleton] using free.1),sc.regs,kb j free]
  obtain ⟨t,ht⟩ := resetState pd.toAt (a.move cd) ((keep 14 (by decide)).trans zero)
  obtain ⟨u,v,low,mid,high⟩ := ht.stores
  have lim := Nat.le_trans r2.low MemoryLayout.limit_le
  rw [bp,loadAbove ch _ _ above lim] at seq
  refine ⟨t,pb.walk.join ((CertWalk.one sc.cert).join (pd.walk.join ht.path)),ht.here,
    ?_,⟨u,v,(cd.expand (by decide) (by decide)).then (low.expand (by decide) (by decide)),mid,high⟩,?_⟩
  · intro j free
    rw [ht.regs,keep j free]
  · rw [← seq]; exact ht.reset

end JobChannel.HTTPS.Agent.ServiceElf.Transport
