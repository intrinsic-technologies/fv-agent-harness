import Harness.Proofs.ProcessTransportProtectedFields

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}

theorem sequenceBytes (p : At s 0x579) (r : TxSpace s) :
    ∃ t, At t 0x59b ∧ FieldRun s t (txf+38) (be32 (gpr s 2).toNat) ∧ Keep s t [1] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op579 p.wide) 0x57b 1
    ((dword s 2).setWidth 64) (pinned579 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op57b p.wide) 0x57e 1
    ((dword a 1 >>> 24).setWidth 64) (pinned57b p.wide) pa.ip rfl rfl
  have rb := r.same pb.mem
  have wc := rb 38 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op57e p.wide) pb.toAt 0x584 (txf+38)
    ((gpr b 1).setWidth 8) wc (by decide) (pinned57e p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have va : dword a 1 = dword s 2 := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have first := (putField sc).before pb
  have bv : (gpr b 1).setWidth 8 = shiftedByte (gpr s 2) 24 := by rw [gb,va]; rfl
  rw [bv] at first
  obtain ⟨d,pd,gd⟩ := (DepthPath.start (top := 0) pc).edit (op := op584 p.wide) 0x586 1
    ((dword c 2).setWidth 64) (pinned584 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op586 p.wide) 0x589 1
    ((dword d 1 >>> 16).setWidth 64) (pinned586 p.wide) pd.ip rfl rfl
  have re := (r.move first.delta).same pe.mem
  have wf := re 39 1 (by decide)
  obtain ⟨f,pf,sf⟩ := packetStore (op := op589 p.wide) pe.toAt 0x58f (txf+39)
    ((gpr e 1).setWidth 8) wf (by decide) (pinned589 p.wide) ⟨pe.ip,wf⟩ rfl rfl
  have cv : gpr c 2 = gpr s 2 := by rw [sc.regs,gb,ga]; rfl
  have vd : dword d 1 = dword c 2 := by unfold dword; rw [gd]; exact CoreTransfer.low32 _
  have second := (putField sf).before pe
  have ev : (gpr e 1).setWidth 8 = shiftedByte (gpr s 2) 16 := by
    rw [ge,vd,dword,cv]; rfl
  rw [ev] at second
  have wg := sf.change.write (re 40 1 (by decide))
  obtain ⟨g,pg,sg⟩ := packetStore (op := op58f p.wide) pf 0x595 (txf+40)
    ((gpr f 2).extractLsb' 8 8) wg (by decide) (pinned58f p.wide) ⟨pf.ip,wg⟩ rfl rfl
  have wt := sg.change.write (sf.change.write (re 41 1 (by decide)))
  obtain ⟨t,pt,st⟩ := packetStore (op := op595 p.wide) pg 0x59b (txf+41)
    ((gpr g 2).setWidth 8) wt (by decide) (pinned595 p.wide) ⟨pg.ip,wt⟩ rfl rfl
  have st' := st
  rw [sg.regs] at st'
  have low := putPair (gpr f 2) sg st' (by decide)
  have fv : gpr f 2 = gpr s 2 := by rw [sf.regs,ge,gd]; exact cv
  rw [fv] at low
  have high := first.append second (by rw [little_length]; decide)
  have both := high.append low (by rw [List.length_append,little_length,little_length]; decide)
  rw [fourBytes] at both
  refine ⟨t,pt,both,?_⟩
  intro k free
  simp only [List.mem_singleton] at free
  rw [st.regs,sg.regs,sf.regs,ge,gd,sc.regs,gb,ga]
  simp only [setReg,free,ite_false]

theorem ackBytes (p : At s 0x5aa) (r : TxSpace s) :
    ∃ t, At t 0x5ce ∧ FieldRun s t (txf+42) (be32 (gpr s 1).toNat) ∧ Keep s t [7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op5aa p.wide) 0x5ac 7
    ((dword s 1).setWidth 64) (pinned5aa p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op5ac p.wide) 0x5af 7
    ((dword a 7 >>> 24).setWidth 64) (pinned5ac p.wide) pa.ip rfl rfl
  have rb := r.same pb.mem
  have wc := rb 42 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op5af p.wide) pb.toAt 0x5b6 (txf+42)
    ((gpr b 7).setWidth 8) wc (by decide) (pinned5af p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have va : dword a 7 = dword s 1 := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have first := (putField sc).before pb
  have bv : (gpr b 7).setWidth 8 = shiftedByte (gpr s 1) 24 := by rw [gb,va]; rfl
  rw [bv] at first
  obtain ⟨d,pd,gd⟩ := (DepthPath.start (top := 0) pc).edit (op := op5b6 p.wide) 0x5b8 7
    ((dword c 1).setWidth 64) (pinned5b6 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op5b8 p.wide) 0x5bb 7
    ((dword d 7 >>> 16).setWidth 64) (pinned5b8 p.wide) pd.ip rfl rfl
  have re := (r.move first.delta).same pe.mem
  have wf := re 43 1 (by decide)
  obtain ⟨f,pf,sf⟩ := packetStore (op := op5bb p.wide) pe.toAt 0x5c2 (txf+43)
    ((gpr e 7).setWidth 8) wf (by decide) (pinned5bb p.wide) ⟨pe.ip,wf⟩ rfl rfl
  have cv : gpr c 1 = gpr s 1 := by rw [sc.regs,gb,ga]; rfl
  have vd : dword d 7 = dword c 1 := by unfold dword; rw [gd]; exact CoreTransfer.low32 _
  have second := (putField sf).before pe
  have ev : (gpr e 7).setWidth 8 = shiftedByte (gpr s 1) 16 := by
    rw [ge,vd,dword,cv]; rfl
  rw [ev] at second
  have wg := sf.change.write (re 44 1 (by decide))
  obtain ⟨g,pg,sg⟩ := packetStore (op := op5c2 p.wide) pf 0x5c8 (txf+44)
    ((gpr f 1).extractLsb' 8 8) wg (by decide) (pinned5c2 p.wide) ⟨pf.ip,wg⟩ rfl rfl
  have wt := sg.change.write (sf.change.write (re 45 1 (by decide)))
  obtain ⟨t,pt,st⟩ := packetStore (op := op5c8 p.wide) pg 0x5ce (txf+45)
    ((gpr g 1).setWidth 8) wt (by decide) (pinned5c8 p.wide) ⟨pg.ip,wt⟩ rfl rfl
  have st' := st
  rw [sg.regs] at st'
  have low := putPair (gpr f 1) sg st' (by decide)
  have fv : gpr f 1 = gpr s 1 := by rw [sf.regs,ge,gd]; exact cv
  rw [fv] at low
  have high := first.append second (by rw [little_length]; decide)
  have both := high.append low (by rw [List.length_append,little_length,little_length]; decide)
  rw [fourBytes] at both
  refine ⟨t,pt,both,?_⟩
  intro k free
  simp only [List.mem_singleton] at free
  rw [st.regs,sg.regs,sf.regs,ge,gd,sc.regs,gb,ga]
  simp only [setReg,free,ite_false]

variable {cfg : FilterConfig} {h : Stamp}

theorem destinationPort (p : At s 0x563) (r : TxSpace s) (route : SendRoute s cfg)
    (read : DataReadable s (config+20) 2) :
    ∃ t, At t 0x576 ∧ FieldRun s t (txf+36) (be16 cfg.providerPort.toNat) ∧ Keep s t [1] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op563 p.wide) 0x56a 1
    ((memLoad s.external (config+20) 16).setWidth 64) (pinned563 p.wide) ⟨p.ip,read⟩ rfl rfl
  have ra := r.same pa.mem
  have wb := ra 36 1 (by decide)
  obtain ⟨b,pb,sb⟩ := packetStore (op := op56a p.wide) pa.toAt 0x570 (txf+36)
    ((gpr a 1).extractLsb' 8 8) wb (by decide) (pinned56a p.wide) ⟨pa.ip,wb⟩ rfl rfl
  have wt := sb.change.write (ra 37 1 (by decide))
  obtain ⟨t,pt,st⟩ := packetStore (op := op570 p.wide) pb 0x576 (txf+37)
    ((gpr b 1).setWidth 8) wt (by decide) (pinned570 p.wide) ⟨pb.ip,wt⟩ rfl rfl
  rw [sb.regs] at st
  have v : (gpr a 1).toNat = cfg.providerPort.toNat := by
    simp only [ga,setReg,ite_true,route.port,BitVec.toNat_setWidth,UInt16.toNat_toBitVec]
    have := cfg.providerPort.toBitVec.isLt
    rw [UInt16.toNat_toBitVec] at this
    omega
  have w := (putPair (gpr a 1) sb st (by decide)).before pa
  rw [v] at w
  refine ⟨t,pt,w,?_⟩
  intro j free
  simp only [List.mem_singleton] at free
  rw [st.regs,sb.regs,ga,setReg,ite_eq_right free]

theorem writeSequence (p : At s 0x576) (r : TxSpace s)
    (read : DataReadable s (localAt (gpr s 5) 52) 4)
    (seq : memLoad s.external (localAt (gpr s 5) 52) 32 = BitVec.ofNat 32 h.seq) :
    ∃ t, At t 0x59b ∧ FieldRun s t (txf+38) (be32 h.seq) ∧ Keep s t [1,2] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op576 p.wide) 0x579 2
    ((memLoad s.external (localAt (gpr s 5) 52) 32).setWidth 64) (pinned576 p.wide)
    ⟨p.ip,read⟩ rfl rfl
  obtain ⟨t,pt,w,k⟩ := sequenceBytes pa.toAt (r.same pa.mem)
  simp only [ga,setReg,ite_true,seq,numberBytes] at w
  refine ⟨t,pt,w.before pa,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa using free.1),ga,setReg,ite_eq_right free.2]

theorem writeAck (p : At s 0x59b) (r : TxSpace s)
    (read : DataReadable s rcvNext 4)
    (flags : dword s 13 = h.flags.toBitVec.setWidth 32)
    (ack : BitVec.ofNat 32 h.ack =
      if h.flags &&& 16 = 0 then 0 else memLoad s.external rcvNext 32) :
    ∃ t, At t 0x5ce ∧ FieldRun s t (txf+42) (be32 h.ack) ∧ Keep s t [1,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op59b p.wide) 0x59e 1
    ((dword s 13).setWidth 64) (pinned59b p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op59e p.wide) 0x5a1 1
    ((dword a 1 <<< 27).setWidth 64) (pinned59e p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op5a1 p.wide) 0x5a4 1
    (((dword b 1).sshiftRight 31).setWidth 64) (pinned5a1 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op5a4 p.wide) 0x5aa 1
    ((dword c 1 &&& memLoad c.external rcvNext 32).setWidth 64)
    (pinned5a4 p.wide) ⟨pc.ip,(Binary.Change.still (lo := 0) (hi := 0) pc.mem).read read⟩ rfl rfl
  have va : dword a 1 = dword s 13 := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have vb : dword b 1 = dword a 1 <<< 27 := by unfold dword; rw [gb]; exact CoreTransfer.low32 _
  have vc : dword c 1 = (dword b 1).sshiftRight 31 := by
    unfold dword; rw [gc]; exact CoreTransfer.low32 _
  obtain ⟨t,pt,w,k⟩ := ackBytes pd.toAt (r.same pd.mem)
  simp only [gd,setReg,ite_true,vc,vb,va,flags,pc.mem,maskedAck,← ack,numberBytes] at w
  refine ⟨t,pt,w.before pd,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [k j (by simpa using free.2),gd,gc,gb,ga]
  simp only [setReg,free.1,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
