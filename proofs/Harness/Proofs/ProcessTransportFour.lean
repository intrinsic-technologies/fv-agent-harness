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

def shiftedByte (x : Word) (n : Nat) : BitVec 8 :=
  (((x.setWidth 32 >>> n).setWidth 64).setWidth 8)

theorem fourBytes (x : Word) :
    little (shiftedByte x 24) ++ little (shiftedByte x 16) ++ be16 x.toNat =
      be32 x.toNat := by
  rw [be32]
  congr 1
  rw [little8,little8,List.cons_append,List.nil_append,be16]
  unfold shiftedByte
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  congr 1
  · apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  · congr 1
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}

theorem sequenceBytes (p : At s 0x579) (r : TxSpace s) :
    ∃ t, At t 0x59b ∧ Placed s t (txf+38) (be32 (gpr s 2).toNat) ∧ Keep s t [1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op579 p.wide) 0x57b 1
    ((dword s 2).setWidth 64) (pinned579 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op57b p.wide) 0x57e 1
    ((dword a 1 >>> 24).setWidth 64) (pinned57b p.wide) pa.ip rfl rfl
  have rb := r.same pb.mem
  have wc := rb 38 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op57e p.wide) pb.toAt 0x584 (txf+38)
    ((gpr b 1).setWidth 8) wc (by decide) (pinned57e p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have va : dword a 1 = dword s 2 := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have first := (placed sc).before pb
  have bv : (gpr b 1).setWidth 8 = shiftedByte (gpr s 2) 24 := by rw [gb,va]; rfl
  rw [bv] at first
  obtain ⟨d,pd,gd⟩ := (CertPath.start pc).edit (op := op584 p.wide) 0x586 1
    ((dword c 2).setWidth 64) (pinned584 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op586 p.wide) 0x589 1
    ((dword d 1 >>> 16).setWidth 64) (pinned586 p.wide) pd.ip rfl rfl
  have re := (r.move first.delta).same pe.mem
  have wf := re 39 1 (by decide)
  obtain ⟨f,pf,sf⟩ := packetStore (op := op589 p.wide) pe.toAt 0x58f (txf+39)
    ((gpr e 1).setWidth 8) wf (by decide) (pinned589 p.wide) ⟨pe.ip,wf⟩ rfl rfl
  have cv : gpr c 2 = gpr s 2 := by rw [sc.regs,gb,ga]; rfl
  have vd : dword d 1 = dword c 2 := by unfold dword; rw [gd]; exact CoreTransfer.low32 _
  have second := (placed sf).before pe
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
  have low := putShort (gpr f 2) sg st' (by decide)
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
    ∃ t, At t 0x5ce ∧ Placed s t (txf+42) (be32 (gpr s 1).toNat) ∧ Keep s t [7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op5aa p.wide) 0x5ac 7
    ((dword s 1).setWidth 64) (pinned5aa p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op5ac p.wide) 0x5af 7
    ((dword a 7 >>> 24).setWidth 64) (pinned5ac p.wide) pa.ip rfl rfl
  have rb := r.same pb.mem
  have wc := rb 42 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op5af p.wide) pb.toAt 0x5b6 (txf+42)
    ((gpr b 7).setWidth 8) wc (by decide) (pinned5af p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have va : dword a 7 = dword s 1 := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have first := (placed sc).before pb
  have bv : (gpr b 7).setWidth 8 = shiftedByte (gpr s 1) 24 := by rw [gb,va]; rfl
  rw [bv] at first
  obtain ⟨d,pd,gd⟩ := (CertPath.start pc).edit (op := op5b6 p.wide) 0x5b8 7
    ((dword c 1).setWidth 64) (pinned5b6 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op5b8 p.wide) 0x5bb 7
    ((dword d 7 >>> 16).setWidth 64) (pinned5b8 p.wide) pd.ip rfl rfl
  have re := (r.move first.delta).same pe.mem
  have wf := re 43 1 (by decide)
  obtain ⟨f,pf,sf⟩ := packetStore (op := op5bb p.wide) pe.toAt 0x5c2 (txf+43)
    ((gpr e 7).setWidth 8) wf (by decide) (pinned5bb p.wide) ⟨pe.ip,wf⟩ rfl rfl
  have cv : gpr c 1 = gpr s 1 := by rw [sc.regs,gb,ga]; rfl
  have vd : dword d 7 = dword c 1 := by unfold dword; rw [gd]; exact CoreTransfer.low32 _
  have second := (placed sf).before pe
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
  have low := putShort (gpr f 1) sg st' (by decide)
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport
