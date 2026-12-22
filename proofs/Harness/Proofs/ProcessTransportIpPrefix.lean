import Harness.Proofs.ProcessTransportShort
import Harness.Proofs.ProcessTransportSendArgs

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

def TxSpace (s : X86.State σ) : Prop :=
  ∀ (i n : Nat), i+n ≤ 1514 → DataWritable s (txf+BitVec.ofNat 64 i) n

theorem TxSpace.move (r : TxSpace s) (d : Binary.Change s t lo hi) : TxSpace t :=
  fun i n len => d.write (r i n len)

theorem TxSpace.same (r : TxSpace s) (e : t.external = s.external) : TxSpace t :=
  r.move (Binary.Change.still (lo := 0) (hi := 0) e)

def ipLengthWord (x : Word) := ((x+20).setWidth 32).setWidth 64

def prefixBytes (size id : Word) : Bytes :=
  [8,0,69,0] ++ be16 (ipLengthWord size).toNat ++ be16 id.toNat ++ [64,0,64,6] ++ [0,0]

variable [Separate σ]

theorem ipPrefix (p : At s 0x494) (r : TxSpace s) (counter : DataReadable s txCounter 8) :
    ∃ t, At t 0x4d5 ∧ Keep s t [0] ∧ Placed s t (txf+12)
      (prefixBytes (gpr s 12) (memLoad s.external txCounter 64)) := by
  have wa := r 12 4 (by decide)
  obtain ⟨a,pa,sa⟩ := packetStore (op := op494 p.wide) p 0x49e (txf+12) (0x450008#32)
    wa (by decide) (pinned494 p.wide) ⟨p.ip,wa⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := (CertPath.start pa).edit (op := op49e p.wide) 0x4a3 0
    (ipLengthWord (gpr a 12)) (pinned49e p.wide) pa.ip rfl rfl
  have rb := (r.move sa.change).same pb.mem
  have wc := rb 16 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op4a3 p.wide) pb.toAt 0x4a9 (txf+16)
    ((gpr b 0).extractLsb' 8 8) wc (by decide) (pinned4a3 p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have wd := sc.change.write (rb 17 1 (by decide))
  obtain ⟨d,pd,sd⟩ := packetStore (op := op4a9 p.wide) pc 0x4af (txf+17) ((gpr c 0).setWidth 8)
    wd (by decide) (pinned4a9 p.wide) ⟨pc.ip,wd⟩ rfl rfl
  have first : Placed s a (txf+12) [8,0,69,0] := placed sa
  have len : Placed b d (txf+16) (be16 (ipLengthWord (gpr s 12)).toNat) := by
    have sd' := sd
    rw [sc.regs] at sd'
    have val := putShort (gpr b 0) sc sd' (by decide)
    rw [gb,sa.regs] at val
    exact val
  have initial := (first.after pb).append len (by decide)
  have rd := r.move initial.delta
  have re := initial.delta.read counter
  obtain ⟨e,pe,ge⟩ := (CertPath.start pd).edit (op := op4af p.wide) 0x4b6 0
    (memLoad d.external txCounter 64) (pinned4af p.wide) ⟨pd.ip,re⟩ rfl rfl
  have room := rd.same pe.mem
  have wf := room 18 1 (by decide)
  obtain ⟨f,pf,sf⟩ := packetStore (op := op4b6 p.wide) pe.toAt 0x4bc (txf+18)
    ((gpr e 0).extractLsb' 8 8) wf (by decide) (pinned4b6 p.wide) ⟨pe.ip,wf⟩ rfl rfl
  have wg := sf.change.write (room 19 1 (by decide))
  obtain ⟨g,pg,sg⟩ := packetStore (op := op4bc p.wide) pf 0x4c2 (txf+19) ((gpr f 0).setWidth 8)
    wg (by decide) (pinned4bc p.wide) ⟨pf.ip,wg⟩ rfl rfl
  have ident : Placed e g (txf+18) (be16 (memLoad s.external txCounter 64).toNat) := by
    have sg' := sg
    rw [sf.regs] at sg'
    have val := putShort (gpr e 0) sf sg' (by decide)
    rw [ge,loadBefore initial.delta txCounter 64 (by decide) (by decide)] at val
    exact val
  have all := (initial.after pe).append ident (by change (txf+18).toNat = (txf+12).toNat+6; decide)
  have wh := all.delta.write (r 20 4 (by decide))
  obtain ⟨h,ph,sh⟩ := packetStore (op := op4c2 p.wide) pg 0x4cc (txf+20) (0x6400040#32)
    wh (by decide) (pinned4c2 p.wide) ⟨pg.ip,wh⟩ rfl rfl
  have wt := sh.change.write (all.delta.write (r 24 2 (by decide)))
  obtain ⟨t,pt,st⟩ := packetStore (op := op4cc p.wide) ph 0x4d5 (txf+24) (0#16)
    wt (by decide) (pinned4cc p.wide) ⟨ph.ip,wt⟩ rfl rfl
  have ctrl : Placed g h (txf+20) [64,0,64,6] := placed sh
  have blank : Placed h t (txf+24) [0,0] := placed st
  refine ⟨t,pt,?_,(all.append ctrl (by change (txf+20).toNat = (txf+12).toNat+8; decide)).append
    blank (by change (txf+24).toNat = (txf+12).toNat+12; decide)⟩
  intro j free
  simp only [List.mem_singleton] at free
  rw [st.regs,sh.regs,sg.regs,sf.regs,ge]
  simp only [setReg,free,ite_false]
  rw [sd.regs,sc.regs,gb]
  simp only [setReg,free,ite_false,sa.regs]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
