import Harness.Proofs.ProcessTransportRetry
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.ProcessTransportLocals

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

def byteCounter : Word := 0x10002f300
def denialCounter : Word := 0x10002f310

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a : X86.State σ} {x : Word} {lo hi : Nat}

structure CounterAccess (s : X86.State σ) (x : Word) : Prop where
  write : DataWritable s x 8
  rmw : DataModel.Accessible .Memory_Read_Modify_Write s.external x 8

theorem CounterAccess.move (h : CounterAccess s x) (d : Binary.Change s t lo hi) :
    CounterAccess t x := ⟨d.write h.write,d.rights h.rmw⟩

variable [Separate σ]

theorem incFrames (p : At s 0x722) (w : CounterAccess s txCounter) :
    ∃ t, At t 0x729 ∧ PacketStore s t 0x729 txCounter (memLoad s.external txCounter 64 + 1) :=
  packetStore (op := op722 p.wide) p 0x729 _ _ w.write (by decide)
    (pinned722 p.wide) ⟨p.ip,w.write,w.rmw⟩ rfl rfl

theorem incDenials (p : At s 0x70f) (w : CounterAccess s denialCounter) :
    ∃ t, At t 0x716 ∧ PacketStore s t 0x716 denialCounter (memLoad s.external denialCounter 64 + 1) :=
  packetStore (op := op70f p.wide) p 0x716 _ _ w.write (by decide)
    (pinned70f p.wide) ⟨p.ip,w.write,w.rmw⟩ rfl rfl

theorem addBytes (p : At s 0x729) (w : CounterAccess s byteCounter)
    (len : DataReadable s (localAt (gpr s 5) 48) 8) :
    ∃ t, At t 0x734 ∧ CertWalk s t ∧ Keep s t [0] ∧
      Binary.Change s t byteCounter.toNat (byteCounter.toNat+8) ∧
      memLoad t.external byteCounter 64 = memLoad s.external byteCounter 64 +
        memLoad s.external (localAt (gpr s 5) 48) 64 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op729 p.wide) 0x72d 0
    (memLoad s.external (localAt (gpr s 5) 48) 64) (pinned729 p.wide) ⟨p.ip,len⟩ rfl rfl
  have d : Binary.Change s a byteCounter.toNat (byteCounter.toNat+8) := .still pa.mem
  have wa := w.move d
  obtain ⟨t,pt,st⟩ := packetStore (op := op72d p.wide) pa.toAt 0x734 byteCounter
    (memLoad a.external byteCounter 64 + gpr a 0) wa.write (by decide)
    (pinned72d p.wide) ⟨pa.ip,wa.write,wa.rmw⟩ rfl rfl
  refine ⟨t,pt,pa.walk.join (.one st.cert),?_,d.then st.change,?_⟩
  · intro j ne
    simp only [List.mem_singleton] at ne
    rw [st.regs,ga]
    simp only [setReg,ne,ite_false]
  · rw [readBack st.toPutBlock (by decide) (by decide),pa.mem,ga]; rfl

theorem txCounted (p : At s 0x722) (frames : CounterAccess s txCounter)
    (bytes : CounterAccess s byteCounter) (len : DataReadable s (localAt (gpr s 5) 48) 8) :
    ∃ a t, PacketStore s a 0x729 txCounter (memLoad s.external txCounter 64 + 1) ∧
      At t 0x734 ∧ CertWalk a t ∧ Keep s t [0] ∧
      Binary.Change a t byteCounter.toNat (byteCounter.toNat+8) ∧
      memLoad t.external txCounter 64 = memLoad s.external txCounter 64 + 1 := by
  obtain ⟨a,pa,sa⟩ := incFrames p frames
  obtain ⟨t,pt,walk,kt,dt,_⟩ := addBytes pa (bytes.move sa.change)
    (by rw [sa.regs]; exact sa.change.read len)
  refine ⟨a,t,sa,pt,walk,fun j free => (kt j free).trans (congrFun sa.regs j),dt,?_⟩
  rw [loadBefore dt txCounter 64 (by decide) (by decide)]
  exact readBack sa.toPutBlock (by decide) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
