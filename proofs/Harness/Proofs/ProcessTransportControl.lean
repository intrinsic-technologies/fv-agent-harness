import Harness.Proofs.ProcessTransportWindow

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP

def synMask (flags : UInt8) : Word := (flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64

theorem synFields (h : Stamp) :
    ((twice (synMask h.flags) + 20).setWidth 8 <<< 2) = h.offset.toBitVec ∧
    ((synMask h.flags).setWidth 32 == 0) = !h.syn ∧
    twice (synMask h.flags) = BitVec.ofNat 64 h.options.length := by
  have all : ∀ f : UInt8, synMask f = if f &&& 2 != 0 then 2 else 0 := by decide
  have value : synMask h.flags = if h.syn then 2 else 0 := all _
  rw [value,Stamp.offset,Stamp.options]
  cases h.syn <;> decide

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}
    {h : Stamp}

theorem writeControl (p : At s 0x5ce) (r : TxSpace s)
    (read : DataReadable s (localAt (gpr s 5) 80) 8)
    (header : memLoad s.external (localAt (gpr s 5) 80) 64 = twice (synMask h.flags) + 20)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64) :
    ∃ t, At t 0x5e2 ∧ Keep s t [1] ∧ Placed s t (txf+46) [h.offset,h.flags] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op5ce p.wide) 0x5d2 1
    (memLoad s.external (localAt (gpr s 5) 80) 64) (pinned5ce p.wide) ⟨p.ip,read⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op5d2 p.wide) 0x5d5 1
    (mergeGPR 8 ((gpr a 1).setWidth 8 <<< 2) (gpr a 1)) (pinned5d2 p.wide) pa.ip rfl rfl
  have rb := r.same pb.mem
  have wc := rb 46 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op5d5 p.wide) pb.toAt 0x5db (txf+46)
    ((gpr b 1).setWidth 8) wc (by decide) (pinned5d5 p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have wt := sc.change.write (rb 47 1 (by decide))
  obtain ⟨t,pt,st⟩ := packetStore (op := op5db p.wide) pc 0x5e2 (txf+47)
    ((gpr c 13).setWidth 8) wt (by decide) (pinned5db p.wide) ⟨pc.ip,wt⟩ rfl rfl
  have hb : (gpr b 1).setWidth 8 = h.offset.toBitVec := by
    rw [gb,ga]
    simp only [setReg,ite_true,Refine.setWidth_mergeGPR _ _ (Nat.le_refl 8) (by decide),
      BitVec.setWidth_eq,header,(synFields h).1]
  have hc : (gpr c 13).setWidth 8 = h.flags.toBitVec := by
    have v : gpr c 13 = gpr s 13 := by rw [sc.regs,gb,ga]; rfl
    rw [v,flags]
    simp
  have one := (placed sc).before pb
  have two := placed st
  have both := one.append two (by rw [little_length]; decide)
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    simp only [List.mem_singleton] at free
    rw [st.regs,sc.regs,gb,ga]
    simp only [setReg,free,ite_false]
  · have lit : ∀ x : UInt8, little x.toBitVec = [x] := by decide
    rw [hb,hc,lit,lit] at both
    exact both

theorem writeOptions (p : At s 0x610) (r : TxSpace s)
    (opt : gpr s 3 = synMask h.flags) :
    ∃ t, At t 0x61e ∧ gpr t = gpr s ∧ Placed s t (txf+54) h.options := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op610 p.wide) 0x612
    (pinned610 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op612 p.wide) 0x61e 0x614 4
    (pinned612 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 3 &&& dword s 3) == 0) := ea.flags.2.2.2.1
  have c : cond a 4 = !h.syn := by
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,opt,(synFields h).2.1]
  rw [c] at pb
  cases syn : h.syn
  · rw [syn] at pb
    refine ⟨b,pb.toAt,gb.trans ga,?_⟩
    rw [Stamp.options,syn]
    exact ⟨pb.walk,.still pb.mem,.nil,by decide⟩
  · rw [syn] at pb
    have wt := r.same pb.mem 54 4 (by decide)
    obtain ⟨t,pt,st⟩ := packetStore (op := op614 p.wide) pb.toAt 0x61e (txf+54)
      (0xb4050402#32) wt (by decide) (pinned614 p.wide) ⟨pb.ip,wt⟩ rfl rfl
    refine ⟨t,pt,st.regs.trans (gb.trans ga),?_⟩
    have result := (placed st).before pb
    rw [show little (0xb4050402#32) = [2,4,5,180] by decide] at result
    rw [Stamp.options,syn]
    exact result

end JobChannel.HTTPS.Agent.ServiceElf.Transport
