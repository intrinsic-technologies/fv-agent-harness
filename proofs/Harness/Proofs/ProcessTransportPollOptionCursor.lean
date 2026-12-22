import Harness.Proofs.ProcessTransportPollBranch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

structure Scan (s : X86.State σ) : Prop where
  packet : PacketAt s
  fits : (gpr s 0).toNat + 4 ≤ (gpr s 13).toNat

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem Scan.keep (h : Scan s) (k : Keep s t [1]) : Scan t :=
  ⟨h.packet.keep k,by rw [k 0 (by decide),k 13 (by decide)]; exact h.fits⟩

theorem Scan.read (h : Scan s) (access : GlobalAccess s)
    (d : Word) (n : Nat) (fits : d.toNat + n ≤ 4) :
    DataReadable s (gpr s 6 + (gpr s 0 <<< 0) + d) n := by
  have packet : Payload (gpr s 6) (gpr s 13) (gpr s 15) := h.packet
  have pos := packet.low
  have bound := packet.limit
  have count := h.fits
  have start : (gpr s 6 + gpr s 0).toNat = (gpr s 6).toNat + (gpr s 0).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  apply access.rxRead
  rw [BitVec.shiftLeft_zero,BitVec.toNat_add_of_lt (by omega),start]
  omega

theorem startScan (p : At s 0x8f9) (packet : PacketAt s) :
    ∃ t, (CertPath s t 0x951 ∨ CertPath s t 0x904 ∧ Scan t) ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op8f9 p.wide) 0x8fd
    (pinned8f9 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op8fd p.wide) 0x951 0x8ff 2
    (pinned8fd p.wide) pa.ip rfl rfl
  have cf : cond a 2 = decide (((gpr s 13).setWidth 8).toNat < 24) := by
    rw [CoreTransfer.cond,condHolds_2]
    exact ea.flags.1
  rw [cf] at pb
  by_cases short : ((gpr s 13).setWidth 8).toNat < 24
  · rw [decide_eq_true short] at pb
    exact ⟨b,.inl pb,fun j _ => congrFun (gb.trans ga) j⟩
  rw [decide_eq_false short] at pb
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op8ff p.wide) 0x904 0 20
    (pinned8ff p.wide) pb.ip rfl rfl
  have kt : Keep s t [0] := by
    intro j ne
    rw [gt,gb,ga,setReg,ite_eq_right (by simpa using ne)]
  refine ⟨t,.inr ⟨pt,packet.keep kt,?_⟩,kt⟩
  rw [kt 13 (by decide),gt]
  change 20 + 4 ≤ (gpr s 13).toNat
  rw [BitVec.toNat_setWidth] at short
  exact Nat.le_trans (Nat.le_of_not_lt short) (Nat.mod_le _ _)

theorem advanceScan (p : At s 0x941) (h : Scan s)
    (sz : 1 ≤ (gpr s 1).toNat ∧ (gpr s 1).toNat ≤ 255) :
    ∃ t, (CertPath s t 0x951 ∨ CertPath s t 0x904 ∧ Scan t ∧
      (gpr s 0).toNat < (gpr t 0).toNat) ∧ Keep s t [0,2] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op941 p.wide) 0x945 2
    (gpr s 0 + (gpr s 1 <<< 0) + 0) (pinned941 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op945 p.wide) 0x949 2 (gpr a 2 + 4)
    (pinned945 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op949 p.wide) 0x94c 0 (gpr b 0 + gpr b 1)
    (pinned949 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op94c p.wide) 0x94f
    (pinned94c p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op94f p.wide) 0x904 0x951 6
    (pinned94f p.wide) pd.ip rfl rfl
  have keep : Keep s t [0,2] := by
    intro r free
    have ne : r ≠ 0 ∧ r ≠ 2 := by simpa using free
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,ne.1,ne.2,ite_false]
  have packet : Payload (gpr s 6) (gpr s 13) (gpr s 15) := h.packet
  have limit := packet.limit
  have count := h.fits
  have next : (gpr t 0).toNat = (gpr s 0).toNat + (gpr s 1).toNat := by
    rw [gt,gd,gc,gb,ga]
    change (gpr s 0 + gpr s 1).toNat = _
    exact BitVec.toNat_add_of_lt (by omega)
  have check : (gpr c 2).toNat = (gpr t 0).toNat + 4 := by
    have eq : gpr c 2 = gpr t 0 + 4 := by
      rw [gt,gd,gc,gb,ga,BitVec.shiftLeft_zero]
      change gpr s 0 + gpr s 1 + 0#64 + 4 = gpr s 0 + gpr s 1 + 4
      rw [BitVec.add_zero]
    rw [eq]
    exact BitVec.toNat_add_of_lt (by change (gpr t 0).toNat + 4 < 2^64; omega)
  have fits : cond d 6 = decide ((gpr t 0).toNat + 4 ≤ (gpr t 13).toNat) := by
    have f : CoreTransfer.status d = cmpSpec (gpr c 2) (gpr c 13) := sameFlags ed.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,
      Refine.toNat_lt_or_beq,check,gt,gd]
  rw [fits] at pt
  by_cases room : (gpr t 0).toNat + 4 ≤ (gpr t 13).toNat
  · rw [decide_eq_true room] at pt
    exact ⟨t,.inr ⟨pt,⟨h.packet.keep keep,room⟩,by omega⟩,keep⟩
  · rw [decide_eq_false room] at pt
    exact ⟨t,.inl pt,keep⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
