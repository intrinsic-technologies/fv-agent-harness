import Harness.Proofs.ProcessTransportNumbers
import Harness.Proofs.ProcessTransportArguments

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}
    {h : Stamp}

theorem chooseWindow (p : At s 0x5e2) (read : DataReadable s rcvLength 8)
    (size : (memLoad s.external rcvLength 64).toNat ≤ 65536) :
    ∃ t, CertPath s t 0x5fa ∧ Keep s t [1,7] ∧
      (gpr t 1).toNat = min (65536 - (memLoad s.external rcvLength 64).toNat) 16384 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op5e2 p.wide) 0x5e7 1 65536
    (pinned5e2 p.wide) p.ip rfl rfl
  have rd : DataReadable a rcvLength 8 :=
    (Binary.Change.still (lo := 0) (hi := 0) pa.mem).read read
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op5e7 p.wide) 0x5ee 1
    (gpr a 1 - memLoad a.external rcvLength 64)
    (pinned5e7 p.wide) ⟨pa.ip,rd⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op5ee p.wide) 0x5f3 7 16384
    (pinned5ee p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op5f3 p.wide) 0x5f6
    (pinned5f3 p.wide) pc.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (gpr c 1) (gpr c 7) := sameFlags ed.flags
  obtain ⟨t,pt,gt⟩ := pd.edit (op := op5f6 p.wide) 0x5fa 1
    (if cond d 3 then gpr d 7 else gpr d 1) (pinned5f6 p.wide) pd.ip rfl rfl
  have free : (gpr c 1).toNat = 65536 - (memLoad s.external rcvLength 64).toNat := by
    have val : gpr c 1 = 65536 - memLoad s.external rcvLength 64 := by rw [gc,gb,ga,pa.mem]; rfl
    rw [val,BitVec.toNat_sub_of_le size]; rfl
  have cap : (gpr c 7).toNat = 16384 := by rw [gc]; rfl
  have condEq : cond d 3 = !decide ((gpr c 1).toNat < 16384) := by
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,cap]
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gd,gc,gb,ga,setReg,free.1,free.2,ite_false]
  · have v : gpr t 1 = if cond d 3 then gpr c 7 else gpr c 1 := by rw [gt,gd]; rfl
    rw [v,condEq,← free]
    by_cases lt : (gpr c 1).toNat < 16384
    · rw [decide_eq_true lt,Nat.min_eq_left (Nat.le_of_lt lt)]; rfl
    · rw [decide_eq_false lt,Nat.min_eq_right (Nat.le_of_not_lt lt)]; exact cap

theorem writeWindow [Separate σ] (p : At s 0x5e2) (r : TxSpace s)
    (read : DataReadable s rcvLength 8)
    (size : (memLoad s.external rcvLength 64).toNat ≤ 65536)
    (window : h.window.toNat = min (65536 - (memLoad s.external rcvLength 64).toNat) 16384) :
    ∃ t, At t 0x610 ∧ Keep s t [1,7] ∧
      Placed s t (txf+48) (be16 h.window.toNat ++ [0,0,0,0]) := by
  obtain ⟨a,pa,ka,va⟩ := chooseWindow p read size
  have ra := r.same pa.mem
  have wb := ra 48 1 (by decide)
  obtain ⟨b,pb,sb⟩ := packetStore (op := op5fa p.wide) pa.toAt 0x600 (txf+48)
    ((gpr a 1).extractLsb' 8 8) wb (by decide) (pinned5fa p.wide) ⟨pa.ip,wb⟩ rfl rfl
  have wc := sb.change.write (ra 49 1 (by decide))
  obtain ⟨c,pc,sc⟩ := packetStore (op := op600 p.wide) pb 0x606 (txf+49)
    ((gpr b 1).setWidth 8) wc (by decide) (pinned600 p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have wt := sc.change.write (sb.change.write (ra 50 4 (by decide)))
  obtain ⟨t,pt,st⟩ := packetStore (op := op606 p.wide) pc 0x610 (txf+50)
    (0#32) wt (by decide) (pinned606 p.wide) ⟨pc.ip,wt⟩ rfl rfl
  rw [sb.regs] at sc
  have w := (putShort (gpr a 1) sb sc (by decide)).before pa
  rw [va,← window] at w
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    rw [st.regs,sc.regs,sb.regs,ka j free]
  · have all := w.append (placed st) (by change (txf+50).toNat = (txf+48).toNat+2; decide)
    rw [show little (0#32) = [0,0,0,0] by decide] at all
    exact all

end JobChannel.HTTPS.Agent.ServiceElf.Transport
