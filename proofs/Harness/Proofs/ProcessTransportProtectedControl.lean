import Harness.Proofs.ProcessTransportProtectedNumbers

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
    [DataModel σ] {s t : X86.State σ}
    {h : Stamp}

theorem chooseWindow (p : At s 0x5e2) (read : DataReadable s rcvLength 8)
    (size : (memLoad s.external rcvLength 64).toNat ≤ 65536) :
    ∃ t, DepthPath 0 s t 0x5fa ∧ Keep s t [1,7] ∧
      (gpr t 1).toNat = min (65536 - (memLoad s.external rcvLength 64).toNat) 16384 := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op5e2 p.wide) 0x5e7 1 65536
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
      FieldRun s t (txf+48) (be16 h.window.toNat ++ [0,0,0,0]) := by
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
  have w := (putPair (gpr a 1) sb sc (by decide)).before pa
  rw [va,← window] at w
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    rw [st.regs,sc.regs,sb.regs,ka j free]
  · have all := w.append (putField st) (by change (txf+50).toNat = (txf+48).toNat+2; decide)
    rw [show little (0#32) = [0,0,0,0] by decide] at all
    exact all

variable [Separate σ] {cfg : FilterConfig}

theorem writeControl (p : At s 0x5ce) (r : TxSpace s)
    (read : DataReadable s (localAt (gpr s 5) 80) 8)
    (header : memLoad s.external (localAt (gpr s 5) 80) 64 = twice (synMask h.flags) + 20)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64) :
    ∃ t, At t 0x5e2 ∧ Keep s t [1] ∧ FieldRun s t (txf+46) [h.offset,h.flags] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op5ce p.wide) 0x5d2 1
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
  have one := (putField sc).before pb
  have two := putField st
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
    ∃ t, At t 0x61e ∧ gpr t = gpr s ∧ FieldRun s t (txf+54) h.options := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := op610 p.wide) 0x612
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
    exact ⟨⟨CleanProtectedWalk.forgetWalk pb.walk,.still pb.mem,.nil,by decide⟩,(FlatTrack.read (top := 0x100060130) pb)⟩
  · rw [syn] at pb
    have wt := r.same pb.mem 54 4 (by decide)
    obtain ⟨t,pt,st⟩ := packetStore (op := op614 p.wide) pb.toAt 0x61e (txf+54)
      (0xb4050402#32) wt (by decide) (pinned614 p.wide) ⟨pb.ip,wt⟩ rfl rfl
    refine ⟨t,pt,st.regs.trans (gb.trans ga),?_⟩
    have result := (putField st).before pb
    rw [show little (0xb4050402#32) = [2,4,5,180] by decide] at result
    rw [Stamp.options,syn]
    exact result

theorem writeNumbers (p : At s 0x563) (access : GlobalAccess s)
    (localSpace : Locals s (gpr s 5)) (route : SendRoute s cfg) (stamp : StampAt s h)
    (seq : memLoad s.external (localAt (gpr s 5) 52) 32 = BitVec.ofNat 32 h.seq)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64) :
    ∃ t, At t 0x5ce ∧ Keep s t [1,2,7] ∧
      FieldRun s t (txf+36) (numberFields cfg h) := by
  obtain ⟨a,pa,wa,ka⟩ := destinationPort p access.txSpace route (access.read (by decide))
  have bp := ka 5 (by decide)
  have room := localSpace.move wa.delta
  have read : DataReadable a (localAt (gpr a 5) 52) 4 := by
    rw [bp]
    exact (room.access 52 4 (by decide) (by decide) (by decide)).2
  have saved : memLoad a.external (localAt (gpr a 5) 52) 32 = BitVec.ofNat 32 h.seq := by
    rw [bp]
    have bound := room.addr (off := 52) (by decide)
    have low := room.low
    have small := (gpr s 5).isLt
    have : (txf+36).toNat + 2 ≤ Binary.floor := by decide
    exact (Http.Cpu.loadAbove wa.delta (localAt (gpr s 5) 52) 32 (by
      change (txf+36).toNat + 2 ≤ _
      omega) (by omega)).trans seq
  obtain ⟨b,pb,wb,kb⟩ := writeSequence (h := h) pa (access.txSpace.move wa.delta) read saved
  have both := wa.append wb (by change (txf+38).toNat = (txf+36).toNat + 2; decide)
  have next := stamp.keep both.delta (by decide) (by
    change (txf+36).toNat + 6 ≤ _
    decide)
  have fb : dword b 13 = h.flags.toBitVec.setWidth 32 := by
    unfold dword
    rw [kb 13 (by decide),ka 13 (by decide),flags]
    exact CoreTransfer.low32 _
  have g := access.keep both.delta
  obtain ⟨t,pt,wt,kt⟩ := writeAck (h := h) pb g.txSpace (g.read (by decide)) fb next.ack
  refine ⟨t,pt,?_,both.append wt (by change (txf+42).toNat = (txf+36).toNat + 6; decide)⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([1,2,7] : List Reg) →
      i ∉ ([1,7] : List Reg) ∧ i ∉ ([1,2] : List Reg) ∧ i ∉ ([1] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := ok j free
  rw [kt j x,kb j y,ka j z]

theorem writeControls (p : At s 0x5ce) (access : GlobalAccess s)
    (room : Locals s (gpr s 5)) (stamp : StampAt s h)
    (header : memLoad s.external (localAt (gpr s 5) 80) 64 = twice (synMask h.flags) + 20)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64)
    (option : gpr s 3 = synMask h.flags) :
    ∃ t, At t 0x61e ∧ Keep s t [1,7] ∧ FieldRun s t (txf+46) (controlFields h) := by
  obtain ⟨a,pa,ka,wa⟩ := writeControl (h := h) p access.txSpace
    (room.access 80 8 (by decide) (by decide) (by decide)).2 header flags
  have ga := access.keep wa.delta
  have next := stamp.keep wa.delta (by decide) (by change (txf+46).toNat + 2 ≤ _; decide)
  obtain ⟨b,pb,kb,wb⟩ := writeWindow (h := h) pa ga.txSpace (ga.read (by decide)) next.size next.window
  have both := wa.append wb (by change (txf+48).toNat = (txf+46).toNat + 2; decide)
  have opt : gpr b 3 = synMask h.flags := by rw [kb 3 (by decide),ka 3 (by decide),option]
  obtain ⟨t,pt,gt,wt⟩ := writeOptions (h := h) pb (access.txSpace.move both.delta) opt
  refine ⟨t,pt,?_,both.append wt (by change (txf+54).toNat = (txf+46).toNat + 8; decide)⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([1,7] : List Reg) → i ∉ ([1] : List Reg) := by decide
  rw [gt,kb j free,ka j (ok j free)]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
