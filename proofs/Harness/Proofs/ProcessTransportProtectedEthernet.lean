import Harness.Proofs.ProcessTransportProtectedEntry
import Harness.Proofs.ProcessTransportProtectedDepthCopy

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
    [DataModel σ] {s t a : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

omit [DataModel σ] in
theorem nextHopArgs (p : At s 0x45c) :
    ∃ t, DepthPath 0 s t 0x477 ∧
      gpr t 14 = gpr s 1 + (gpr s 3 <<< 1) + 54 ∧ gpr t 15 = txf ∧
      gpr t 7 = txf ∧ gpr t 6 = config+6 ∧ gpr t 2 = 6 ∧
      Keep s t [2,6,7,14,15] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op45c p.wide) 0x461 14
    (gpr s 1 + (gpr s 3 <<< 1) + 54) (pinned45c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op461 p.wide) 0x468 15 txf
    (pinned461 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op468 p.wide) 0x46f 6 (config+6)
    (pinned468 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op46f p.wide) 0x474 2 6
    (pinned46f p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := op474 p.wide) 0x477 7 (gpr d 15)
    (pinned474 p.wide) pd.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_,?_⟩
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb]; rfl
  · rw [gt,gd,gc,gb]; rfl
  · rw [gt,gd,gc]; rfl
  · rw [gt,gd]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2.1,free.2.2.2.2,ite_false]

omit [DataModel σ] in
theorem nicMacArgs (p : At s 0x47c) :
    ∃ t, DepthPath 0 s t 0x48f ∧ gpr t 7 = txf+6 ∧ gpr t 6 = config ∧
      gpr t 2 = 6 ∧ Keep s t [2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op47c p.wide) 0x483 6 config
    (pinned47c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op483 p.wide) 0x48a 7 (txf+6)
    (pinned483 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op48a p.wide) 0x48f 2 6
    (pinned48a p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb]; rfl,by rw [gt,gb,ga]; rfl,by rw [gt]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

section
variable [StackModel σ] [Separate σ] {hop mac : Bytes}

theorem ethernet (p : Fr s 0x45c (n+2) vs) (room : WritableRange s txf 12)
    (next : ByteSource s (config+6) hop) (hn : hop.length = 6)
    (nic : ByteSource s config mac) (mn : mac.length = 6)
    (space : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, Ethernet s t (n+2) vs (hop ++ mac) ∧ Track (stackPtr s).toNat s t := by
  have low := p.bank.free.low
  have fits : txf.toNat + 12 ≤ (stackPtr s).toNat - 16 := by
    have : txf.toNat + 12 + 16 ≤ Binary.floor := by decide
    omega
  obtain ⟨a,pa,len,buf,da,xa,na,ka⟩ := nextHopArgs ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x477 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨_,ca⟩ := pa.toAt.call qa.bank.room 0x1f 0x47c 0xfffffba3
    (pinned477 p.wide) rfl rfl (by decide)
  have ma : Binary.Change s a txf.toNat (stackPtr s).toNat := .still pa.mem
  have wa : WritableRange a (gpr a 7) hop.length := by
    rw [da,hn]
    exact (room.slice (i := 0) (j := 6) (by decide) (by decide)).move ma
  have ra : ByteSource a (gpr a 6) hop := by
    rw [xa]
    exact next.move ma (by rw [hn]; decide) (by decide)
  have stepa := CertStep.ofStep pa.toAt (op477 p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned477 p.wide) (by decide) (by rw [ca.rip]; decide) ca.step
  obtain ⟨b,cb,wb⟩ := stableCopyCallDepth qa ca stepa (by decide) (by decide) wa ra (by rw [da]; decide)
    (by rw [xa,da,hn]; decide) (by rw [da,hn]; decide) (by rw [na,hn]; rfl)
    (by rw [sa]; exact space) (by rw [da,hn]; decide) (by decide)
  have eb := cb.change da (by rw [sa,hn]; omega)
  rw [sa,hn] at eb
  have db := cb.bytes
  rw [da] at db
  have sb := cb.sp.trans sa
  obtain ⟨c,pc,dc,xc,nc,kc⟩ := nicMacArgs
    ⟨cb.frame.mapped,cb.frame.ready,cb.frame.wide,cb.frame.rip⟩
  have sc : stackPtr c = stackPtr b := kc 4 (by decide)
  have qc : Fr c 0x48f (n+2) vs :=
    ⟨pc.mapped,p.wide,pc.ready,pc.ip,cb.frame.bank.same sc pc.mem⟩
  obtain ⟨_,cc⟩ := pc.toAt.call qc.bank.room 0x1f 0x494 0xfffffb8b
    (pinned48f p.wide) rfl rfl (by decide)
  have mc := (ma.then eb.toChange).then (Binary.Change.still pc.mem)
  have wc : WritableRange c (gpr c 7) mac.length := by
    rw [dc,mn]
    exact (room.slice (i := 6) (j := 6) (by decide) (by decide)).move mc
  have rc : ByteSource c (gpr c 6) mac := by
    rw [xc]
    exact nic.move mc (by rw [mn]; decide) (by decide)
  have stepc := CertStep.ofStep pc.toAt (op48f p.wide) ⟨pc.ip,qc.bank.room⟩
    (pinned48f p.wide) (by decide) (by rw [cc.rip]; decide) cc.step
  obtain ⟨t,ct,wt⟩ := stableCopyCallDepth qc cc stepc (by decide) (by decide) wc rc (by rw [dc]; decide)
    (by rw [xc,dc,mn]; decide) (by rw [dc,mn]; decide) (by rw [nc,mn]; rfl)
    (by rw [sc,sb]; exact space) (by rw [dc,mn]; decide) (by decide)
  have dt := ct.bytes
  rw [dc] at dt
  have plus : (txf+6).toNat = txf.toNat+6 := by decide
  have et := ct.change dc (by rw [sc,sb,mn,plus]; omega)
  rw [sc,sb,mn,plus] at et
  have rest (r : Reg) (hr : r ∈ preserved) : gpr t r = gpr a r := by
    have h : ∀ x ∈ preserved, x ∉ ([2,6,7] : List Reg) := by decide
    rw [ct.kept r hr,kc r (h r hr),cb.kept r hr]
  have path : Track (stackPtr s).toNat s t :=
    (Track.read pa (Nat.le_refl _)).join (((Track.pair wb).mono (Nat.le_of_eq (congrArg BitVec.toNat sa))).join
      ((Track.read pc (Nat.le_of_eq (congrArg BitVec.toNat sb))).join ((Track.pair wt).mono (Nat.le_of_eq (congrArg BitVec.toNat (sc.trans sb))))))
  refine ⟨t,?_,path⟩
  refine ⟨CleanProtectedWalk.forgetWalk path.walk,ct.frame,
    ct.sp.trans (sc.trans sb),(rest 14 (by decide)).trans len,(rest 15 (by decide)).trans buf,
    ?_,?_,?_⟩
  · intro r hr
    have h : ∀ x ∈ ([3,5,12,13] : List Reg), x ∈ preserved ∧ x ∉ ([2,6,7,14,15] : List Reg) :=
      by decide
    exact (rest r (h r hr).1).trans (ka r (h r hr).2)
  · have saved : Resident c.external txf hop := by rw [pc.mem]; exact db
    apply (et.toChange.resident saved (by rw [hn]; exact Nat.le_refl _) (by decide)).append
    rw [hn]
    exact dt
  · exact (PacketChange.still pa.mem).join ((eb.expand (Nat.le_refl _) (by omega)).join
      ((PacketChange.still pc.mem).join (et.expand (by omega) (by omega))))

end

theorem startLink [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) (low : Launch.Machine.srcEnd + 104 ≤ (stackPtr s).toNat) :
    ∃ a t, Prepared s a (n+8) vs h bs ∧
      Ethernet a t (n+8) [] (mac cfg.nextHopMac ++ mac cfg.nicMac) ∧
      GlobalAccess t ∧ SendRoute t cfg ∧ StampAt t h ∧
      gpr t 14 = BitVec.ofNat 64 (34 + h.size bs) ∧
      SendWrites s t (stackPtr s).toNat 152 ∧ Track (stackPtr s).toNat s t := by
  obtain ⟨a,prep,wa⟩ := prepare (n := n+8) p args (frameLocals p access) (by omega)
  have ga := access.keep prep.delta
  have high := prep.frame.bank.free.low
  have small := (stackPtr a).isLt
  have bound := prep.sp
  have ra := route.keep prep.delta (Nat.le_trans (by decide) high)
  have stampA := stamp.stack prep.delta high (Nat.le_of_lt small)
  have first := ga.source ra.next (by change NetRange (config+6) 6; decide)
  have second := ga.source ra.nic (by change NetRange config 6; decide)
  obtain ⟨t,e,wt⟩ := ethernet (n := n+6) prep.frame (ga.writable (by decide)) first rfl second rfl
    (by omega)
  have gap : 0x100060128 ≤ (stackPtr a).toNat-16 := by
    have : 0x100060128 + 16 ≤ Binary.floor := by decide
    omega
  have value := stampA.across e.delta (by decide)
    (Nat.le_trans (by decide) gap) (by omega)
  refine ⟨a,t,prep,e,ga.keep e.delta.toChange,ra.keep e.delta.toChange (by decide),value,?_,?_,wa.join (wt.mono (by omega))⟩
  · rw [e.length,prep.len,prep.option]
    have sum := tcpLength h bs
    rw [BitVec.ofNat_add,← sum]
    change _ + (54#64) = 34#64 + (_ + (20#64))
    rw [BitVec.add_comm (34#64),BitVec.add_assoc _ (20#64) (34#64)]
    rfl
  · have d : SendWrites s a (stackPtr s).toNat 152 :=
      .stack prep.delta (by omega) (by omega) (Nat.le_refl _)
    exact d.join (.packet e.delta (by omega) (by omega) (by decide) (by decide) gap)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
