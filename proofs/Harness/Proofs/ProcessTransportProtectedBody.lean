import Harness.Proofs.ProcessTransportProtectedEthernet

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

theorem payloadGuard (p : At s 0x61e) (read : DataReadable s (localAt (gpr s 5) 48) 8) :
    let len := memLoad s.external (localAt (gpr s 5) 48) 64
    ∃ t, DepthPath 0 s t (if len = 0 then 0x65a else 0x627) ∧
      gpr t 2 = len ∧ Keep s t [2] := by
  let len := memLoad s.external (localAt (gpr s 5) 48) 64
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op61e p.wide) 0x622 2 len
    (pinned61e p.wide) ⟨p.ip,read⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op622 p.wide) 0x625
    (pinned622 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op625 p.wide) 0x65a 0x627 4
    (pinned625 p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 2 &&& gpr a 2) == 0) := eb.flags.2.2.2.1
  have va : gpr a 2 = len := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,va] at pt
  refine ⟨t,by simpa only [beq_iff_eq] using pt,by rw [gt,gb]; exact va,?_⟩
  intro j free
  simp only [List.mem_singleton] at free
  simp only [gt,gb,ga,setReg,free,ite_false]

theorem payloadArgs (p : At s 0x627)
    (opt : DataReadable s (localAt (gpr s 5) 64) 8)
    (src : DataReadable s (localAt (gpr s 5) 72) 8) :
    ∃ t, DepthPath 0 s t 0x637 ∧ Keep s t [0,6,7] ∧
      gpr t 7 = gpr s 15 + 54 + memLoad s.external (localAt (gpr s 5) 64) 64 ∧
      gpr t 6 = memLoad s.external (localAt (gpr s 5) 72) 64 := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op627 p.wide) 0x62b 0
    (memLoad s.external (localAt (gpr s 5) 64) 64) (pinned627 p.wide) ⟨p.ip,opt⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op62b p.wide) 0x62f 7
    (gpr a 0 + (gpr a 15 <<< 0) + 0) (pinned62b p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op62f p.wide) 0x633 7 (gpr b 7 + 54)
    (pinned62f p.wide) pb.ip rfl rfl
  have bp : gpr c 5 = gpr s 5 := by rw [gc,gb,ga]; rfl
  have rd : DataReadable c (localAt (gpr c 5) 72) 8 := by
    rw [bp]
    exact src.of_external_eq pc.mem
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op633 p.wide) 0x637 6
    (memLoad c.external (localAt (gpr c 5) 72) 64) (pinned633 p.wide) ⟨pc.ip,rd⟩ rfl rfl
  refine ⟨t,pt,?_,?_,by rw [gt,bp,pc.mem]; rfl⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gc,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]
  · have eq : gpr t 7 = memLoad s.external (localAt (gpr s 5) 64) 64 +
        (gpr s 15 <<< 0) + 0 + 54 := by rw [gt,gc,gb,ga]; rfl
    rw [eq]
    simp only [BitVec.shiftLeft_zero]
    ac_rfl

theorem reloadAddresses (p : At s 0x63c)
    (len : DataReadable s (localAt (gpr s 5) 48) 8)
    (src : DataReadable s (config+12) 4) (dst : DataReadable s (config+16) 4)
    (route : SendRoute s cfg) :
    ∃ t, DepthPath 0 s t 0x65a ∧ AddressRegs t cfg ∧ Keep s t [0,2,6,9,10] ∧
      gpr t 2 = memLoad s.external (localAt (gpr s 5) 48) 64 := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op63c p.wide) 0x640 2
    (memLoad s.external (localAt (gpr s 5) 48) 64) (pinned63c p.wide) ⟨p.ip,len⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op640 p.wide) 0x647 9
    ((memLoad a.external (config+12) 32).setWidth 64)
    (pinned640 p.wide) ⟨pa.ip,src.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op647 p.wide) 0x64e 10
    ((memLoad b.external (config+16) 32).setWidth 64)
    (pinned647 p.wide) ⟨pb.ip,dst.of_external_eq pb.mem⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op64e p.wide) 0x651 0
    ((dword c 9).setWidth 64) (pinned64e p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op651 p.wide) 0x654 0
    ((dword d 0 >>> 16).setWidth 64) (pinned651 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op654 p.wide) 0x657 6
    ((dword e 10).setWidth 64) (pinned654 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op657 p.wide) 0x65a 6
    ((dword f 6 >>> 16).setWidth 64) (pinned657 p.wide) pf.ip rfl rfl
  have v : dword c 9 = cfg.localIpBe.toBitVec := by
    unfold dword; rw [gc,gb,pa.mem,route.src]; exact CoreTransfer.low32 _
  have w : dword e 10 = cfg.providerIpBe.toBitVec := by
    unfold dword; rw [ge,gd,gc,pb.mem,route.dst]; exact CoreTransfer.low32 _
  have u : dword d 0 = cfg.localIpBe.toBitVec := by
    unfold dword; rw [gd,v]; exact CoreTransfer.low32 _
  have x : dword f 6 = cfg.providerIpBe.toBitVec := by
    unfold dword; rw [gf,w]; exact CoreTransfer.low32 _
  refine ⟨t,pt,⟨?_,?_,?_,?_⟩,?_,by rw [gt,gf,ge,gd,gc,gb,ga]; rfl⟩
  · unfold dword; rw [gt,gf,ge,gd]; exact v
  · unfold dword; rw [gt,gf]; exact w
  · unfold dword; rw [gt,gf,ge,u]; exact CoreTransfer.low32 _
  · unfold dword; rw [gt,x]; exact CoreTransfer.low32 _
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gf,ge,gd,gc,gb,ga,setReg,free.1,free.2.1,free.2.2.1,free.2.2.2.1,
      free.2.2.2.2,ite_false]

theorem payloadCopy [StackModel σ] [Separate σ] (p : Fr s 0x627 (n+2) vs)
    (opt : DataReadable s (localAt (gpr s 5) 64) 8)
    (src : DataReadable s (localAt (gpr s 5) 72) 8)
    (options : memLoad s.external (localAt (gpr s 5) 64) 64 = BitVec.ofNat 64 h.options.length)
    (buffer : gpr s 15 = txf)
    (room : WritableRange s (bodyPtr h) bs.length)
    (data : ByteSource s (memLoad s.external (localAt (gpr s 5) 72) 64) bs)
    (small : (memLoad s.external (localAt (gpr s 5) 72) 64).toNat+bs.length ≤ txf.toNat)
    (len : gpr s 2 = BitVec.ofNat 64 bs.length) (fits : h.size bs ≤ 1480)
    (space : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, Fr t 0x63c (n+2) vs ∧ Track (stackPtr s).toNat s t ∧ Kept s t ∧ stackPtr t = stackPtr s ∧
      Resident t.external (bodyPtr h) bs ∧
      PacketChange s t (bodyPtr h).toNat ((bodyPtr h).toNat+bs.length)
        ((stackPtr s).toNat-16) (stackPtr s).toNat := by
  have low : Binary.floor ≤ (stackPtr s).toNat := p.bank.free.low
  have start := bodyPtr_eq h
  unfold Stamp.size at fits
  have text : Launch.Machine.textEnd ≤ (bodyPtr h).toNat :=
    Nat.le_trans (by decide : Launch.Machine.textEnd ≤ txf.toNat) (by omega)
  have bound : (bodyPtr h).toNat + bs.length + 16 ≤ Binary.floor := by
    have : txf.toNat + 1514 + 16 ≤ Binary.floor := by decide
    omega
  obtain ⟨a,pa,ka,dst,source⟩ := payloadArgs ⟨p.mapped,p.ready,p.wide,p.rip⟩ opt src
  rw [buffer,options] at dst
  change gpr a 7 = bodyPtr h at dst
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x637 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨_,call⟩ := pa.toAt.call qa.bank.room 0x1f 0x63c 0xfffff9e3
    (pinned637 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pa.toAt (op637 p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned637 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have ma : Binary.Change s a txf.toNat (stackPtr s).toNat := .still pa.mem
  have wa : WritableRange a (gpr a 7) bs.length := by rw [dst]; exact room.move ma
  have ra : ByteSource a (gpr a 6) bs := by rw [source]; exact data.move ma small (by decide)
  obtain ⟨t,ct,walk⟩ := stableCopyCallDepth qa call cert (by decide) (by decide) wa ra
    (by rw [dst]; exact text) (by rw [source,dst]; omega) (by rw [dst]; omega)
    ((ka 2 (by decide)).trans len)
    (by rw [sa]; exact space)
    (by
      rw [dst]
      have left : 0x10002f280 ≤ txf.toNat := by decide
      have right : txf.toNat + 1514 ≤ 0x100060130 := by decide
      constructor <;> omega)
    (by decide)
  have delta := ct.change dst (by rw [sa]; omega)
  rw [sa] at delta
  have resident := ct.bytes
  rw [dst] at resident
  refine ⟨t,ct.frame,(Track.read pa (Nat.le_refl _)).join ((Track.pair walk).mono (Nat.le_of_eq (congrArg BitVec.toNat sa))),?_,ct.sp.trans sa,resident,
    (PacketChange.still pa.mem).join delta⟩
  have free : ∀ j ∈ preserved, j ∉ ([0,6,7] : List Reg) := by decide
  exact fun j hj => (ct.kept j hj).trans (ka j (free j hj))

theorem buildPayload [StackModel σ] [Separate σ] (p : Fr s 0x61e (n+2) vs)
    (access : GlobalAccess s) (space : Locals s (gpr s 5))
    (route : SendRoute s cfg) (addr : AddressRegs s cfg)
    (buffer : gpr s 15 = txf)
    (options : memLoad s.external (localAt (gpr s 5) 64) 64 = BitVec.ofNat 64 h.options.length)
    (count : memLoad s.external (localAt (gpr s 5) 48) 64 = BitVec.ofNat 64 bs.length)
    (base : (stackPtr s).toNat + 80 = (gpr s 5).toNat)
    (fit : h.size bs ≤ 1480)
    (data : bs ≠ [] → let x := memLoad s.external (localAt (gpr s 5) 72) 64
      ByteSource s x bs ∧ x.toNat + bs.length ≤ txf.toNat)
    (low : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, BodyAt s t cfg h bs ∧ Track (stackPtr s).toNat s t := by
  obtain ⟨a,pa,len,ka⟩ := payloadGuard ⟨p.mapped,p.ready,p.wide,p.rip⟩
    (space.access 48 8 (by decide) (by decide) (by decide)).2
  rw [count] at len pa
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have kept : Kept s a := by
    have free : ∀ j ∈ preserved, j ∉ ([2] : List Reg) := by decide
    exact fun j hj => ka j (free j hj)
  by_cases empty : bs = []
  · subst bs
    refine ⟨a,?_,Track.read pa (Nat.le_refl _)⟩
    refine ⟨pa.toAt,CleanProtectedWalk.forgetWalk pa.walk,kept,sa,⟨?_,?_,?_,?_⟩,len,.nil,.still pa.mem⟩
    · unfold dword; rw [ka 9 (by decide)]; exact addr.src
    · unfold dword; rw [ka 10 (by decide)]; exact addr.dst
    · unfold dword; rw [ka 0 (by decide)]; exact addr.hiSrc
    · unfold dword; rw [ka 6 (by decide)]; exact addr.hiDst
  have ne : BitVec.ofNat 64 bs.length ≠ 0 := by
    have pos : 0 < bs.length := List.length_pos_iff.mpr empty
    intro eq
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat] at zero
    change bs.length % 2^64 = 0 at zero
    unfold Stamp.size at fit
    omega
  rw [ite_eq_right ne] at pa
  have fa : Fr a 0x627 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  have ma : Binary.Change s a txf.toNat (stackPtr s).toNat := .still pa.mem
  have la : Locals a (gpr a 5) := by rw [ka 5 (by decide)]; exact space.move ma
  have src := data empty
  have srcA : ByteSource a (memLoad a.external (localAt (gpr a 5) 72) 64) bs := by
    rw [pa.mem,ka 5 (by decide)]
    exact src.1.move ma src.2 (by decide)
  obtain ⟨b,fb,wb,kb,sb,body,db⟩ := payloadCopy (h := h) fa
    (la.access 64 8 (by decide) (by decide) (by decide)).2
    (la.access 72 8 (by decide) (by decide) (by decide)).2
    (by rw [pa.mem,ka 5 (by decide),options]) ((ka 15 (by decide)).trans buffer)
    (bodyRoom (access.same pa.mem) fit) srcA (by rw [pa.mem,ka 5 (by decide)]; exact src.2) len fit
    (by rw [sa]; exact low)
  rw [sa] at db
  have delta := (PacketChange.still pa.mem).join db
  have bp : gpr b 5 = gpr s 5 := (kb 5 (by decide)).trans (ka 5 (by decide))
  have lb : Locals b (gpr b 5) := by rw [bp]; exact space.move delta.toChange
  have g := access.keep delta.toChange
  have lo : config.toNat + 22 ≤ (bodyPtr h).toNat := by
    rw [bodyPtr_eq]
    exact Nat.le_trans (by decide : config.toNat + 22 ≤ txf.toNat + 54) (Nat.le_add_right _ _)
  obtain ⟨t,pt,atEnd,kt,nt⟩ := reloadAddresses ⟨fb.mapped,fb.ready,fb.wide,fb.rip⟩
    (lb.access 48 8 (by decide) (by decide) (by decide)).2
    (g.read (by decide)) (g.read (by decide)) (route.keep delta.toChange lo)
  have path : Track (stackPtr s).toNat s t :=
    (Track.read pa (Nat.le_refl _)).join ((wb.mono (Nat.le_of_eq (congrArg BitVec.toNat sa))).join (Track.read pt (Nat.le_of_eq (congrArg BitVec.toNat (sb.trans sa)))))
  refine ⟨t,?_,path⟩
  refine ⟨pt.toAt,CleanProtectedWalk.forgetWalk path.walk,?_,?_,atEnd,?_,by rw [pt.mem]; exact body,
    delta.join (.still pt.mem)⟩
  · have free : ∀ j ∈ preserved, j ∉ ([0,2,6,9,10] : List Reg) := by decide
    exact fun j hj => (kt j (free j hj)).trans ((kb j hj).trans (kept j hj))
  · exact (show stackPtr t = stackPtr b from kt 4 (by decide)).trans (sb.trans sa)
  · rw [nt,bp]
    have pos := space.addr (off := 48) (by decide)
    exact (delta.toChange.above (by omega) (space.access 48 8 (by decide) (by decide)
      (by decide)).2).trans count

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
