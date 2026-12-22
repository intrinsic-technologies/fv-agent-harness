import Harness.Proofs.ProcessTransportProtectedStableStack
import Harness.Proofs.ProcessTransportProtectedCheck
import Harness.Proofs.HighMainClockDepthOps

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
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}
    {h : Stamp} {bs : Bytes}

theorem sendLength (p : At s 0x401) (h : Stamp) (bs : Bytes)
    (flags : dword s 6 = h.flags.toBitVec.setWidth 32)
    (len : gpr s 1 = BitVec.ofNat 64 bs.length) (fits : h.size bs ≤ 1480)
    (room : 40 ≤ (stackPtr s).toNat) :
    ∃ t, StablePath 0 s t 0x43d ∧ DepthWalk (stackPtr s).toNat s t ∧
      gpr t 3 = (h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64 ∧
      gpr t 12 = BitVec.ofNat 64 (h.size bs) ∧
      stackPtr t = stackPtr s - 40 ∧ Keep s t [3,4,12] := by
  obtain ⟨a,pa,ga,step⟩ := (StablePath.start (top := 0) p).clockEdit (op := op401 p.wide) 0x405 4 (gpr s 4 - 40)
    (pinned401 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) pa.toAt).edit (op := op405 p.wide) 0x407 3 ((dword a 6).setWidth 64)
    (pinned405 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op407 p.wide) 0x40a 3
    ((dword b 3 &&& 2#32).setWidth 64) (pinned407 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op40a p.wide) 0x40e 12
    (gpr c 1 + (gpr c 3 <<< 1) + 0) (pinned40a p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op40e p.wide) 0x412 12 (gpr d 12 + 20)
    (pinned40e p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := pe.plain (op := op412 p.wide) 0x419
    (pinned412 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.branch (op := op419 p.wide) 0x43d 0x41b 2
    (pinned419 p.wide) pf.ip rfl rfl
  have flagB : dword b 3 = h.flags.toBitVec.setWidth 32 := by
    unfold dword
    rw [gb]
    change ((dword a 6).setWidth 64).setWidth 32 = _
    have same : dword a 6 = dword s 6 := by unfold dword; rw [ga]; rfl
    rw [same,flags]
    simp
  have opt : gpr c 3 = (h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64 := by
    rw [gc,flagB]; rfl
  have arg : gpr c 1 = BitVec.ofNat 64 bs.length := by rw [gc,gb,ga]; exact len
  have total : gpr e 12 = BitVec.ofNat 64 (h.size bs) := by
    rw [ge,gd]
    change gpr c 1 + (gpr c 3 <<< (1 : Nat)) + (0 : Word) + (20 : Word) = _
    rw [arg,opt]
    simpa using tcpLength h bs
  have test : cond f 2 = true := by
    have cmp : CoreTransfer.status f = cmpSpec (gpr e 12) (1481 : Word) := sameFlags ef.flags
    rw [CoreTransfer.cond,condHolds_2,cmp,Refine.cmpSpec_CF,total,decide_eq_true_eq,
      BitVec.toNat_ofNat]
    change h.size bs % 2^64 < 1481
    omega
  rw [test] at pt
  have sa : stackPtr a = stackPtr s - 40 := by change gpr a 4 = _; rw [ga]; rfl
  have sub : (stackPtr a).toNat ≤ (stackPtr s).toNat := by
    rw [sa,BitVec.toNat_sub_of_le (by exact room)]
    exact Nat.sub_le _ _
  refine ⟨t,pa.join pt.toStablePath,.cons step (Nat.le_refl _) (pt.depth.mono sub),by rw [gt,gf,ge,gd]; exact opt,by rw [gt,gf,total],?_,?_⟩
  · change gpr t 4 = _
    rw [gt,gf,ge,gd,gc,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gf,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

theorem saveArguments [Separate σ] (p : At s 0x43d) {bp : Word} (ptr : gpr s 5 = bp)
    (space : Locals s bp) (low : Launch.Machine.srcEnd + 80 ≤ bp.toNat) :
    ∃ t, SavedArguments s t bp ∧ FlatTrack bp.toNat s t := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op43d p.wide) 0x440 13 ((dword s 6).setWidth 64)
    (pinned43d p.wide) p.ip rfl rfl
  have ha := space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  have ba : gpr a 5 = bp := by rw [ga]; exact ptr
  obtain ⟨b,sb⟩ := ha.spill (i := 0x440) (op := op440 p.wide)
    (site := by
      letI : SiteScope := SiteScope.all
      transport_site)
    pa.toAt 0x443 52 (dword a 7)
    (pinned440 p.wide) (fun w => ⟨pa.ip,by rw [← ba] at w; exact w⟩)
    rfl (by rw [← ba]; rfl)
  have bb : gpr b 5 = bp := by rw [sb.store.regs]; exact ba
  obtain ⟨c,sc⟩ := sb.space.spill (i := 0x443) (op := op443 p.wide)
    (site := by
      letI : SiteScope := SiteScope.all
      transport_site)
    sb.atNext 0x447 72 (gpr b 2)
    (pinned443 p.wide) (fun w => ⟨sb.atNext.ip,by rw [← bb] at w; exact w⟩)
    rfl (by rw [← bb]; rfl)
  obtain ⟨d,pd,gd⟩ := (DepthPath.start (top := 0) sc.atNext).edit (op := op447 p.wide) 0x44b 0
    (twice (gpr c 3) + 0) (pinned447 p.wide) sc.atNext.ip rfl rfl
  have hd := sc.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  have bd : gpr d 5 = bp := by rw [gd,sc.store.regs]; exact bb
  obtain ⟨e,se⟩ := hd.spill (i := 0x44b) (op := op44b p.wide)
    (site := by
      letI : SiteScope := SiteScope.all
      transport_site)
    pd.toAt 0x44f 64 (gpr d 0)
    (pinned44b p.wide) (fun w => ⟨pd.ip,by rw [← bd] at w; exact w⟩)
    rfl (by rw [← bd]; rfl)
  obtain ⟨f,pf,gf⟩ := (DepthPath.start (top := 0) se.atNext).edit (op := op44f p.wide) 0x454 0
    (twice (gpr e 3) + 20) (pinned44f p.wide) se.atNext.ip rfl rfl
  have hf := se.space.move (Binary.Change.still (lo := 0) (hi := 0) pf.mem)
  have bf : gpr f 5 = bp := by rw [gf,se.store.regs]; exact bd
  obtain ⟨g,sg⟩ := hf.spill (i := 0x454) (op := op454 p.wide)
    (site := by
      letI : SiteScope := SiteScope.all
      transport_site)
    pf.toAt 0x458 80 (gpr f 0)
    (pinned454 p.wide) (fun w => ⟨pf.ip,by rw [← bf] at w; exact w⟩)
    rfl (by rw [← bf]; rfl)
  have bg : gpr g 5 = bp := by rw [sg.store.regs]; exact bf
  obtain ⟨t,st⟩ := sg.space.spill (i := 0x458) (op := op458 p.wide)
    (site := by
      letI : SiteScope := SiteScope.all
      transport_site)
    sg.atNext 0x45c 48 (gpr g 1)
    (pinned458 p.wide) (fun w => ⟨sg.atNext.ip,by rw [← bg] at w; exact w⟩)
    rfl (by rw [← bg]; rfl)
  have bound (off : Nat) (small : off ≤ 80) :
      Launch.Machine.srcEnd ≤ (localAt bp off).toNat := by
    have := space.addr small
    omega
  have upper (off : Nat) (small : off ≤ 80) (n : Nat) (fits : n ≤ off) :
      (localAt bp off).toNat + n ≤ bp.toNat := by
    have := space.addr small
    omega
  have wb := FlatTrack.store (checkedStore sb.store (by rw [pa.ip]; decide)) ((checkedStore sb.store (by rw [pa.ip]; decide)).stableStack
    (bound 52 (by decide)) (upper 52 (by decide) 4 (by decide)))
  have wc := FlatTrack.store (checkedStore sc.store (by rw [sb.atNext.ip]; decide)) ((checkedStore sc.store (by rw [sb.atNext.ip]; decide)).stableStack
    (bound 72 (by decide)) (upper 72 (by decide) 8 (by decide)))
  have we := FlatTrack.store (checkedStore se.store (by rw [pd.ip]; decide)) ((checkedStore se.store (by rw [pd.ip]; decide)).stableStack
    (bound 64 (by decide)) (upper 64 (by decide) 8 (by decide)))
  have wg := FlatTrack.store (checkedStore sg.store (by rw [pf.ip]; decide)) ((checkedStore sg.store (by rw [pf.ip]; decide)).stableStack
    (bound 80 (by decide)) (upper 80 (by decide) 8 (by decide)))
  have wt := FlatTrack.store (checkedStore st.store (by rw [sg.atNext.ip]; decide)) ((checkedStore st.store (by rw [sg.atNext.ip]; decide)).stableStack
    (bound 48 (by decide)) (upper 48 (by decide) 8 (by decide)))
  have path : FlatTrack bp.toNat s t :=
    (((((((FlatTrack.read pa).join wb).join wc).join (FlatTrack.read pd)).join we).join
      (FlatTrack.read pf)).join wg).join wt
  have ch := (((((((Binary.Change.still pa.mem).then sb.delta).then sc.delta).then
    (.still pd.mem)).then se.delta).then (.still pf.mem)).then sg.delta).then st.delta
  refine ⟨t,?_,path⟩
  refine ⟨st.atNext,CleanProtectedWalk.forgetWalk path.walk,ch,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.store.regs,sg.store.regs,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]
    simp only [setReg,free.1,free.2,ite_false]
  · rw [st.store.regs,sg.store.regs,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]; rfl
  · rw [st.other 52 32,sg.other 52 32,pf.mem,se.other 52 32,pd.mem,sc.other 52 32,sb.value]
    unfold dword
    rw [ga]; rfl
  · rw [st.other 72 64,sg.other 72 64,pf.mem,se.other 72 64,pd.mem,sc.value,sb.store.regs,ga]; rfl
  · rw [st.other 64 64,sg.other 64 64,pf.mem,se.value,gd,show twice (gpr c 3) + 0 = twice (gpr c 3) by simp,
      sc.store.regs,sb.store.regs,ga]; rfl
  · rw [st.other 80 64,sg.value,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]; rfl
  · rw [st.value,sg.store.regs,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]; rfl

theorem prepare [Separate σ] [StackModel σ] (p : Fr s 0x3f4 (n+11) vs)
    (args : SendArgs s h bs) (room : Locals s (stackPtr s - 8))
    (low : Launch.Machine.srcEnd + 88 ≤ (stackPtr s).toNat) :
    ∃ t, Prepared s t n vs h bs ∧ Track (stackPtr s).toNat s t := by
  obtain ⟨a,pa⟩ := sendSaves (n := n+5) stablePush p (by omega)
  have fa : dword a 6 = h.flags.toBitVec.setWidth 32 := by
    unfold dword
    rw [pa.keep 6 (by decide)]
    exact args.flags
  have la := (pa.keep 1 (by decide)).trans args.len
  obtain ⟨b,pb,dbound,opt,size,sp,kb⟩ := sendLength pa.here h bs fa la args.fits
    (by have := pa.sp; omega)
  have ptr := (kb 5 (by decide)).trans pa.bp
  have db := pa.delta.then (.still pb.mem)
  have sa := pa.sp
  have addr : (stackPtr s - 8).toNat + 8 = (stackPtr s).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 8 + 8 = _
    omega
  obtain ⟨t,r,tail⟩ := saveArguments pb.toAt ptr (room.move db) (by omega)
  obtain ⟨x,free,dist⟩ := Lower.reserve (n := n) (i := 5) pa.frame.bank.free
  have xt : stackPtr t = x := by
    apply BitVec.eq_of_toNat_eq
    have eq : stackPtr t = stackPtr b := r.kept 4 (by decide)
    rw [eq,sp,BitVec.toNat_sub_of_le (by change 40 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 40 = _
    omega
  have saved : stackPtr s - 48 = stackPtr a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 48 = _
    omega
  have last := (Binary.Change.still pb.mem).then r.delta
  have ft : Fr t 0x45c n [] := ⟨r.next.mapped,p.wide,r.next.ready,r.next.ip,
    ⟨by rw [xt]; exact free.move last, trivial⟩⟩
  have len := (kb 1 (by decide)).trans la
  have mid : Track (stackPtr s).toNat a b :=
    ⟨pb.safe,pb.stable.mono (Nat.zero_le _),dbound.mono (by omega)⟩
  have path := pa.safe.join (mid.join (tail.bound (by omega) (by rw [← tail.sp,xt]; omega)))
  refine ⟨t,?_,path⟩
  refine ⟨ft,?_,CleanProtectedWalk.forgetWalk path.walk,by rw [xt]; omega,
    (r.kept 5 (by decide)).trans ptr,(r.kept 1 (by decide)).trans len,
    (r.kept 3 (by decide)).trans opt,(r.kept 12 (by decide)).trans size,?_,?_,?_,?_,?_,
    r.len.trans len,?_⟩
  · rw [saved]
    exact pa.frame.bank.used.move last (by omega)
  · rw [r.flags,dword,kb 6 (by decide)]
    exact congrArg (BitVec.setWidth 64) fa
  · rw [r.seq,dword,kb 7 (by decide),pa.keep 7 (by decide)]
    exact args.seq
  · rw [r.payload,kb 2 (by decide),pa.keep 2 (by decide)]
  · rw [r.opt,r.kept 3 (by decide)]
  · rw [r.header,r.kept 3 (by decide)]
  · rw [xt]
    exact (db.expand (by omega) (Nat.le_refl _)).then (r.delta.expand (by omega) (by omega))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
