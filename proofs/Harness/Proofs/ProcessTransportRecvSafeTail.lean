import Harness.Proofs.ProcessTransportPollProtectedClean
import Harness.Proofs.ProcessTransportRecvSafeDrain

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s t root a : Slot.CPU} {n k : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

theorem safeAfterUpdate (p : Fr s 0xed6 n vs) :
    ∃ t, DepthPath 0 s t 0xeda ∧ Fr t 0xeda n vs ∧ gpr t = gpr s := by
  have h : At s 0xed6 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,pt,gt,_⟩ := (DepthPath.start (top := 0) h).plain (op := oped6 p.wide) 0xeda
    (pinneded6 p.wide) h.ip rfl rfl
  exact ⟨t,pt,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (congrFun gt 4) pt.mem⟩,gt⟩

theorem safeFinish (p : Fr s 0xeda n (savedWords root (pcAt k::vs)))
    (limit : (pcAt k).toNat < memoryLimit Slot.Mem) (safe : SafeReturn (pcAt k))
    (depth : (stackPtr s).toNat + 40 = (stackPtr root).toNat)
    (r13 : gpr s 13 = gpr root 13) (ordinary : ProtectedOffset k := by decide) :
    ∃ t, KeptWalk (receiveTop root) (stackPtr root).toNat s t ∧ Fr t k 0 vs ∧ stackPtr t = stackPtr root + 8 ∧
      t.external = s.external ∧ gpr t 0 = gpr s 3 ∧ Kept root t := by
  have h : At s 0xeda := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) h).edit (op := opeda p.wide) 0xedd 0 (gpr s 3)
    (pinnededa p.wide) h.ip rfl rfl
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have fa : Fr a 0xedd n (savedWords root (pcAt k::vs)) :=
    ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  unfold savedWords at fa
  obtain ⟨b,fb,sb⟩ := Launch.Machine.popFrame fa
    (c := ⟨0xedd,[0x5b]⟩) (pinnededd p.wide)
    0xede 3 1 (opedd p.wide).step (opedd p.wide).writes rfl rfl rfl
  obtain ⟨c,fc,sc⟩ := Launch.Machine.popFrame fb
    (c := ⟨0xede,[0x41,0x5c]⟩) (pinnedede p.wide)
    0xee0 12 2 (opede p.wide).step (opede p.wide).writes rfl rfl rfl
  obtain ⟨d,fd,sd⟩ := Launch.Machine.popFrame fc
    (c := ⟨0xee0,[0x41,0x5e]⟩) (pinnedee0 p.wide)
    0xee2 14 2 (opee0 p.wide).step (opee0 p.wide).writes rfl rfl rfl
  obtain ⟨e,fe,se⟩ := Launch.Machine.popFrame fd
    (c := ⟨0xee2,[0x41,0x5f]⟩) (pinnedee2 p.wide)
    0xee4 15 2 (opee2 p.wide).step (opee2 p.wide).writes rfl rfl rfl
  obtain ⟨f,ff,sf⟩ := Launch.Machine.popFrame fe
    (c := ⟨0xee4,[0x5d]⟩) (pinnedee4 p.wide)
    0xee5 5 1 (opee4 p.wide).step (opee4 p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (ff.site (c := ⟨0xee5,[0xc3]⟩) (pinnedee5 p.wide)) ff.bank.used.1
    (by rw [ff.bank.top]; exact limit) rfl rfl
  have up := (((sb.toAscent.add sc.toAscent).add sd.toAscent).add se.toAscent).add sf.toAscent
  have base : stackPtr f = stackPtr root := by
    rw [up.rsp,sp,← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact depth
    · change (stackPtr s).toNat + 40 < 2^64
      rw [depth]
      exact (stackPtr root).isLt
  have edgeedd := CertStep.ofStep (atFrame fa) (opedd p.wide)
    ⟨fa.rip,fa.bank.used.1⟩ (pinnededd p.wide) (by decide)
    (by rw [fb.rip]; decide) sb.step
  have edgeede := CertStep.ofStep (atFrame fb) (opede p.wide)
    ⟨fb.rip,fb.bank.used.1⟩ (pinnedede p.wide) (by decide)
    (by rw [fc.rip]; decide) sc.step
  have edgeee0 := CertStep.ofStep (atFrame fc) (opee0 p.wide)
    ⟨fc.rip,fc.bank.used.1⟩ (pinnedee0 p.wide) (by decide)
    (by rw [fd.rip]; decide) sd.step
  have edgeee2 := CertStep.ofStep (atFrame fd) (opee2 p.wide)
    ⟨fd.rip,fd.bank.used.1⟩ (pinnedee2 p.wide) (by decide)
    (by rw [fe.rip]; decide) se.step
  have edgeee4 := CertStep.ofStep (atFrame fe) (opee4 p.wide)
    ⟨fe.rip,fe.bank.used.1⟩ (pinnedee4 p.wide) (by decide)
    (by rw [ff.rip]; decide) sf.step
  have done := CertStep.ofStep (atFrame ff) (opee5 p.wide)
    ⟨⟨ff.rip,ff.bank.used.1⟩,by rw [ff.bank.top]; exact limit⟩ (pinnedee5 p.wide)
    (by decide) (by rw [last.rip,ff.bank.top]; exact safe.edge 0xee5) last.step
  have room := (stackPtr root).isLt
  have rise {x y : Slot.CPU} (up : stackPtr y = stackPtr x + 8)
      (ht : (stackPtr x).toNat + 8 ≤ (stackPtr root).toNat) :
      (stackPtr y).toNat = (stackPtr x).toNat + 8 := by
    rw [up,BitVec.toNat_add_of_lt]
    · rfl
    · exact Nat.lt_of_le_of_lt ht room
  have rb := rise (x := a) (y := b) sb.rsp (by rw [sp]; omega)
  rw [sp] at rb
  have rc := rise (x := b) (y := c) sc.rsp (by omega)
  have rd := rise (x := c) (y := d) sd.rsp (by omega)
  have re := rise (x := d) (y := e) se.rsp (by omega)
  have pop1 := KeptWalk.still (top := receiveTop root) edgeedd sb.mem (protectedAddress fb.rip)
  have pop2 := KeptWalk.still (top := receiveTop root) edgeede sc.mem (protectedAddress fc.rip)
  have pop3 := KeptWalk.still (top := receiveTop root) edgeee0 sd.mem (protectedAddress fd.rip)
  have pop4 := KeptWalk.still (top := receiveTop root) edgeee2 se.mem (protectedAddress fe.rip)
  have pop5 := KeptWalk.still (top := receiveTop root) edgeee4 sf.mem (protectedAddress ff.rip)
  have leave := KeptWalk.still (top := receiveTop root) done last.mem
    (protectedAddress (last.rip.trans ff.bank.top) ordinary)
  have path : KeptWalk (receiveTop root) (stackPtr root).toNat s t :=
    (((((((KeptWalk.reads pa).raise (by omega)).join
      (pop1.raise (by rw [sp]; omega))).join (pop2.raise (by omega))).join
      (pop3.raise (by omega))).join (pop4.raise (by omega))).join
      (pop5.raise (by omega))).join (leave.raise (Nat.le_of_eq (congrArg BitVec.toNat base)))
  refine ⟨t,path,
    ff.pop last.ready (last.rip.trans ff.bank.top) last.mem last.rsp,
    by rw [last.rsp,base],last.mem.trans (up.mem.trans pa.mem),?_,?_⟩
  · rw [last.keep 0 (by decide),sf.keep 0 (by decide),se.keep 0 (by decide),
      sd.keep 0 (by decide),sc.keep 0 (by decide),sb.keep 0 (by decide),ga]
    rfl
  intro j free
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at free
  rcases free with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [last.keep 3 (by decide),sf.keep 3 (by decide),se.keep 3 (by decide),
      sd.keep 3 (by decide),sc.keep 3 (by decide),sb.set]
  · rw [last.keep 5 (by decide),sf.set]
  · rw [last.keep 12 (by decide),sf.keep 12 (by decide),se.keep 12 (by decide),
      sd.keep 12 (by decide),sc.set]
  · rw [last.keep 13 (by decide),sf.keep 13 (by decide),se.keep 13 (by decide),
      sd.keep 13 (by decide),sc.keep 13 (by decide),sb.keep 13 (by decide),ga]
    exact r13
  · rw [last.keep 14 (by decide),sf.keep 14 (by decide),se.keep 14 (by decide),sd.set]
  · rw [last.keep 15 (by decide),sf.keep 15 (by decide),se.set]

theorem safeWindowCall (p : Fr s 0xec2 (n+1) vs) (rd : DataReadable s 0x10002f2bc 4)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, WindowCall s t n vs ∧ KeptWalk (stackPtr s).toNat (stackPtr s).toNat s t := by
  obtain ⟨a,pa,seq,flags,data,len,keep⟩ := safeWindowArguments
    ⟨p.mapped,p.ready,p.wide,p.rip⟩ rd
  have sp : stackPtr a = stackPtr s := keep 4 (by decide)
  have qa : Fr a 0xed1 (n+1) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  obtain ⟨t,et⟩ := pa.toAt.call qa.bank.room 0x3f4 0xed6 0xfffff51e
    (pinneded1 p.wide) rfl rfl (by decide)
  obtain ⟨qt,dt,ct⟩ := Clock.pushedFrame qa et
  have depth : (stackPtr t).toNat + 8 = (stackPtr a).toNat := dt.rsp
  rw [sp] at depth ct
  have edge := CertStep.ofStep pa.toAt (oped1 p.wide)
    ⟨pa.ip,qa.bank.room⟩ (pinneded1 p.wide) (by decide)
    (by rw [et.rip]; decide) et.step
  have walk : KeptWalk (stackPtr s).toNat (stackPtr s).toNat s t :=
    (KeptWalk.reads pa).follow (.store edge (.stack ct (by omega))
      (protectedAddress qt.rip) ct (Nat.le_refl _)) sp
  refine ⟨t,⟨walk.walk,qt,?_,?_,?_,?_,depth,?_,(Binary.Change.still pa.mem).then ct⟩,walk⟩
  · exact (et.keep 7 (by decide)).trans seq
  · exact (et.keep 6 (by decide)).trans flags
  · exact (et.keep 2 (by decide)).trans data
  · exact (et.keep 1 (by decide)).trans len
  intro j free
  have split : ∀ r : Reg, r ∉ ([1,2,4,6,7] : List Reg) →
      r ∉ ([4] : List Reg) ∧ r ∉ ([1,2,6,7] : List Reg) := by decide
  exact (et.keep j (split j free).1).trans (keep j (split j free).2)

theorem safeCallPoll (p : Fr s 0xe2c (n+1) vs)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, Direct s t 0x75d 0xe31 n vs ∧ KeptWalk (stackPtr s).toNat (stackPtr s).toNat s t := by
  have h : At s 0xe2c := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,et⟩ := h.call p.bank.room 0x75d 0xe31 0xfffff92c
    (pinnede2c p.wide) rfl rfl (by decide)
  obtain ⟨qt,dt,ct⟩ := Clock.pushedFrame p et
  have edge := CertStep.ofStep h (ope2c p.wide)
    ⟨h.ip,p.bank.room⟩ (pinnede2c p.wide) (by decide)
    (by rw [et.rip]; decide) et.step
  have walk : KeptWalk (stackPtr s).toNat (stackPtr s).toNat s t :=
    .store edge (.stack ct (by omega)) (protectedAddress qt.rip) ct (Nat.le_refl _)
  exact ⟨t,⟨walk.walk,qt,dt.rsp,et.keep,ct⟩,walk⟩

theorem Tail.safeUpdate (h : Tail root s 0xec2 36 vs)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, KeptWalk (receiveTop root) (stackPtr s).toNat s t ∧ WindowCall s t 35 (savedWords root vs) ∧
      SendArgs t (updateStamp z p) [] ∧ StampAt t (updateStamp z p) ∧
      NetworkAt t cfg z p ∧ Enabled z (.update p.rcvNxt p.window) ∧
      memLoad t.external Global.state 32 = memLoad s.external Global.state 32 := by
  obtain ⟨t,call,safe⟩ := safeWindowCall (n := 35) h.frame (net.access.read (by decide)) high
  obtain ⟨args,stamp,route,access,sock,peer,en⟩ :=
    call.ready reach net.sock online net.peer net.route net.access
  have floorT := call.frame.bank.free.low
  have dep := call.depth
  have same := SameTransport.above call.delta
    (Nat.le_trans (by decide : _ ≤ floor) (by omega))
  have limit : (stackPtr s).toNat ≤ receiveTop root := by
    have := h.depth
    unfold receiveTop
    omega
  exact ⟨t,safe.mono limit,call,args,stamp,⟨sock,peer,route,access⟩,en,same.load _ _ (by decide)⟩

theorem Tail.safeUpdated (h : Tail root s 0xec2 36 vs)
    (call : WindowCall s a 35 (savedWords root vs))
    (frame : Fr t 0xed6 0 (savedWords root vs))
    (sp : stackPtr t = stackPtr a + 8)
    (kept : Kept a t) :
    ∃ u, KeptWalk (receiveTop root) (stackPtr root).toNat t u ∧ u.external = t.external ∧
      Tail root u 0xeda 0 vs ∧ gpr u 3 = gpr s 3 := by
  obtain ⟨u,path,f,g⟩ := safeAfterUpdate frame
  have stack : stackPtr t = stackPtr s := by
    rw [sp,← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact call.depth
    · change (stackPtr a).toNat + 8 < 2^64
      rw [call.depth]
      exact (stackPtr s).isLt
  have top : stackPtr u = stackPtr t := congrFun g 4
  have below : (stackPtr t).toNat ≤ (stackPtr root).toNat := by
    rw [stack,← h.depth]
    exact Nat.le_add_right _ _
  exact ⟨u,(KeptWalk.reads path).raise below,path.mem,⟨f,by rw [top,stack,h.depth],
      by rw [g,kept 13 (by decide),call.kept 13 (by decide),h.r13]⟩,
    by rw [g,kept 3 (by decide),call.kept 3 (by decide)]⟩

theorem Tail.safeReturned (h : Tail root s 0xeda n (pcAt 0x16e4 :: vs)) :
    ∃ t, KeptWalk (receiveTop root) (stackPtr root).toNat s t ∧ Fr t 0x16e4 0 vs ∧ stackPtr t = stackPtr root + 8 ∧
      t.external = s.external ∧ gpr t 0 = gpr s 3 ∧ Kept root t :=
  safeFinish h.frame (Nat.lt_of_lt_of_le (by decide) h.frame.wide) (by decide) h.depth h.r13

theorem Loop.safePoll (h : Loop root s 0xe2c vs)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ a, KeptWalk (receiveTop root) (stackPtr s).toNat s a ∧ Direct s a 0x75d 0xe31 35 (savedWords root vs) ∧ NetworkAt a cfg z p := by
  obtain ⟨a,call,walk⟩ := safeCallPoll (n := 35) h.frame high
  have floorA := call.frame.bank.free.low
  have depth := call.depth
  have limit : (stackPtr s).toNat ≤ receiveTop root := by
    have := h.depth
    unfold receiveTop
    omega
  exact ⟨a,walk.mono limit,call,net.above reach call.delta
    (Nat.le_trans (by decide : 0x100060130 ≤ floor) (by omega))⟩

theorem Loop.safePolledBranch (h : Loop root s 0xe31 vs) :
    ∃ t, KeptWalk (receiveTop root) (stackPtr s).toNat s t ∧ t.external = s.external ∧ gpr t = gpr s ∧
      (Loop root t 0xeda vs ∨ Loop root t 0xe39 vs) := by
  obtain ⟨t,path,g⟩ := safeAfterPoll (Bio.atFrame h.frame)
  have sp : stackPtr t = stackPtr s := congrFun g 4
  have keep : Keep s t [0,3] := fun j _ => congrFun g j
  refine ⟨t,.reads path,path.mem,g,?_⟩
  split at path
  · exact .inl (h.readOnly (Bio.afterFrame h.frame path.toProtectedPath.pollPath sp) path.mem keep)
  · exact .inr (h.readOnly (Bio.afterFrame h.frame path.toProtectedPath.pollPath sp) path.mem keep)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
