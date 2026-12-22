import Harness.Proofs.ProcessTransportAppReadCall
import Harness.Proofs.ProcessTransportAppReadTests

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s t b u : Slot.CPU} {i j : Nat} {bs : Bytes} {env : Environment Slot.Mem}

abbrev bank (root : Slot.CPU) := readBank root (pcAt 0x2368)

structure Inside (root s : Slot.CPU) (i : Nat) : Prop where
  point : Point s i 6 (bank root)
  sp : stackPtr s + 8 + 8 + 8 + 8 + 8 = stackPtr root
  dist : (stackPtr s).toNat + 40 = (stackPtr root).toNat
  r12 : gpr s 12 = gpr root 12
  r13 : gpr s 13 = gpr root 13
  delta : ReadDelta root s (stackPtr root).toNat
  flags : SameFlags root s

structure Request (root s : Slot.CPU) (i : Nat) : Prop extends Inside root s i where
  out : gpr s 15 = Secure.inBuf
  len : gpr s 14 = 16384
  err : gpr s 3 = 0xffffffff
  space : WritableRange s Secure.inBuf 16384
  verified : memLoad root.external verifiedAddr 8 = 1

structure Exit (root s : Slot.CPU) (bs : Bytes) : Prop extends Inside root s 0x1812 where
  answer : (dword s 3).setWidth 64 = if bs = [] then 0xffffffff else BitVec.ofNat 64 bs.length
  bound : bs.length ≤ 16384
  bytes : Resident s.external Secure.inBuf bs
  gated : bs ≠ [] → memLoad root.external verifiedAddr 8 = 1

theorem Inside.next (h : Inside root s i) (pt : Point t j 6 (bank root))
    (sp : stackPtr t = stackPtr s) (h12 : gpr t 12 = gpr s 12) (h13 : gpr t 13 = gpr s 13)
    (delta : ReadDelta s t (stackPtr s).toNat) (flags : SameFlags s t) :
    Inside root t j :=
  ⟨pt,by rw [sp,h.sp],by rw [sp,h.dist],h12.trans h.r12,h13.trans h.r13,
    h.delta.join (delta.widen (by have := h.dist; omega)),h.flags.then flags⟩

theorem Inside.moved (h : Inside root s i) (path : AppSend.Path s t j)
    (sp : gpr t 4 = gpr s 4) (h12 : gpr t 12 = gpr s 12) (h13 : gpr t 13 = gpr s 13) :
    Inside root t j :=
  h.next (h.point.after (.same path.mem) path.ready path.ip sp) sp h12 h13
    (Delta.same path.mem).forRead (flags_same path.mem)

theorem Inside.timer (h : Inside root s i) (pt : Point t j 6 (bank root))
    (timer : Stable env s t) : Inside root t j :=
  h.next pt timer.sp (timer.kept 12 (by decide)) (timer.kept 13 (by decide))
    timer.delta.forRead timer.flags

theorem Inside.failed (h : Inside root s 0x1812) (err : gpr s 3 = 0xffffffff) : Exit root s [] :=
  ⟨h,by rw [dword,err]; rfl,by decide,emptyBlock _,fun ne => False.elim (ne rfl)⟩

theorem start (p : Point root 0x178d 11 [pcAt 0x2368]) (out : gpr root 7 = Secure.inBuf)
    (len : gpr root 6 = 16384) (space : WritableRange root Secure.inBuf 16384) :
    ∃ t, Segment root t ∧ SameTransport root t ∧
      (Exit root t [] ∨ Request root t 0x17ab) := by
  obtain ⟨s,ps,ws,same,delta,flags,sp,dist,keep⟩ := enter p
  have h : Inside root s 0x1797 :=
    ⟨ps,sp,dist,keep 12 (by decide),keep 13 (by decide),delta.forRead,flags⟩
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start ps.here).edit (op := op1797 ps.wide) 0x179c 3
    0xffffffff (pinned1797 ps.wide) ps.rip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op179c ps.wide) 0x17a3 (pinned179c ps.wide)
    ⟨pa.ip,ps.acc.verified.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op17a3 ps.wide) 0x1812 0x17a5 5
    (pinned17a3 ps.wide) pb.ip rfl rfl
  have test : cond b 5 = !(memLoad s.external verifiedAddr 8 == 1) := by
    have f : CoreTransfer.status b = cmpSpec (memLoad a.external verifiedAddr 8) 1 :=
      sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,pa.mem]
  rw [test] at pc
  by_cases one : memLoad s.external verifiedAddr 8 = 1
  case neg =>
    rw [show (memLoad s.external verifiedAddr 8 == 1) = false from
      Bool.eq_false_iff.mpr (mt beq_iff_eq.mp one)] at pc
    have stopped : Inside root c 0x1812 :=
      h.moved pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    exact ⟨c,ws.join (.ofPath pc),same.trans (unchanged pc.mem),
      .inl (stopped.failed (by rw [gc,gb,ga]; rfl))⟩
  rw [one] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op17a5 ps.wide) 0x17a8 14 (gpr c 6)
    (pinned17a5 ps.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op17a8 ps.wide) 0x17ab 15 (gpr d 7)
    (pinned17a8 ps.wide) pd.ip rfl rfl
  have next := h.moved pe (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl)
  exact ⟨e,ws.join (.ofPath pe),same.trans (unchanged pe.mem),.inr ⟨next,
    by rw [ge,gd,gc,gb,ga]; exact (keep 7 (by decide)).trans out,
    by rw [ge,gd,gc,gb,ga]; exact (keep 6 (by decide)).trans len,
    by rw [ge,gd,gc,gb,ga]; rfl,space.move next.delta.change,
    (flags.byte (a := verifiedAddr) (.inl rfl)).symm.trans one⟩⟩

theorem Request.checked (h : Request root s 0x17ab)
    (pt : Point b 0x17b0 6 (bank root)) (timer : Stable env s b) :
    ∃ t, Segment b t ∧ SameTransport b t ∧
      (Exit root t [] ∨ Request root t 0x17c7) := by
  obtain ⟨t,path,g⟩ := testTime pt
  have next := (h.toInside.timer pt timer).moved path (congrFun g 4) (congrFun g 12) (congrFun g 13)
  have err := (congrFun g 3).trans ((timer.kept 3 (by decide)).trans h.err)
  refine ⟨t,.ofPath path,unchanged path.mem,?_⟩
  split at next
  · exact .inr ⟨next,(congrFun g 15).trans ((timer.kept 15 (by decide)).trans h.out),
      (congrFun g 14).trans ((timer.kept 14 (by decide)).trans h.len),err,
      h.space.move (timer.delta.join (.same path.mem)).change,h.verified⟩
  · exact .inl (next.failed err)

theorem Exit.finish (h : Exit root s bs) :
    ∃ t, (∃ b, AppSend.CleanWalk s b ∧ b.RIP = pcAt 0x181e ∧ ServiceStep b t) ∧
      SameTransport s t ∧ Result root t bs ∧ dword t 0 = dword s 3 ∧
      AppSend.Unchanged s t := by
  obtain ⟨t,path,guarded,ready,ip,sp,mem,ans,bx,g14,g15,bp,kt⟩ := leave h.point
  refine ⟨t,path,unchanged mem,⟨ready,ip,by rw [sp,h.sp],?_,
    h.delta.join (Delta.same mem).forRead,h.flags.then (flags_same mem),
    ans.trans h.answer,h.bound,by rw [mem]; exact h.bytes,h.gated⟩,?_,guarded⟩
  · intro j hj
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact bx
    · exact bp
    · exact (kt 12 (by decide)).trans h.r12
    · exact (kt 13 (by decide)).trans h.r13
    · exact g14
    · exact g15
  · rw [dword,ans]; exact lowDword _

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
