import Harness.Proofs.ServiceHighPostTraceLink

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i t : Nat} {root s : Slot.CPU}
  {z : Socket} {peer : Peer} {key body : Bytes}

theorem readResponse (rt : Routines) (p : Setup r k t root)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (c : Current r k n i t z s) (h : Online r k z peer s)
    (history : ActiveSetup r k i) (allocator : ArenaBefore r k i) (prior : PostHistory r k i)
    (q : AfterSend root s (pcAt 0x4aed) 0x1bca body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n i t root := by
  obtain ⟨u,path,args,push,moved,back⟩ := rt.moves.response ready q yes d
  apply ServiceTrace.Through.bind (c.walk rt p path args.point.rip)
  rintro j ij _ _ ⟨next,ordinary⟩
  have setup := history.advance ij (NoReset.low ordinary)
  have entry := h.advance c.reach push.stack args.point.top
  apply ServiceTrace.Through.bind (rt.response p.run next.lo next.hi next.here next.reach
    p.keyed entry.phase entry.net args (p.callee q.frame push.dist) setup (PostHistory.low prior ij ordinary))
  rintro l jl lt _ ⟨y,other,v,raw,here,reach,phase,net,result,active,continued⟩
  have frame := back result.ready result.rip result.sp result.kept result.delta
  obtain ⟨w,trail,clean,ans⟩ := rt.moves.parsed frame
  have cert : CertPath (zone := SiteScope.all) v w 0x1b5f := by
    letI : SiteScope := SiteScope.noFill
    exact CertPath.mk (zone := SiteScope.all) trail.toAt
      (CleanProtectedWalk.forgetWalk trail.walk) trail.mem
  have bound : (stackPtr u).toNat ≤ (stackPtr root).toNat := by
    have := q.frame.dist
    have := push.dist
    omega
  have arrived := entry.restart phase net result.delta.flags
  exact Trace.close rt p (next.next jl lt here reach) arrived.finishable
    (fun _ => active) (fun _ => allocator.mono (Nat.le_trans ij jl)) (fun _ => continued) trail
    (.parsed clean moved result cert ans bound)

theorem sendBody (rt : Routines) (p : Setup r k t root)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (c : Current r k n i t z s) (h : Online r k z peer s)
    (history : ActiveSetup r k i) (allocator : ArenaBefore r k i) (prior : PostHistory r k i)
    (q : AfterSend root s (pcAt 0x4aed) 0x1bbb body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n i t root := by
  obtain ⟨u,path,point,push,args,len,aligned,back⟩ := rt.moves.body q yes
  apply ServiceTrace.Through.bind (c.walk rt p path point.rip)
  rintro j ij _ _ ⟨next,ordinary⟩
  have setup := history.advance ij (NoReset.low ordinary)
  have entry := h.advance c.reach push.stack point.top
  apply ServiceTrace.Through.bind (rt.send (ra := 0x1bca) p.run next.lo next.hi next.here
    next.reach p.keyed entry.phase entry.net (by decide) point args.src len
    (Nat.le_trans args.high (by decide))
    (.inr ⟨Nat.le_trans (by decide) args.low,Nat.le_trans args.high (by decide)⟩)
    (p.callee q.frame push.dist) aligned setup (PostHistory.low prior ij ordinary))
  rintro l jl lt _ ⟨y,other,v,ok,env,here,reach,phase,net,sent,active,continued⟩
  obtain ⟨tr,after⟩ := back sent
  have moved := d.join ((PostDelta.tls tr.delta).widen (by have := q.frame.dist; omega))
  have arrived := h.restart phase net tr.flags
  have later := next.next jl lt here reach
  have initialized := allocator.mono (Nat.le_trans ij jl)
  by_cases no : dword v 0 = 0
  · exact Trace.reject rt p later arrived.finishable (fun _ => active)
      (fun _ => initialized) (fun _ => continued) after.frame moved
      (.inr (.inr (.inr rfl))) no (fun _ => after.zero)
  exact readResponse rt p ready later arrived active initialized continued after moved no

theorem sendRequest (rt : Routines) (p : Setup r k t root)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (c : Current r k n i t z s) (h : Online r k z peer s)
    (history : ActiveSetup r k i) (allocator : ArenaBefore r k i) (prior : PostHistory r k i)
    (q : BeforeHeader root s (pcAt 0x4aed) 0x1b00 key body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0)
    (zero : gpr s 3 = 0) : Outcome r k n i t root := by
  obtain ⟨a,u,path,args⟩ := rt.header q yes
  apply ServiceTrace.Through.bind (c.walk rt p path args.point.rip)
  rintro j ij _ _ ⟨next,ordinary⟩
  have setup := history.advance ij (NoReset.low ordinary)
  have low : Secure.globalEnd ≤ (stackPtr s).toNat - 64 := by have := q.frame.point.high; omega
  have entry := h.advance c.reach args.change low
  apply ServiceTrace.Through.bind (rt.send (ra := 0x1bbb) p.run next.lo next.hi next.here
    next.reach p.keyed entry.phase entry.net (by decide) args.point args.payload args.len
    args.fit (.inl args.off) (p.callee q.frame args.dist)
    (by rw [args.sp,q.frame.aligned,stackBuf,stackBuf,args.fixed 5 (by decide)]) setup
    (PostHistory.low prior ij ordinary))
  rintro l jl lt _ ⟨y,other,v,ok,env,here,reach,phase,net,sent,active,continued⟩
  obtain ⟨tr,after⟩ := resumeHeader q zero args sent
  have moved := d.join ((PostDelta.tls tr.delta).widen (by have := q.frame.dist; omega))
  have arrived := h.restart phase net tr.flags
  have later := next.next jl lt here reach
  have initialized := allocator.mono (Nat.le_trans ij jl)
  by_cases no : dword v 0 = 0
  · exact Trace.reject rt p later arrived.finishable (fun _ => active)
      (fun _ => initialized) (fun _ => continued) after.frame moved
      (.inr (.inr (.inl rfl))) no (fun _ => after.zero)
  exact sendBody rt p ready later arrived active initialized continued after moved no

theorem beginTurn (rt : Routines) (p : Setup r k t root)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (c : Current r k n i t z s) (h : Online r k z peer s)
    (history : ActiveSetup r k i) (allocator : ArenaBefore r k i) (prior : PostHistory r k i)
    (q : BeforeHeader root s (pcAt 0x4aed) 0x1af5 key body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n i t root := by
  obtain ⟨u,path,point,push,back⟩ := rt.moves.turn q yes
  apply ServiceTrace.Through.bind (c.walk rt p path point.rip)
  rintro j ij _ _ ⟨next,ordinary⟩
  have entry := h.advance c.reach push.stack point.top
  apply ServiceTrace.Through.bind (rt.turn p.run next.lo next.hi next.here point
    (push.change.write (d.change.write ready.start.deadline)))
  rintro l jl lt _ ⟨v,value,here,result,same,clock⟩
  have b := back result
  have moved := d.join (b.delta.widen (by have := q.frame.dist; omega))
  obtain ⟨a,stack,deadline⟩ := result.change
  have net := entry.net.preserve next.reach same ((entry.net.access.keep stack).keep deadline)
  have arrived := h.restart entry.phase net b.flags
  have later := next.next jl lt here next.reach
  have initialized := allocator.mono (Nat.le_trans ij jl)
  have clean := CleanLow.join ordinary clock
  have setup := history.advance (Nat.le_trans ij jl) (NoReset.low clean)
  have continued := PostHistory.low prior (Nat.le_trans ij jl) clean
  by_cases no : dword v 0 = 0
  · exact Trace.reject rt p later arrived.finishable (fun _ => setup)
      (fun _ => initialized) (fun _ => continued) b.here.frame moved
      (.inr (.inl rfl)) no (fun _ => b.zero)
  exact sendRequest rt p ready later arrived setup initialized continued b.here moved no b.zero

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Trace
