import Harness.Proofs.ProcessTransportAppFinishHistoryClose
import Harness.Proofs.ServiceHighPostTraceSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state
variable {root : Nat}

theorem Visit.releaseHistory {start call back : Nat} {f : SecureForeign}
    (link : Visit r k root t n z s) (run : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) (arena : ArenaBefore r k root)
    (offline : TlsTraceOffline) (p : Point s start 6 vs) (prep : Prepare start call back f)
    (addr : (stackPtr s).toNat = 0x103fef960) (prior : NeedsPost f → PostHistory r k n)
    (safe : WithoutBio f := by unfold WithoutBio; decide) :
    Stopped r k root t ∨ ∃ m w, n < m ∧ Visit r k root t m z w ∧ Point w back 6 vs ∧
      Saved s w ∧ SameTransport s w ∧ (f = .mbedtls_platform_zeroize → Secure.ZeroArena w.external) := by
  obtain ⟨u,v,entry⟩ := prep p
  rcases entry.traceEntry run key arena link addr (disposalBank safe) prior with
    cut | ⟨j,lj,_,_,mid,inside,outer⟩
  · exact .inl cut
  have result := offline run mid.hi mid.here mid.reach inside outer safe
    (entry.point.push entry.push).1.mapped
  rcases mid.toPrefix.follow result with cut | ⟨m,_,pre,w,lt,last,same,res,_⟩
  · exact .inl cut
  obtain ⟨out,save,zero⟩ := entry.resume res safe.1
  exact .inr ⟨m,w,by omega,⟨pre,last,mid.reach⟩,out,save,entry.preserve.trans same,zero⟩

theorem Visit.disposeHistory (link : Visit r k root t n z s) (run : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) (arena : ArenaBefore r k root)
    (offline : TlsTraceOffline) (p : Point s 0x1880 6 vs)
    (addr : (stackPtr s).toNat = 0x103fef960) (prior : PostHistory r k n) :
    Stopped r k root t ∨ ∃ m w, n < m ∧ Visit r k root t m z w ∧ Point w 0x18bf 6 vs ∧
      Saved s w ∧ SameTransport s w ∧ Secure.ZeroArena w.external := by
  rcases link.releaseHistory run key arena offline p stream addr (fun _ => prior) with
    cut | ⟨i,u,li,hi,pi,si,ti,_⟩
  · exact .inl cut
  have addrI : (stackPtr u).toNat = 0x103fef960 := by rw [si.sp,addr]
  rcases hi.releaseHistory run key arena offline pi config addrI
      (fun need => False.elim ((by decide : ¬ NeedsPost .mbedtls_ssl_config_free) need)) with
    cut | ⟨j,v,lj,hj,pj,sj,tj,_⟩
  · exact .inl cut
  have addrJ : (stackPtr v).toNat = 0x103fef960 := by rw [sj.sp,addrI]
  rcases hj.releaseHistory run key arena offline pj roots addrJ
      (fun need => False.elim ((by decide : ¬ NeedsPost .mbedtls_x509_crt_free) need)) with
    cut | ⟨l,w,ll,hl,pl,sl,tl,_⟩
  · exact .inl cut
  have addrL : (stackPtr w).toNat = 0x103fef960 := by rw [sl.sp,addrJ]
  rcases hl.releaseHistory run key arena offline pl psa addrL
      (fun need => False.elim ((by decide : ¬ NeedsPost .mbedtls_psa_crypto_free) need)) with
    cut | ⟨o,x,lo,ho,po,so,to',_⟩
  · exact .inl cut
  have addrO : (stackPtr x).toNat = 0x103fef960 := by rw [so.sp,addrL]
  rcases ho.releaseHistory run key arena offline po allocator addrO
      (fun need => False.elim ((by decide : ¬ NeedsPost .mbedtls_memory_buffer_alloc_free) need)) with
    cut | ⟨q,y,lq,hq,pq,sq,tq,_⟩
  · exact .inl cut
  have addrQ : (stackPtr y).toNat = 0x103fef960 := by rw [sq.sp,addrO]
  rcases hq.releaseHistory run key arena offline pq zero addrQ
      (fun need => False.elim ((by decide : ¬ NeedsPost .mbedtls_platform_zeroize) need)) with
    cut | ⟨m,b,lm,hm,pm,sm,tm,arena⟩
  · exact .inl cut
  exact .inr ⟨m,b,by omega,hm,pm,si.join (sj.join (sl.join (so.join (sq.join sm)))),
    ti.trans (tj.trans (tl.trans (to'.trans (tq.trans tm)))),arena rfl⟩

theorem Visit.cleanupHistory (link : Visit r k root t n z s) (run : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) (arena : ArenaBefore r k root)
    (offline : TlsTraceOffline) (close : CleanClose) (p : Point s 0x1863 6 vs)
    (online : memLoad s.external connectedAddr 8 = 1 → CloseWait s (AppWalk.config r k) z)
    (addr : (stackPtr s).toNat = 0x103fef960) (prior : PostHistory r k n) :
    Stopped r k root t ∨ ∃ m y u, n < m ∧ Visit r k root t m y u ∧
      Point u 0x18c5 6 vs ∧ Cleared s u y := by
  rcases link.selectHistory run close prior p online addr with
    cut | ⟨i,y,b,li,ib,hist,pb,first⟩
  · exact .inl cut
  obtain ⟨c,pc,wc,spc,zero,keep,connected,dc⟩ := afterClose pb
  rcases Visit.progressHistory run ib hist wc (by rw [pb.rip,pc.rip]; decide) with
    cut | ⟨j,lj,jc,atFree,_⟩
  · exact .inl cut
  rcases jc.disposeHistory run key arena offline pc (by rw [spc,first.sp,addr]) atFree with
    cut | ⟨l,e,ll,le,pe,he,same,cleared⟩
  · exact .inl cut
  obtain ⟨u,pu,wu,gu,started,du⟩ := AppFinish.clearStarted pe
    ((he.kept 3 (by decide)).trans zero)
  rcases wu.progress run le (by rw [pe.rip,pu.rip]; decide) with cut | ⟨m,lm,last,_⟩
  · exact .inl cut
  have sp := spc.trans first.sp
  have spe := he.sp.trans sp
  have delta := (first.delta.join (Delta.flag dc (.inr (.inl rfl)) p.top)).join
    (sp ▸ he.delta)
  refine .inr ⟨m,y,u,by omega,last,pu,(congrFun gu 4).trans spe,
    delta.join (Delta.flag du (.inr (.inr rfl)) p.top),?_,⟨?_,?_,started,?_⟩,?_⟩
  · intro j hj ne
    rw [gu,he.kept j hj,keep j hj ne,first.kept j hj]
  · rw [du.other _ (by decide),he.flags _ (.inl rfl),dc.other _ (by decide),first.verified]
  · rw [du.other _ (by decide),he.flags _ (.inr (.inl rfl)),connected]
  · intro i hi
    rw [du.other _ (.inr ?_)]
    · exact cleared i hi
    · change 0x10006012c + 1 ≤ (bump arenaAddr i).toNat
      change i < 0x100000 at hi
      rw [bump,BitVec.toNat_add_of_lt] <;>
        simp only [show arenaAddr.toNat = 0x100060130 by rfl,BitVec.toNat_ofNat] <;> omega
  · intro yes
    obtain ⟨sock,idle⟩ := first.idle yes
    have transport := ((SameTransport.above dc (by decide)).trans same).trans
      (SameTransport.above du (by decide))
    exact ⟨sock.preserve last.reach.tracked.valid.1 transport,idle⟩

theorem traceFinish (offline : TlsTraceOffline)
    (online : TlsTraceOnline) (clock : AppRead.RegularClock) (close : CleanClose) :
    HighPost.TraceFinish := by
  intro r k t i z s run lo hi here reach key point room verified live sp setup arena history
  have link : Visit r k i t i z s :=
    ⟨⟨lo,Nat.le_refl _,hi,fun _ a b => (Nat.not_lt_of_ge a b).elim⟩,here,reach⟩

  obtain ⟨b,pb,hb,gb,mb⟩ := startedTest point
  split at pb
  · rename_i skip
    have started : memLoad s.external startedAddr 8 ≠ 1 := by simpa using skip
    obtain ⟨u,wu,atEnd,spu,kept,mu⟩ := quickReturn pb.toFrame
    rcases (hb.path.join wu).trace run link with cut | ⟨m,le,last,_⟩
    · exact .inl cut
    have save := Saved.read gb mb
    exact .inr ⟨m,le,last.hi,last.regular,z,u,last.here,last.reach,
      atEnd.ready,atEnd.ip,by rw [spu,save.sp],thenKept save.kept kept,
      .same (mu.trans mb),fun yes => (started yes).elim,fun _ => ⟨mu.trans mb,rfl⟩,
      fun yes => (started yes).elim⟩
  rename_i entered
  have started : memLoad s.external startedAddr 8 = 1 := by simpa using entered
  have marked := history started
  have installed := arena started
  have initial : memLoad s.external connectedAddr 8 = 1 → Active r k i t i z s :=
    fun yes => ⟨link,(live yes).1,setup yes,(live yes).2⟩
  have start := Saved.read gb mb
  obtain ⟨c,w,pc,_,ec,dc,spc,dist,fc,tc,kc⟩ := enterStack pb
  rcases Visit.progressHistory run link marked (hb.path.join ec)
      (by rw [point.rip,pc.rip]; decide) with cut | ⟨l,li,ic,recorded,low⟩
  · exact .inl cut
  have flags := start.flags.then fc
  have conn := flags.byte (a := connectedAddr) (.inr (.inl rfl))
  have ver := flags.byte (a := verifiedAddr) (.inl rfl)
  rw [start.sp] at dist
  have frame : (stackPtr c).toNat = 0x103fef960 := by
    have pos : (stackPtr s).toNat = 0x103fef978 := by rw [sp] <;> rfl
    omega
  have active : memLoad c.external connectedAddr 8 = 1 → Active r k i t l z c :=
    fun yes => (initial (conn.symm.trans yes)).preserve run.view ic
      ((sameMemory mb).trans tc) (Nat.le_of_lt li) low
  rcases ic.notifyHistory run key online clock recorded pc (by rw [conn,ver]; exact verified)
      active frame ⟨_,_,_,rfl⟩ installed with cut | ⟨j,y,e,lj,je,post,pe,se,wait⟩
  · exact .inl cut
  rcases je.cleanupHistory run key installed offline close pe wait
      (by rw [se.sp,frame]) post with cut | ⟨l',x,f,ll,lf,pf,sf⟩
  · exact .inl cut
  obtain ⟨u,wu,out,spu,mu,bx,bp,ku⟩ := leaveStack pf
  rcases wu.trace run lf with cut | ⟨m,lm,last,_⟩
  · exact .inl cut
  have preDelta := start.delta.join (start.sp ▸ dc)
  have middle := se.delta.join (se.sp ▸ sf.delta)
  have delta := preDelta.join (middle.widen (Nat.le.intro dist))
  refine .inr ⟨m,last.fromRoot,last.hi,last.regular,x,u,last.here,last.reach,
    out.ready,out.ip,?_,?_,delta.join (.same mu),
    fun _ => by rw [mu]; exact sf.scrub,fun ne => (ne started).elim,?_⟩
  · rw [spu,sf.sp,se.sp,spc,start.sp]
  · intro reg hj
    by_cases b3 : reg = 3
    · subst reg
      rw [bx,gb]
    by_cases b5 : reg = 5
    · subst reg
      rw [bp,gb]
    have free : ∀ r ∈ preserved, r ≠ 3 → r ≠ 5 → r ∉ ([3,4,5] : List Reg) := by decide
    rw [ku reg (free reg hj b3 b5),sf.kept reg hj b3,se.kept reg hj,kc reg hj b5,gb]
  · intro _ yes
    have hit := se.flags.byte (a := connectedAddr) (.inr (.inl rfl))
    obtain ⟨sock,idle⟩ := sf.idle (hit.trans (conn.trans yes))
    exact ⟨sock.preserve last.reach.tracked.valid.1 (sameMemory mu),idle⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
