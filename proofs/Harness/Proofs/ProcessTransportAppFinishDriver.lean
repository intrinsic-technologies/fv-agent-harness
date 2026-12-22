import Harness.Proofs.ProcessTransportAppFinishStack
import Harness.Proofs.ProcessTransportAppFinishCalls
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessTransportConnectWait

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

variable {start call back : Nat} {f : SecureForeign}

structure Saved (s u : Slot.CPU) : Prop where
  sp : stackPtr u = stackPtr s
  delta : Delta s u (stackPtr s).toNat
  kept : Kept s u
  flags : SameFlags s u

theorem Saved.join (a : Saved s u) (b : Saved u v) : Saved s v :=
  ⟨b.sp.trans a.sp,a.delta.join (a.sp ▸ b.delta),thenKept a.kept b.kept,a.flags.then b.flags⟩

theorem Saved.read (g : gpr u = gpr s) (mem : u.external = s.external) : Saved s u :=
  ⟨congrFun g 4,.same mem,fun j _ => congrFun g j,flags_same mem⟩

theorem sameMemory (mem : u.external = s.external) : SameTransport s u :=
  fun _ _ => by rw [mem]

theorem Prepared.preserve (h : Prepared s u v vs call back f) : SameTransport s v :=
  (sameMemory h.path.mem).trans (savedPush h.point h.push)

theorem Prepared.resume {w : Slot.CPU} (h : Prepared s u v vs call back f)
    (res : LibraryReturn f v w) (ne : f ≠ .mbedtls_ssl_read) :
    Point w back 6 vs ∧ Saved s w ∧
      (f = .mbedtls_platform_zeroize → Secure.ZeroArena w.external) := by
  obtain ⟨pv,d,flags,dist⟩ := h.point.push h.push
  have delta := d.join ((res.ordinary ne).widen (Nat.le.intro dist))
  have sp : stackPtr w = stackPtr u := by
    have eq : stackPtr w = stackPtr v + 8 := res.back.2
    rw [eq,h.push.sp,pushAddr,BitVec.sub_add_cancel]
  have ip : w.RIP = stackTop v := res.back.1
  have point := h.point.after delta res.ready (ip.trans pv.bank.top) sp
  have saved : Saved u w := ⟨sp,delta,thenKept (singleKept h.push.keep) res.result.1,
    flags.then res.flags⟩
  have pre : Saved s u := ⟨h.sp,.same h.path.mem,h.kept,flags_same h.path.mem⟩
  exact ⟨point,pre.join saved,res.result.2.1⟩

structure Mode where
  cut : Prop
  stack : Nat → Prop
  visit : Nat → Socket → Slot.CPU → Prop
  active : Nat → Socket → Slot.CPU → Prop

abbrev Mode.frame (a : Mode) (s : Slot.CPU) := a.stack (stackPtr s).toNat

def FinishBank (vs : List Word) : Prop :=
  ∃ w b bp, vs = [w,b,bp,pcAt 0x1b97]

structure Driver (a : Mode) (cfg : FilterConfig) : Prop where
  reach : ∀ {n z s}, a.visit n z s → Reach cfg z
  wait : ∀ {n z s}, a.active n z s → CloseWait s cfg z
  ordinary : ∀ {n z s u}, a.visit n z s → Segment s u → s.RIP ≠ u.RIP →
    a.cut ∨ ∃ m, n < m ∧ a.visit m z u
  running : ∀ {n z s u}, a.visit n z s → Segment s u → AppSend.CleanWalk s u →
    AppSend.BeforeClose s.RIP → SameTransport s u → s.RIP ≠ u.RIP →
    a.cut ∨ ∃ m, n < m ∧ a.visit m z u ∧ (a.active n z s → a.active m z u)
  clock : ∀ {n z s vs}, a.active n z s → Point s 0x183b 6 vs → a.frame s →
    a.cut ∨ ∃ m u, n < m ∧ a.visit m z u ∧ a.active m z u ∧
      Point u 0x1840 6 vs ∧ Saved s u
  alert : ∀ {n z s u v vs}, a.active n z s →
    Point s 0x1857 6 vs → Prepared s u v vs 0x185e 0x1863 .mbedtls_ssl_close_notify →
    a.frame s → FinishBank vs →
    a.cut ∨ ∃ m y w, n < m ∧ a.visit m y w ∧ CloseWait w cfg y ∧
      LibraryReturn .mbedtls_ssl_close_notify v w
  close : ∀ {n z s vs}, a.visit n z s → Point s 0x1873 6 vs →
    globalEnd + 320 ≤ (stackPtr s).toNat → CloseWait s cfg z → a.frame s →
    a.cut ∨ ∃ m y u, n < m ∧ a.visit m y u ∧ SocketAt u y ∧
      y.phase = .idle ∧ Point u 0x1878 6 vs ∧ Saved s u
  offline : ∀ {n z s u v vs call back f}, a.visit n z s →
    Prepared s u v vs call back f → WithoutBio f → a.frame s →
    a.cut ∨ ∃ m w, n < m ∧ a.visit m z w ∧ SameTransport v w ∧ LibraryReturn f v w

variable {a : Mode}

theorem Mode.move (a : Mode) (addr : a.frame s) (sp : stackPtr u = stackPtr s) :
    a.frame u := by
  unfold Mode.frame
  rw [sp]
  exact addr

theorem Driver.release (d : Driver a cfg) (link : a.visit n z s)
    (p : Point s start 6 vs) (prep : Prepare start call back f) (safe : WithoutBio f)
    (addr : a.frame s) :
    a.cut ∨ ∃ m w, n < m ∧ a.visit m z w ∧ Point w back 6 vs ∧
      Saved s w ∧ SameTransport s w ∧ (f = .mbedtls_platform_zeroize → Secure.ZeroArena w.external) := by
  obtain ⟨u,v,entry⟩ := prep p
  rcases d.offline link entry safe addr with cut | ⟨m,w,lt,last,same,res⟩
  · exact .inl cut
  obtain ⟨out,save,zero⟩ := entry.resume res safe.1
  exact .inr ⟨m,w,lt,last,out,save,entry.preserve.trans same,zero⟩

theorem Driver.dispose (d : Driver a cfg) (link : a.visit n z s)
    (p : Point s 0x1880 6 vs) (addr : a.frame s) :
    a.cut ∨ ∃ m w, n < m ∧ a.visit m z w ∧ Point w 0x18bf 6 vs ∧
      Saved s w ∧ SameTransport s w ∧ Secure.ZeroArena w.external := by
  rcases d.release link p stream (by unfold WithoutBio; decide) addr with
    cut | ⟨i,u,li,hi,pi,si,ti,_⟩
  · exact .inl cut
  have addrI := a.move addr si.sp
  rcases d.release hi pi config (by unfold WithoutBio; decide) addrI with
    cut | ⟨j,v,lj,hj,pj,sj,tj,_⟩
  · exact .inl cut
  have addrJ := a.move addrI sj.sp
  rcases d.release hj pj roots (by unfold WithoutBio; decide) addrJ with
    cut | ⟨l,w,ll,hl,pl,sl,tl,_⟩
  · exact .inl cut
  have addrL := a.move addrJ sl.sp
  rcases d.release hl pl psa (by unfold WithoutBio; decide) addrL with
    cut | ⟨o,x,lo,ho,po,so,to',_⟩
  · exact .inl cut
  have addrO := a.move addrL so.sp
  rcases d.release ho po allocator (by unfold WithoutBio; decide) addrO with
    cut | ⟨q,y,lq,hq,pq,sq,tq,_⟩
  · exact .inl cut
  have addrQ := a.move addrO sq.sp
  rcases d.release hq pq zero (by unfold WithoutBio; decide) addrQ with
    cut | ⟨m,b,lm,hm,pm,sm,tm,arena⟩
  · exact .inl cut
  exact .inr ⟨m,b,by omega,hm,pm,si.join (sj.join (sl.join (so.join (sq.join sm)))),
    ti.trans (tj.trans (tl.trans (to'.trans (tq.trans tm)))),arena rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
