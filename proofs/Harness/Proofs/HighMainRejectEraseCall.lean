import Harness.Proofs.HighMainRejectEraseBody
import Harness.Proofs.ProcessScrubScratch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (srcEnd textEnd pushFrameStep)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s t u : Slot.CPU} {x : Word} {n i j k : Nat}

theorem KeepsScratch.same (mem : t.external = s.external) : KeepsScratch s t :=
  fun h => h.move (.still (lo := 0x100166691) (hi := 0x100166691) mem) (Nat.le_refl _)

theorem AccessWipe.prepend (h : AccessWipe s u) (path : ProtectedWalk root s)
    (keep : KeepsScratch root s) : AccessWipe root u := by
  obtain ⟨a,b,c,left,step,safe,site,arg,wipe,right,pre,rest⟩ := h
  exact ⟨a,b,c,path.join left,step,safe,site,arg,wipe,right,fun ctx => pre (keep ctx),rest⟩

theorem AccessWipe.append (h : AccessWipe s t) (path : ProtectedWalk t u)
    (keep : KeepsScratch t u) : AccessWipe s u := by
  obtain ⟨a,b,c,left,step,safe,site,arg,wipe,right,pre,mid,post⟩ := h
  exact ⟨a,b,c,left,step,safe,site,arg,wipe,right.join path,pre,mid,fun ctx => keep (post ctx)⟩

theorem eraseFrom [zone : SiteScope] (body : EraseBody) (p : CleanFrame root i) (path : ProtectedPath root s j)
    (sp : stackPtr s = stackPtr root) (saved : Kept root s)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n)
    (push : Pushed s t 0x18cc (pcAt k)) (limit : (pcAt k).toNat < 0x100100000)
    (ret : SafeReturn (pcAt k)) (target : ProtectedOffset k)
    (room : WritableRange root x n) (positive : 0 < n) (cut : textEnd ≤ x.toNat)
    (high : srcEnd + 16 ≤ (stackPtr root).toNat)
    (apart : x.toNat + n + 16 ≤ (stackPtr root).toNat ∨ (stackPtr root).toNat ≤ x.toNat) :
    ∃ u, Cleaned root u k x n ∧ EraseWalk x n t u ∧
      ProtectedWrite s t ∧ At t 0x18cc ∧ gpr t 7 = x := by
  have q : CleanFrame s j :=
    ⟨path.mapped,path.wide,path.ready,path.ip,p.bank.same sp path.mem⟩
  obtain ⟨callee,d⟩ := pushFrameStep q push.step push.ready push.rip push.keep
    push.sp push.slot push.mem
  have dist : (stackPtr t).toNat + 8 = (stackPtr root).toNat := by rw [← sp]; exact d.rsp
  have ch := (Binary.Change.still path.mem).then d.delta
  have arg := (push.keep 7 (by decide)).trans dst
  obtain ⟨u,loop,ok,a,left,right⟩ := body callee limit ret target (room.move ch)
    positive cut (by omega) (by omega) arg (by rw [push.keep 6 (by decide),len])
  have after : stackPtr u = stackPtr root := ok.rsp.trans (d.one.trans sp)
  have m := callee.next (ok.change (lo := textEnd) (hi := (stackPtr t).toNat + x.toNat+n)
    (by decide) (by omega) cut (by omega)) (Nat.le_refl _)
  have pushed := Binary.store push.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
  have sp' := push.sp
  have delta : Binary.Change root a ((stackPtr root).toNat - 16) (stackPtr root).toNat :=
    ((Binary.Change.still path.mem).then
      (pushed.expand (by rw [← sp']; omega) (by rw [← sp']; change (stackPtr t).toNat+8 ≤ _; omega))).then
        (left.expand (by omega) (by omega))
  have bank : Bank u 2 [] := by
    refine ⟨?_,True.intro⟩
    rw [after]
    exact (p.bank.free.move delta).move right
  exact ⟨u,⟨path.walk.forget.join (d.path.join loop.cert.forget),
    ⟨m,p.wide,ok.ready,ok.rip.trans callee.bank.top,bank⟩,after,
    thenKept saved (thenKept (singleKept d.saved) ok.saved),⟨a,delta,right⟩,ok.zeroed⟩,
    loop,ProtectedWrite.stack pushed (by rw [←sp']; omega),
    ⟨callee.mapped,callee.ready,callee.wide,callee.rip⟩,arg⟩

theorem wipeAccess (body : EraseBody) (p : CleanFrame root i) (path : ProtectedPath root s j)
    (sp : stackPtr s = stackPtr root) (saved : Kept root s)
    (dst : gpr s 7 = Code.access) (len : (gpr s 6).toNat = Code.accessSize)
    (push : Pushed s t 0x18cc (pcAt k)) (step : CertStep s t)
    (room : WritableRange root Code.access Code.accessSize)
    (high : srcEnd + 16 ≤ (stackPtr root).toNat)
    (limit : (pcAt k).toNat < 0x100100000 := by decide)
    (ret : SafeReturn (pcAt k) := by decide) (target : ProtectedOffset k := by decide) :
    ∃ u, Cleaned root u k Code.access Code.accessSize ∧ AccessWipe root u := by
  obtain ⟨u,clean,loop,safe,site,arg⟩ := eraseFrom body p path sp saved dst len push limit ret
    target room (by decide) (by decide) high (.inl (Nat.le_trans (by decide) high))
  obtain ⟨_,stack,access⟩ := clean.patch
  refine ⟨u,clean,s,t,u,path.safe,step,safe,site,arg,loop,.nil _,.same path.mem,?_,fun h => h⟩
  intro h
  have origin := KeepsScratch.same path.mem.symm h
  have above : 0x100166691 ≤ srcEnd := by decide
  exact (origin.move stack (by omega)).move access (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
