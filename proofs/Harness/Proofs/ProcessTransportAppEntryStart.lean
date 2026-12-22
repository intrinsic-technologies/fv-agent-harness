import Harness.Proofs.ProcessTransportAppEntryCalls
import Harness.Proofs.ProcessTransportAppEntryConfigure
import Harness.Proofs.ProcessTransportAppEntryOpening
import Harness.Proofs.ProcessTransportAppEntryEarly

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t n : Nat} {s a b u : Slot.CPU}
  {visit : Nat → Slot.CPU → Prop} {interval : Nat → Nat → Prop}
  {first : Clock.Reading}

theorem Handoff.dist (h : Handoff r k t s u) :
    (stackPtr u).toNat + 72 = (stackPtr s).toNat := by
  obtain ⟨_,_,entry,_,sp,_⟩ := h
  rw [sp]
  exact entry.dist

theorem EarlyReturn.handoff (h : EarlyReturn a u)
    (entry : Setup.Opening (physicalEnv r k t) s a (pcAt 0x1af5) first)
    (same : SameTransport s a) (depth : globalEnd + 408 ≤ (stackPtr s).toNat) :
    Handoff r k t s u := by
  have flags := entry.flags.then h.saved.flags
  exact ⟨a,first,entry,h.saved.delta.start,h.saved.sp,same.trans h.same,
    by rw [h.saved.sp]; have := entry.dist; omega,
    flags.byte (.inl rfl),flags.byte (.inr (.inl rfl)),
    .inl ⟨h.point,.inr ⟨flags,fun zero => h.arena (entry.arena zero)⟩⟩⟩

theorem Enabled.handoff (h : Enabled a b)
    (entry : Setup.Opening (physicalEnv r k t) s a (pcAt 0x1af5) first)
    (same : SameTransport s a) (depth : globalEnd + 408 ≤ (stackPtr s).toNat)
    (saved : Setup.Saved b u) (kept : SameTransport b u)
    (state : Setup.State u 0x1604 ∨ Setup.State u 0x1519) :
    Handoff r k t s u := by
  have sp := saved.sp.trans h.sp
  have started : memLoad u.external startedAddr 8 = 1 :=
    (saved.flags.byte (.inr (.inr rfl))).trans h.started
  refine ⟨a,first,entry,h.delta.join (h.sp ▸ saved.delta.start),sp,
    (same.trans h.same).trans kept,by rw [sp]; have := entry.dist; omega,
    (saved.flags.byte (.inl rfl)).trans (h.verified.trans (entry.flags.byte (.inl rfl))),
    (saved.flags.byte (.inr (.inl rfl))).trans
      (h.connected.trans (entry.flags.byte (.inr (.inl rfl)))),?_⟩
  rcases state with fail | ok
  · exact .inl ⟨fail,.inl started⟩
  exact .inr ⟨ok,started⟩

theorem startWith (tls : Config.Rules) (unrestricted : ∀ n ops, tls.prior n ops)
    (clock : ClockRules r k t visit tls.halt interval)
    (wall : ∀ a : Slot.CPU, (stackPtr a).toNat + 72 = (stackPtr s).toNat →
      WallRule r k t visit tls.halt (stackPtr a))
    (enter : ∀ {i b}, visit i b → Setup.State b 0x13c3 →
      (stackPtr b).toNat + 72 = (stackPtr s).toNat → tls.visit i b)
    (leave : ∀ {i b}, tls.visit i b → visit i b)
    (link : visit n s) (point : Point s 0x1325 17 [pcAt 0x1af5])
    (mac : gpr s 7 = accessAddr) (access : StartAccess s)
    (room : WritableRange s (stackPtr s - 72) 6)
    (depth : globalEnd + 408 ≤ (stackPtr s).toNat) :
    tls.halt ∨ ∃ m u, n < m ∧ visit m u ∧ Handoff r k t s u ∧
      (u.RIP = pcAt 0x1519 → tls.history n m Setup.localOrder) := by
  rcases opening clock link point mac access room with done | ⟨l,a,value,lt,mid,same,entry⟩
  · exact .inl done
  rcases checkTime clock (wall a entry.dist) mid entry.point with done | ⟨i,b,le,ready,out⟩
  · exact .inl done
  have ni := Nat.lt_of_lt_of_le lt le
  rcases out with early | enabled
  · refine .inr ⟨i,b,ni,ready,early.handoff entry same depth,?_⟩
    intro ip
    exact ((by decide : pcAt 0x1604 ≠ pcAt 0x1519) (early.point.rip.symm.trans ip)).elim
  have current := enter ready enabled.point (by rw [enabled.sp]; exact entry.dist)
  rcases Config.configure tls enabled.point current (fun _ _ _ => unrestricted i _) with done | ⟨m,u,hi,last,d,kept,out⟩
  · exact .inl done
  refine .inr ⟨m,u,Nat.lt_of_lt_of_le ni hi,leave last,?_,?_⟩
  · exact enabled.handoff entry same depth d kept (out.imp_right fun x => x.1)
  intro ip
  rcases out with fail | ⟨_,history,_⟩
  · exact ((by decide : pcAt 0x1604 ≠ pcAt 0x1519) (fail.rip.symm.trans ip)).elim
  exact tls.beforeStart (Nat.le_of_lt ni) hi history

theorem start (offline : OfflineCalls) (wall : WallTimeBody) : Start := by
  intro r ed k n t cfg z s pin cut view forms dispatch tls key link _ _ point mac access room depth
  rcases startWith (Config.wireRules offline cfg z pin cut view forms tls key)
      (fun _ _ => True.intro)
      (wireClockRules cfg z cut view forms dispatch)
      (fun a _ => wireWallRule (stackPtr a) wall cfg z cut view forms dispatch)
      (fun h _ _ => h) (fun h => h) link point mac access room depth
    with done | ⟨m,u,lt,last,h,_⟩
  · exact .inl done
  exact .inr ⟨m,u,lt,last,h⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
