import Harness.Proofs.ProcessTransportAppEntryClock
import Harness.Proofs.ProcessTransportAppEntrySession
import Harness.Proofs.ServiceWallTimeBody

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s : Slot.CPU}
    {visit : Nat → Slot.CPU → Prop} {halt : Prop} {interval : Nat → Nat → Prop}

def WallRule (r : KernelRun) (k t : Nat) (visit : Nat → Slot.CPU → Prop) (halt : Prop)
    (sp : Word) : Prop :=
  ∀ {n b}, visit n b → Point b 0xf8e 7 [stackTop b] →
    stackTop b = pcAt 0x1362 → gpr b 7 = 0 → stackPtr b = sp - 8 →
    halt ∨ ∃ m c reading, n ≤ m ∧ visit m c ∧
      Wall.Result (physicalEnv r k t) b c reading ∧ SameTransport b c

theorem wireWallRule (sp : Word) (wall : WallTimeBody) (cfg : FilterConfig) (z : Socket)
    (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (dispatch : Dispatches r k t) :
    WallRule r k t (fun i u => Linked r k i t cfg z u) (WireFromTls r t) sp := by
  intro n b link point ret zero _
  have call : WallTimeCall b (stackPtr b).toNat :=
    ⟨point,.inr ret,Nat.le_refl _,fun ne => (ne zero).elim,fun ne => (ne zero).elim⟩
  rcases wall link cut view dispatch (cut.simulates view forms) call with done |
    ⟨m,c,reading,lt,next,_,result,same,_⟩
  · exact .inl done
  exact .inr ⟨m,c,reading,Nat.le_of_lt lt,next,result,same⟩

structure EarlyReturn (s u : Slot.CPU) : Prop where
  point : Setup.State u 0x1604
  saved : Setup.Saved s u
  same : SameTransport s u
  arena : ZeroArena s.external → ZeroArena u.external

theorem checkTime (rules : ClockRules r k t visit halt interval) (wall : WallRule r k t visit halt (stackPtr s))
    (link : visit n s) (p : Setup.State s 0x1340) :
    halt ∨ ∃ m u, n ≤ m ∧ visit m u ∧ (EarlyReturn s u ∨ Enabled s u) := by
  rcases checkStarted p with ⟨u,q,d,mem,w⟩ | ⟨a,pa,wa,ha,ma,_,_,arg,_⟩
  · rcases rules.walk link w (by rw [q.rip]; decide) with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,u,le,last,.inl ⟨q,d,unchanged mem,by rw [mem]; exact id⟩⟩
  obtain ⟨b,call⟩ := pa.here.call pa.bank.room 0xf8e 0x1362 0xfffffc2c (pinned135d p.wide)
    rfl rfl (by decide)
  obtain ⟨pb,db,fb,dist⟩ := pa.toPoint.push call
  have zero : gpr b 7 = 0 := (call.keep 7 (by decide)).trans arg
  have step := CertStep.ofStep pa.here (op135d p.wide) ⟨pa.rip,pa.bank.room⟩
    (pinned135d p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rcases rules.walk link (wa.join (protectedPush pa.toPoint call step)) (by rw [pb.rip]; decide)
    with done | ⟨i,lo,mid,_⟩
  · exact .inl done
  rcases wall mid (by rw [pb.bank.top]; exact pb) pb.bank.top zero
      (by rw [call.sp,pushAddr,ha.sp])
    with done | ⟨j,c,reading,lt,next,hc,transport⟩
  · exact .inl done
  obtain ⟨u,du,fu,saved⟩ := hc.changes
  have same := saved.absent zero
  have kept := thenKept (singleKept call.keep) hc.kept
  have sc : stackPtr c = stackPtr a := by rw [hc.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  have d := Setup.Saved.stable ((db.join (du.widen (by omega))).join (.same same)) sc
    ((fb.then fu).then (flags_same same))
  have pc := pa.carry d hc.ready (hc.rip.trans pb.bank.top) ((kept 3 (by decide)).trans pa.bx)
    (kept 14 (by decide)) (kept 5 (by decide))
  have pre := ha.join d
  have preserved := ((unchanged ma).trans (stackWrite pa.toPoint call)).trans transport
  rcases afterTime pc with ⟨v,q,g,mem,w⟩ | ⟨v,g,w⟩
  · rcases rules.walk next w (by rw [q.rip]; decide) with done | ⟨m,hi,last,_⟩
    · exact .inl done
    refine .inr ⟨m,v,by omega,last,.inl ⟨q,pre.join g,preserved.trans (unchanged mem),?_⟩⟩
    intro clean
    rw [mem]
    exact hc.arena zero (arenaPush pa.toPoint call (by rw [ma]; exact clean))
  rcases rules.walk next w (by rw [g.point.rip]; decide) with done | ⟨m,hi,last,_⟩
  · exact .inl done
  exact .inr ⟨m,v,by omega,last,.inr ⟨g.point,g.sp.trans pre.sp,
    pre.delta.start.join (pre.sp ▸ g.delta),preserved.trans g.same,
    g.verified.trans (pre.flags.byte (.inl rfl)),
    g.connected.trans (pre.flags.byte (.inr (.inl rfl))),g.started⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
