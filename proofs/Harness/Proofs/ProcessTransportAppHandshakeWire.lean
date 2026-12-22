import Harness.Proofs.ProcessTransportAppHandshakeStart
import Harness.Proofs.ProcessTransportAppHandshakeOnline
import Harness.Proofs.ProcessTransportAppHandshakeSample

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t i j : Nat} {cfg : FilterConfig} {z : Socket}
    {s a u : Slot.CPU} {op : SetupOp} {ed : JobChannel.Controller.Edition}

theorem Online.invoke (h : Online r k t cfg n z s) (can : QueueProof.Clear z s)
    (c : Call s a u i j op)
    (walk : AppSend.UnsentWalk) (step : AppSend.UnsentStep) (invoke : OnlineCalls)
    (pin : PinnedRun r ed) (p : Horizon r k t) (view : ViewAt r k t)
    (lib : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none)
    (forms : ExecutesForms r t) (returns : SendReturns r t) :
    WireFromTls r t ∨ ∃ m y v, n < m ∧ Online r k t cfg m y v ∧ LibraryReturn op.fn u v ∧
      (op.success v → QueueProof.Clear y v) := by
  rcases h.move walk p view forms c.move.clean c.source c.stable.1 with cut | ⟨l,le,pre⟩
  · exact .inl cut
  have safe : AppSend.QuietSite u.RIP := by rw [c.push.rip]; exact c.dest
  have openAt : AppSend.BeforeClose a.RIP := by rw [c.point.rip]; exact c.start
  rcases step pre.link p view forms c.step openAt safe.1 safe.2.1 with
    cut | ⟨d,ld,_,after,quiet,hit,ip⟩
  · exact .inl cut
  have lt : k+d < t := after.bound
  obtain ⟨inside,outer⟩ := c.enter p key (Nat.le_add_right k d) lt after.toBoundary
    (hit op.fn.pc c.push.rip) ip
  have enter := pre.preserve view (Nat.le_succ_of_le ld) after c.stable.2 quiet
  obtain ⟨peer,session⟩ := enter.connected
  have noClose : op.fn ≠ .mbedtls_ssl_close_notify := by
    rcases c.selected with rfl | rfl | rfl | rfl <;> decide
  rcases invoke pin p view lib forms returns session inside outer enter.eligible
      (fun _ => can.preserve (c.stable.1.trans c.stable.2))
      (c.point.toPoint.push c.push).1.mapped with
    cut | ⟨m,y,q,v,dm,last,eligible,_,_,_,result,clean⟩
  · exact .inl cut
  refine .inr ⟨m,y,v,by omega,⟨⟨q,last⟩,eligible noClose⟩,result,?_⟩
  intro success
  apply clean noClose
  intro bio
  rcases c.selected with rfl | rfl | rfl | rfl
  · change dword v 0 = 0 at success
    change 0 ≤ (dword v 0).toInt
    rw [success]
    decide
  all_goals
    simp [mbedBioCapable, SetupOp.fn] at bio

private def wireFlow (strcmp : HighStrcmp) (cfg : FilterConfig) (walk : AppSend.UnsentWalk)
    (step : AppSend.UnsentStep) (clock : AppRead.AppClock) (invoke : OnlineCalls)
    (pin : PinnedRun r ed) (p : Horizon r k t) (view : ViewAt r k t)
    (lib : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none)
    (forms : ExecutesForms r t) (returns : SendReturns r t) : Flow where
  live := Online r k t cfg
  ready := QueueProof.Clear
  fresh := fun pending => Or.inr pending
  keep := fun can same => can.preserve same
  cut := WireFromTls r t
  seen := fun _ _ _ => True
  empty := fun _ => trivial
  append := fun _ _ _ _ => trivial
  move := fun h path openAt same _ => h.move walk p view forms path openAt same
  compare := by
    intro n z s bs h state data bound
    obtain ⟨v,q,⟨u,enter,body⟩,same,d,eq⟩ := compareName strcmp state data bound
    rcases h.compare walk p view forms enter body state.rip same with cut | ⟨m,le,last⟩
    · exact .inl cut
    exact .inr ⟨m,v,le,last,fun can => can.preserve same,q,d,eq⟩
  clock := fun h can state => h.clock can clock p view forms state
  invoke := by
    intro n z s a u i j op h can c
    rcases h.invoke can c walk step invoke pin p view lib key forms returns with
      cut | ⟨m,y,v,lt,last,result,resume⟩
    · exact .inl cut
    exact .inr ⟨m,y,v,lt,last,result,fun _ => trivial,resume⟩

theorem walk (unsent : AppSend.UnsentWalk) (step : AppSend.UnsentStep)
    (clock : AppRead.AppClock) (invoke : OnlineCalls) (strcmp : HighStrcmp) : Walk := by
  intro r ed k n t cfg z s pin p view lib key forms _ returns link state pending result
  let f := wireFlow strcmp cfg unsent step clock invoke pin p view lib key forms returns
  have jump : ∀ {b i}, AppSend.Path s b i → gpr b = gpr s → s.RIP ≠ b.RIP →
      WireFromTls r t ∨ ∃ j, n < j ∧ Linked r k j t cfg z b := by
    intro b i path _ moves
    exact link.servicePath p view forms path.walk moves
  rcases Flow.start (r := r) (k := k) (cfg := cfg) f
      (fun m y v => Linked r k m t cfg y v)
      (fun h => Online.link h) (fun h wait empty => Online.start h wait empty)
      jump state pending result with cut | ⟨m,y,v,ok,lt,last,out,_,branch⟩
  · exact .inl cut
  refine .inr ⟨m,y,v,ok,lt,last,out,?_⟩
  rcases branch with fail | ⟨zero,online,can⟩
  · exact .inl fail
  have live : Online r k t cfg m y v := online
  exact .inr ⟨zero,live.connected,live.eligible,can⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
