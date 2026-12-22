import Harness.Proofs.ServiceWallTimeLinked
import Harness.Proofs.ServiceWallTimeJournal
import Harness.Proofs.ProcessTransportCursorJournalClock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

namespace WallTime
variable {r : KernelRun} {k t : Nat}

def journalDriver (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (start : Nat) (cfg : FilterConfig) (z : Socket) :
    Driver r k t where
  link n s := JournalLinked start r k n t cfg z s
  stop := JournalCut r start t
  span a b := NoSend r (k+a) (k+b)
  join a b := a.join b
  protect := False
  permitted := JournalTarget
  low i mem := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide
  walk h path _ _ dest := by
    rcases h.walkQuiet p (p.simulates view forms) path dest with done | ⟨m,le,next,quiet⟩
    · exact .inl done
    · exact .inr ⟨m,le,next,quiet⟩
  clock := by
    intro n a h pos num _ w₁ w₂
    have site : CallbackSite a.RIP := by rw [pos.ip]; decide
    rcases h.issueQuiet p (p.dispatches view) (codeAt pos Ops.pinned12a6) site with done |
        ⟨d,lo,_,here,entry,prior⟩
    · exact .inl done
    have number := here.toBoundary.number (i := 32) num
    rcases here.nonSend p entry (by rw [number]; decide) with done | ⟨m,lt,hi,ret,cut⟩
    · exact .inl done
    obtain ⟨b,value,after,edge,resp⟩ := reply view here.toBoundary entry ret hi pos num w₁ w₂
    exact .inr ⟨m,b,value,by omega,⟨after,here.reach,hi,cut.1,cut.2⟩,edge,resp,
      prior.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))⟩

end WallTime

theorem wallTimeJournal : WallTimeJournal := by
  intro r start k n t cfg z s h p view forms point ra null
  have args := WallTimeCall.ofNull point (.inr ra) (Nat.le_refl _) null
  have target : JournalTarget (stackTop s) := by rw [ra]; decide
  rcases WallTime.run (n := n) (WallTime.journalDriver p view forms start cfg z) h args target
      (fun hfalse => False.elim hfalse) with
    done | ⟨m,u,value,lt,link,_,result,same,_⟩
  · exact .inl done
  · exact .inr ⟨m,u,value,lt,link,result,same⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
