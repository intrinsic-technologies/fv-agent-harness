import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTrace
import Harness.Proofs.ProcessTransportConnectTraceEntry
import Harness.Proofs.ProcessTransportConnectPoll

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k t start i j : Nat} {s u : Slot.CPU} {vs : List Word}
    {cfg : FilterConfig} {z : Socket}

private theorem pollStack (call : EnterPoll s u j 0 vs) (miss : s.RIP ≠ pcAt 0x90)
    (room : Launch.Machine.srcEnd + 288 ≤ (stackPtr s).toNat) :
    ProtectedWalk s u ∧ floor ≤ (stackPtr s).toNat - 8 ∧
    Launch.Machine.srcEnd + 280 ≤ (stackPtr u).toNat := by
  have depth : (stackPtr u).toNat + 8 = (stackPtr s).toNat := call.push.rsp
  have low := call.frame.bank.free.low
  exact ⟨protectedPush (CleanProtectedWalk.ofStep call.cert miss) call.call (by omega) (by decide),by omega,by omega⟩

theorem Here.pollOpening (h : Here r k t start i cfg z s) (run : ServiceTrace.Run r k t)
    (walk : CertQuiet) (opening : TracePollOpening)
    (frame : Fr s 0x3ac 36 vs) (room : Launch.Machine.srcEnd + 288 ≤ (stackPtr s).toNat)
    (wait : ConnectWait s cfg z) (syn : z.phase = .sentSyn) :
    LowCut r k t start ∨ ∃ m u v y, i < m ∧ Here r k t start m cfg y v ∧
      EnterPoll s u 0x3b1 0 vs ∧ Poll.Opening u v vs cfg z y := by
  obtain ⟨u,call⟩ := connectPoll (n := 0) frame
  obtain ⟨path,low,high⟩ := pollStack call (by rw [frame.rip]; decide) room
  rcases h.walk run walk path call.frame.rip with done | ⟨l,il,ask⟩
  · exact .inl done
  have w := wait.stack call.spill low (call.call.keep 14 (by decide))
  rcases helperUntilReturn (opening (d := 0) run ask.lo ask.bound ask.toBoundary ask.reach
      call.frame w.access w.route w.socket syn w.size high) with
    done | ⟨m,lm,mt,tail,ord,v,y,after,reach,out,clean⟩
  · exact .inl (ask.stopLow done)
  exact .inr ⟨m,u,v,y,by omega,ask.next lm mt tail after reach clean,call,out⟩

theorem Here.pollOnline (h : Here r k t start i cfg z s) (run : ServiceTrace.Run r k t)
    (walk : CertQuiet) (online : TracePollOnline)
    (frame : Fr s 0xbe1 36 vs) (room : Launch.Machine.srcEnd + 288 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) :
    LowCut r k t start ∨ ∃ m u v y, i < m ∧ Here r k t start m cfg y v ∧
      EnterPoll s u 0xbe6 0 vs ∧ Poll.Online u v 0xbe6 vs cfg z y := by
  obtain ⟨u,call⟩ := closePoll (n := 0) frame
  obtain ⟨path,low,high⟩ := pollStack call (by rw [frame.rip]; decide) room
  rcases h.walk run walk path call.frame.rip with done | ⟨l,il,ask⟩
  · exact .inl done
  have w := wait.stack call.spill low
  obtain ⟨peer,known⟩ := w.peer
  rcases helperUntilReturn (online (d := 0) (j := 0xbe6) run ask.lo ask.bound
      ask.toBoundary ask.reach call.frame w.access w.route w.socket known w.phase
      (by decide) (by decide) (by decide) high) with
    done | ⟨m,lm,mt,tail,ord,v,y,after,reach,out,clean⟩
  · exact .inl (ask.stopLow done)
  exact .inr ⟨m,u,v,y,by omega,ask.next lm mt tail after reach clean,call,out⟩

theorem Here.pollingLoop (h : Here r k t start i cfg z s)
    {go stop : Slot.CPU → Socket → Prop} (initial : go s z)
    (body : ∀ {j a x}, Here r k t start j cfg x a → go a x →
      LowCut r k t start ∨ ∃ l b y, j < l ∧ Here r k t start l cfg y b ∧
        Poll.Preserved x y ∧ (stop b y ∨ go b y)) :
    LowCut r k t start ∨ ∃ m v y, i < m ∧ Here r k t start m cfg y v ∧
      Poll.Preserved z y ∧ stop v y := by
  generalize eq : t - i = fuel
  induction fuel using Nat.strongRecOn generalizing i s z with
  | ind fuel ih =>
    rcases body h initial with done | ⟨l,b,y,lt,link,same,last|next⟩
    · exact .inl done
    · exact .inr ⟨l,b,y,lt,link,same,last⟩
    have smaller : t - l < fuel := by have := link.bound; omega
    rcases ih _ smaller link next rfl with done | ⟨m,u,x,hi,out,kept,final⟩
    · exact .inl done
    exact .inr ⟨m,u,x,by omega,out,same.trans kept,final⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
