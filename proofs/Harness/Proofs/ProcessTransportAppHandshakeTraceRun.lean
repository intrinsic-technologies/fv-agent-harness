import Harness.Proofs.ProcessTransportAppHandshakeTraceCalls
import Harness.Proofs.ProcessTransportAppHandshakeStart

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private def traceFlow (i : Nat) (root : Slot.CPU)
    (clock : AppRead.RegularClock) (invoke : TlsTraceOnline) (strcmp : ProtectedStrcmp)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (history : ActiveSetup r k i) : Flow where
  live := TraceLive r k i t root
  ready := fun _ _ => True
  fresh := fun _ => trivial
  keep := fun _ _ => trivial
  cut := RegularCut r k i t
  seen := fun _ _ _ => True
  empty := fun _ => trivial
  append := fun _ _ _ _ => trivial
  move := fun h _ _ same move => h.move run same move
  compare := by
    intro n z s bs h p data bound
    rcases h.compare strcmp run p data bound with cut | ⟨m,v,le,last,q,d,eq⟩
    · exact .inl cut
    exact .inr ⟨m,v,le,last,fun _ => trivial,q,d,eq⟩
  clock := by
    intro n z s h _ p
    rcases h.clock clock run p with cut | ⟨m,v,lt,last,q,d⟩
    · exact .inl cut
    exact .inr ⟨m,v,lt,last,trivial,q,d⟩
  invoke := by
    intro n z s a u src ret op h _ c
    rcases h.invoke c invoke run key history with cut | ⟨m,y,v,lt,last,result⟩
    · exact .inl cut
    exact .inr ⟨m,y,v,lt,last,result,fun _ => trivial,fun _ => trivial⟩

theorem regularWalk (clock : AppRead.RegularClock) (invoke : TlsTraceOnline)
    (strcmp : ProtectedStrcmp) : RegularWalk := by
  intro r k i t z s root run lo hi point reach key p pending result sp upper loc base clear history post
  let f := traceFlow i root clock invoke strcmp run key history
  have caller := Caller.initial sp upper loc base clear
  have jump : ∀ {b j}, AppSend.Path s b j → gpr b = gpr s → s.RIP ≠ b.RIP →
      RegularCut r k i t ∨ ∃ l, i < l ∧ TraceLink r k i t root l z b := by
    intro b j path regs moves
    have away : s.RIP ≠ pcAt 0x90 := by rw [p.rip]; decide
    rcases AppSend.lowPath run lo hi point (by rw [p.rip]; decide) away path.unchanged with
      cut | ⟨l,le,last,steps,atB,low⟩
    · exact .inl cut
    have lt := Nat.lt_of_le_of_ne le (by
      intro eq
      subst l
      exact moves (point.agree.regs.rip.trans atB.agree.regs.rip.symm))
    have saved := Secure.Setup.Saved.same path.mem (congrFun regs 4)
    exact .inr ⟨l,lt,Nat.le_trans lo le,le,last,steps,NoReset.low low,post.low le low,
      pathEnd path.unchanged away,atB,reach,caller.next p saved.cont⟩
  rcases Flow.start (r := r) (k := k) (cfg := AppWalk.config r k) f
      (TraceLink r k i t root) (fun h => TraceLive.link h)
      (fun h wait _ => TraceLive.start h wait) jump p pending result with
    cut | ⟨m,y,v,ok,lt,last,out,_,branch⟩
  · exact .inl cut
  refine .inr ⟨m,Nat.le_of_lt lt,last.hi,last.before,y,v,ok,last.here,last.reach,out,?_,
    last.kept,last.history⟩
  rcases branch with fail | ⟨zero,online,_⟩
  · exact .inl fail
  have connected : TraceLive r k i t root m y v := online
  exact .inr ⟨zero,connected.phase,connected.peer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
