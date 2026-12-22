import Harness.Proofs.HighMainBootSpec
import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup (pcAt)
open X86Proofs
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n t : Nat} {a issue : Slot.CPU}

theorem readCode (call : Launch.Machine.Pending a issue (pcAt 0x49b8) (Slot.pageOf r k)) :
    CodeAt issue [15,5] := by
  intro i hi
  rw [call.frame.rip]
  exact (call.code _ (mem_codeRange _ [15,5] i hi)).2

theorem bootOfClock (token : TokenReturn) (guest : BootClock) : Boot := by
  intro r k n t s root run entry cold link
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  suffices finish : ∀ {i} {v x : Slot.CPU}, n ≤ i →
      Linked r k i t (AppWalk.config r k) {} v → CertWalk v x → ClockStart r k root x →
      Next r k n t {} (fun u => AppWalk.Resting r k {} u ∧
        Code.Supplies root ∧ Decode.Loaded root.external ∧
        ∃ began, Code.Header root u (Main.bootKey r k) (Main.start began) ∧
          Code.Prefix .requestHead u []) by
    rcases guest entry cold with ⟨_,x,before,clock⟩ | ⟨_,a,issue,before,call,resume⟩
    · exact finish (Nat.le_refl _) link before clock
    rcases link.walk run.horizon sim before with done | ⟨l,le,issued⟩
    · exact .inl done
    rcases issued.issue run.horizon run.dispatch (readCode call) with done |
      ⟨d,ld,_,here,entered⟩
    · exact .inl done
    have nr := here.toBoundary.number (i := 36) call.number
    rcases here.nonSend run.horizon entered (by rw [nr]; decide) with done | ⟨m,lt,hi,ret,cut⟩
    · exact .inl done
    obtain ⟨b,after,reply⟩ := token run.horizon run.view (by omega) hi here.toBoundary entered ret call
    obtain ⟨x,tail,clock⟩ := resume b reply
    exact finish (i := m) (by omega) ⟨after,cut,hi⟩ tail clock
  rintro i v x ni now before ⟨y,a,clock,resume⟩
  rcases now.walk run.horizon sim (before.join clock.cert) with done | ⟨l,le,issued⟩
  · exact .inl done
  rcases issued.clock run.horizon run.view run.dispatch clock with done |
    ⟨j,b,value,lt,back,edge,reply⟩
  · exact .inl done
  obtain ⟨u,after,head,empty,rest,supply,loaded⟩ :=
    resume (env := physicalEnv r k t) edge reply
  rcases back.walk run.horizon sim after with done | ⟨m,later,last⟩
  · exact .inl done
  · exact .inr ⟨m,u,by omega,last,rest,supply,loaded,value.ns.toNat,head,empty⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
