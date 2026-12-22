import Harness.Proofs.Guarantees.HttpRouteParser
import Harness.Proofs.HighLinesProgress
import Harness.Proofs.HighMainSpec
import Harness.Proofs.ProcessTransportAppReadJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Kernel.Spec.PacketFilter
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem readTrace {r : KernelRun} {k t : Nat} {cfg : FilterConfig}
    (read : AppRead.JournalWalk) (run : HighMain.Run r k t) (keyed : Main.bootKey r k ≠ none) :
    HighLines.ReadTrace (parserJournal r k t cfg) := by
  intro n z s visit _ point arg size writable
  obtain ⟨ed,pin⟩ := run.pin
  obtain ⟨peer,session⟩ := visit
  rcases read pin run.horizon run.first run.view run.tls keyed run.forms session point arg size writable with
    cut | ⟨m,y,q,u,bs,ds,lt,next,prior,result,reads,joined,calls⟩
  · exact .inl cut
  · exact .inr ⟨m,y,u,bs,lt,⟨q,next⟩,fun _ => trivial,prior,⟨ds,reads,joined,calls⟩,result⟩

end Harness.Proofs.ServiceObservable.HttpRoute
