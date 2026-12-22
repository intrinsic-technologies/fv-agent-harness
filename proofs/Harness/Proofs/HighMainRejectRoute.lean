import Harness.Proofs.HighMainRejectSpec
import Harness.Proofs.HighMainWriteSpec
import Harness.Proofs.ProcessTransportCursorApp
import Harness.Proofs.AppWalkExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.Headline.Transport (Socket)
open AppWalk (config)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem cleanup (leave : Leave) : Cleanup := by
  intro r k n t z root s rc run link clean
  obtain ⟨u,path,exit⟩ := leave clean
  rcases link.serviceWalk run.horizon run.view run.forms path.service with
    done | ⟨_,_,last,_⟩
  · exact done
  · exact AppWalk.exitCall run.horizon run.view run.dispatch last exit.site exit.nr

private theorem unavailable (write : FailureWrite) (back : FailureBack) (finish : Cleanup)
    {r : KernelRun} {k n t : Nat} {z : Socket} {root s o a : Slot.CPU} {ret : Nat}
    (run : Run r k t) (link : Linked r k n t (config r k) z s)
    (path : CertWalk s a) (send : Code.Failure.Sending root s o a ret) : WireFromTls r t := by
  rcases link.serviceWalk run.horizon run.view run.forms path.service with
    done | ⟨_,_,start,_⟩
  · exact done
  rcases write run start send with done | ⟨_,_,_,last,caller,here⟩
  · exact done
  obtain ⟨u,tail,clean⟩ := back caller here
  rcases last.serviceWalk run.horizon run.view run.forms tail.service with
    done | ⟨_,_,next,_⟩
  · exact done
  · exact finish run next clean

theorem rejected (start : RejectStart) (write : FailureWrite) (back : FailureBack)
    (finish : Cleanup) : Rejected := by
  intro r k n t z root s run link h
  obtain ⟨_,_,path,send,_⟩ := start h
  exact unavailable write back finish run link path send

theorem invalid (start : InvalidStart) (write : FailureWrite) (back : FailureBack)
    (finish : Cleanup) : Invalid := by
  intro r k n t z root s book run link ctx here
  obtain ⟨_,_,path,send,_⟩ := start ctx here
  exact unavailable write back finish run link path send

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
