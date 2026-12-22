import Harness.Proofs.OfflineFailure
import Harness.Proofs.HighMainReadSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open _root_.Harness.Proofs.Headline.Offline (Silent)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure ReadPaths : Prop extends FailurePaths where
  dispatch : HighMain.ReadDispatch
  stopped : HighMain.ReadStopped
  clock : HighMain.RequestClock

variable {r : KernelRun} {k t : Nat} {root : Slot.CPU} {loop : Main.Loop}

theorem Position.dispatch {j : Nat} {s : Slot.CPU} {xs : Bytes}
    (x : Position r k t j s) (exec : Execution r k t) (paths : ReadPaths)
    (h : Code.Header root s none loop) (pc : Http.Cpu.At s 0x4a20)
    (len : xs.length = 5) (data : Resident s.external (Code.headerAddress s) xs) :
    Silent r k t := by
  obtain ⟨u,path,_,parsed⟩ := paths.dispatch h pc len data
  cases val : Main.parseHeader xs with
  | none =>
    rw [val] at parsed
    have last : Outside u := by
      unfold Outside
      rw [parsed.2.ip]
      decide
    rcases x.walk exec.horizon exec.view exec.forms path last with done | ⟨_,_,y⟩
    · exact done
    exact y.invalid exec paths.toFailurePaths parsed.1 parsed.2
  | some n =>
    rw [val] at parsed
    have last : Outside u := by
      unfold Outside
      rw [parsed.2.top.ip]
      decide
    rcases x.walk exec.horizon exec.view exec.forms path last with done | ⟨_,_,y⟩
    · exact done
    rcases receiveBody exec paths.clock y parsed.1 parsed.2 with
      done | ⟨_,_,stop,clean | rejected⟩
    · exact done
    · exact stop.cleanup exec paths.toFailurePaths (.nil _) clean
    · exact stop.rejected exec paths.toFailurePaths rejected

theorem receiveHeader (exec : Execution r k t) (paths : ReadPaths)
    {j : Nat} {s : Slot.CPU} {xs : Bytes}
    (x : Position r k t j s) (h : Code.Header root s none loop)
    (buf : Code.Prefix .requestHead s xs) : Silent r k t := by
  have safe := h.ctx.base.readSafe
  rcases x.transfer exec buf.top True.intro buf.small (headerBuffer h) with
    done | ⟨_,_,_,_,bs,_,after,result⟩
  · exact done
  by_cases bad : bs.length = 0
  · obtain ⟨_,path,clean⟩ := paths.stopped h buf result bad
    exact after.cleanup exec paths.toFailurePaths path.walk clean
  have lt : xs.length < 5 := by rw [buf.index]; exact buf.small
  have next := h.read result buf.small
  by_cases more : (xs ++ bs).length < 5
  · exact receiveHeader exec paths after next (buf.more result bad rfl safe more)
  obtain ⟨here,len,data⟩ := buf.done result bad rfl safe more
  exact after.dispatch exec paths next here len data
termination_by 5 - xs.length
decreasing_by rw [List.length_append]; omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
