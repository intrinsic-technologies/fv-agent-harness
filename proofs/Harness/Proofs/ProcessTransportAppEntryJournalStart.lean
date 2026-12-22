import Harness.Proofs.ProcessTransportAppEntryStart
import Harness.Proofs.ProcessTransportAppEntryJournalClock
import Harness.Proofs.ProcessTransportCursorJournalForeign
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.ProcessTransportInitJournal
import Harness.Proofs.ProcessAppSendQuiet
import Harness.Proofs.ServiceWallTimeJournal
import Harness.Proofs.Guarantees.AuthorizeSetup

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (PinnedRun TlsLibraryContractAt tlsSetupBefore serviceArrival)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (setupOpOfProof)
open _root_.Harness.Proofs.ServiceObservable (setupAppend setupEarlier TlsResumed JournalQuiet)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {st k t n m l i j : Nat} {cfg : FilterConfig} {z : Socket}
  {s u : Slot.CPU}

namespace Config

theorem quietEntry {op : Secure.SetupOp} (allow : direct op = true) :
    JournalTarget (pcAt op.fn.pc) := by
  cases op <;> simp [direct] at allow <;> decide

theorem quietResume (hi : j ≤ 0x1519) : JournalTarget (pcAt j) := by
  have low : (pcAt j).toNat ≤ 0x100001519 := by
    change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat ≤ _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  refine ⟨?_,?_,?_,?_⟩ <;> intro hit <;> rw [hit] at low <;> revert low <;> decide

theorem joinCut (a : JournalCut r st i) (b : JournalCut r i j) :
    JournalCut r st j := by
  refine ⟨?_,a.2.append b.2⟩
  intro x lo hi
  rcases Nat.lt_or_ge x i with lt | le
  · exact a.1 x lo lt
  exact b.1 x le hi

theorem resumeJournal (head : JournalCut r st (k+l+1))
    (last : JournalLinked (k+m) r k m t cfg z u)
    (ret : TlsResumed r (k+l) (k+m-1)) (calls : PostCalls r (k+l+1) (k+m))
    (safe : JournalTarget u.RIP) :
    JournalLinked st r k m t cfg z u := by
  have endTick : k+m-1+1 = k+m := by have := ret.later; omega
  have prior := joinCut head
    (show JournalCut r (k+l+1) (k+m-1) from
      ⟨ret.quiet,calls.restrict (Nat.le_refl _) (Nat.sub_le _ _)⟩)
  have full := prior.advance (u := u) (by rw [endTick]; exact last.toBoundary) safe
  rw [endTick] at full
  exact ⟨last.toBoundary,last.reach,last.bound,full.1,full.2⟩

theorem observed {op : Secure.SetupOp} (allow : direct op = true)
    (args : op.input s) (ok : op.success u) (le : n ≤ l)
    (enter : serviceArrival r (k+l) (setupOpOfProof op).fn.pc = true)
    (entry : Boundary r (k+l+1) s) (exit : Boundary r (k+m) u)
    (ret : TlsResumed r (k+l) (k+m-1)) :
    tlsSetupBefore r (k+m+1) (k+n) [setupOpOfProof op] := by
  have endTick : k+m-1+1 = k+m := by have := ret.later; omega
  refine ⟨k+l,k+m-1,by omega,ret.later,by omega,enter,sampledInput entry allow args,
    ret.before,ret.after,ret.back.1,ret.back.2,?_,trivial⟩
  rw [endTick]
  exact sampledSuccess exit allow ok

def journalRules {ed : JobChannel.Controller.Edition} (offline : JournalOfflineCalls)
    (initPath : Init.SequenceJournal) (walkPath : AppSend.JournalWalk)
    (st : Nat) (cfg : FilterConfig) (z : Socket) (pin : PinnedRun r ed)
    (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (tls : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none) : Rules where
  visit n a := JournalLinked st r k n t cfg z a
  halt := JournalCut r st t
  history n m ops := tlsSetupBefore r (k+m+1) (k+n) (ops.map setupOpOfProof)
  prior _ _ := True
  advance _ _ := True.intro
  beforeStart lo _ h := setupEarlier h (Nat.add_le_add_left lo _)
  append := by
    intro n l m ops more lo hi first next
    rw [List.map_append]
    exact setupAppend first next (by omega) (by omega)
  walk := by
    intro n a b link seg
    rcases walkPath link cut view forms seg.walk with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,le,last,trivial⟩
  invoke := by
    intro n a b i j op link p call step args allowed src lo hi _ _
    obtain ⟨addr,_,code,nobio⟩ := directFacts allowed
    rcases link.foreignEdge (f := (setupOpOfProof op).fn) cut view forms step
      (by rw [addr]; exact call.rip) (notLibrary p src) (by rw [call.rip]; exact code)
      with done | ⟨l,le,edge⟩
    · exact .inl done
    have head := edge.before.cut.advance edge.after.toBoundary
      (by rw [call.rip]; exact quietEntry allowed)
    obtain ⟨input,outer⟩ := sampled p call allowed args lo hi edge.after.toBoundary
    have first := firstOfCall cut (by have := edge.after.bound; omega)
    have inside := edge.enter first key input outer
    rcases offline pin cut view tls forms edge.after inside outer nobio with
      done | ⟨m,u,lt,last,same,back,ret,calls⟩
    · exact .inl (joinCut head done)
    obtain ⟨q,keep,d,transport⟩ := restore p call allowed same back
    have progress := resumeJournal head last ret calls (by rw [q.rip]; exact quietResume hi)
    exact .inr ⟨m,u,by omega,progress,q,keep,d,transport,fun ok =>
      observed allowed args ok le edge.entered edge.after.toBoundary last.toBoundary ret⟩
  init := by
    intro n a link p
    rcases initPath p cut view forms link with done | ⟨m,u,lt,last,stage,history⟩
    · exact .inl done
    exact .inr ⟨m,u,Nat.le_of_lt lt,last,stage.state,initSaved stage,stage.same,history⟩

end Config

theorem journalWallRule (sp : Word) (wall : WallTimeJournal) (st : Nat) (cfg : FilterConfig)
    (z : Socket) (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t) :
    WallRule r k t (fun i u => JournalLinked st r k i t cfg z u) (JournalCut r st t) sp := by
  intro n b link point ret zero _
  rcases wall link cut view forms point ret zero with done | ⟨m,c,reading,lt,next,result,same⟩
  · exact .inl done
  exact .inr ⟨m,c,reading,Nat.le_of_lt lt,next,result,same⟩

theorem startJournal (clock : AppRead.JournalClock) (wall : WallTimeJournal)
    (walk : AppSend.JournalWalk) (offline : JournalOfflineCalls)
    (initPath : Init.SequenceJournal) : StartJournal := by
  intro st r ed k n t cfg z s pin cut view forms _ tls key link _ _ point mac access room depth
  rcases startWith (Config.journalRules offline initPath walk st cfg z pin cut view forms tls key)
      (fun _ _ => True.intro)
      (journalClockRules clock st cfg z cut view forms)
      (fun a _ => journalWallRule (stackPtr a) wall st cfg z cut view forms)
      (fun h _ _ => h) (fun h => h) link point mac access room depth
    with done | ⟨m,u,lt,last,h,observed⟩
  · exact .inl ⟨done.1,.ofLive done.2⟩
  exact .inr ⟨m,u,lt,last,h,observed⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
