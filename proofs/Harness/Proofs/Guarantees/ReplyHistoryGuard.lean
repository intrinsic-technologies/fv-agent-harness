import Harness.Proofs.Guarantees.ReplyHistoryPassage
import Harness.Proofs.ProcessHighDeliverLocated

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine (dword)
open Harness.Spec.Headline
open JobChannel.Startup (pcAt)
open JobChannel (replyMax)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def Guard (r : KernelRun) (a d wire needed : Nat) (accept : Bool) : Prop :=
  ∃ b c, a < b ∧ b < c ∧ c < d ∧
    serviceArrival r b ServiceSite.historyResult = true ∧
    (let s := (r.state (b+1)).cpu
     let room := (dword s 14).toNat
     wire + 1 + room = 4 * replyMax + History.providerEnd.length ∧
     (if accept then (dword s 0).toNat = needed ∧ needed ≤ room
      else dword s 0 = 0 ∧ room < needed)) ∧
    (r.state c).cpu.RIP = pcAt ServiceSite.historyBranch ∧
    serviceArrival r c (if accept then ServiceSite.historyAccept else ServiceSite.historyReject) = true

variable {r : KernelRun} {k n l j wire needed : Nat} {accept : Bool} {s a b : Slot.CPU}

theorem guard (run : HighMain.Run r k (k+n)) (walk : HighMain.JournalWalk)
    (step : HighMain.JournalStep) (p : Passage r k n l j s) (later : l < j)
    (source : s.RIP = pcAt 0x4af5) (start : CertWalk s a)
    (room : History.Machine.RoomTest a b wire needed accept) (last : b.RIP = pcAt 0x4aff) :
    JournalCut r (k+l) (k+n) ∨ ∃ m, j < m ∧ Passage r k n l m b ∧
      serviceArrival r (k+m-1) ServiceSite.deliverResume = true ∧
      Guard r (k+l-1) (k+m-1) wire needed accept := by
  obtain ⟨x,y,z,toX,atX,record,toY,atY,branch,atZ,tail⟩ := room
  rcases p.arrive run walk (start.join toX) atX (by decide) (by rw [source]; decide) with
    cut | ⟨u,ju,first,hit⟩
  · exact .inl cut
  rcases first.arrive run walk toY atY (by decide) (by rw [atX]; decide) with
    cut | ⟨v,uv,second,_⟩
  · exact .inl cut
  rcases second.step run step branch atZ (by split <;> decide) with
    cut | ⟨w,vw,third,chosen,src⟩
  · exact .inl cut
  rcases third.arrive run walk tail last (by decide) (by rw [atZ]; split <;> decide) with
    cut | ⟨m,wm,final,back⟩
  · exact .inl cut
  refine .inr ⟨m,by omega,final,back,k+u-1,k+w-1,by omega,by omega,by omega,
    hit,?_,src.trans atY,chosen⟩
  have ax : dword (r.state (k+u)).cpu 0 = dword x 0 :=
    congrArg (fun word : BitVec 64 => word.setWidth 32) (first.visit.agree.regs.gpr ⟨0,by decide⟩).symm
  have roomReg : dword (r.state (k+u)).cpu 14 = dword x 14 :=
    congrArg (fun word : BitVec 64 => word.setWidth 32) (first.visit.agree.regs.gpr ⟨14,by decide⟩).symm
  dsimp only
  rw [show k+u-1+1 = k+u by omega,roomReg,ax]
  exact record

end Harness.Proofs.ReplyHistory
