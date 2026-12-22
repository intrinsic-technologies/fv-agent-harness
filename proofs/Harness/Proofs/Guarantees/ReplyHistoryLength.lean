import Harness.Proofs.Guarantees.ReplyHistoryDecision
import Harness.Proofs.HighMainReplySpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine (dword)
open Harness.Spec.Headline
open JobChannel.Startup (pcAt)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n l j wire needed : Nat} {accept : Bool} {enabled : Prop}
  {s a b x y u : Slot.CPU} {batch : Bytes}

private theorem returnTick (run : HighMain.Run r k (k+n)) (walk : HighMain.JournalWalk)
    (step : HighMain.JournalStep) (p : Passage r k n l j s) (later : l < j)
    (source : s.RIP = pcAt 0x4af5) (start : CertWalk s a) (inside : CertWalk a b)
    (room : enabled → History.Machine.RoomTest a b wire needed accept)
    (last : b.RIP = pcAt 0x4aff) :
    JournalCut r (k+l) (k+n) ∨ ∃ m, j < m ∧ Passage r k n l m b ∧
      serviceArrival r (k+m-1) ServiceSite.deliverResume = true ∧
      (enabled → Guard r (k+l-1) (k+m-1) wire needed accept) := by
  by_cases hit : enabled
  · rcases guard run walk step p later source start (room hit) last with
      cut | ⟨m,jm,visit,arrival,measured⟩
    · exact .inl cut
    · exact .inr ⟨m,jm,visit,arrival,fun _ => measured⟩
  rcases p.arrive run walk (start.join inside) last (by decide) (by rw [source]; decide) with
    cut | ⟨m,jm,visit,arrival⟩
  · exact .inl cut
  · exact .inr ⟨m,jm,visit,arrival,fun ok => False.elim (hit ok)⟩

theorem lengthTest (run : HighMain.Run r k (k+n)) (walk : HighMain.JournalWalk)
    (step : HighMain.JournalStep) (p : Passage r k n l j s) (later : l < j)
    (source : s.RIP = pcAt 0x4af5) (start : CertWalk s a) (inside : CertWalk a b)
    (room : enabled → History.Machine.RoomTest a b wire needed (!batch.isEmpty))
    (last : b.RIP = pcAt 0x4aff) (length : (dword b 2).toNat = batch.length)
    (test : CertStep b x) (atTest : x.RIP = pcAt 0x4b01) (branch : CertStep x y)
    (atBranch : y.RIP = pcAt (if batch = [] then 0x4bf6 else 0x4b07))
    (tail : CertWalk y u) (safe : JournalTarget u.RIP) :
    JournalCut r (k+l) (k+n) ∨ ∃ m, j < m ∧ Passage r k n l m u ∧
      (enabled → Decision r (k+l-1) (k+m) wire needed (!batch.isEmpty)) := by
  rcases returnTick run walk step p later source start inside room last with
    cut | ⟨d,jd,back,arrived,observed⟩
  · exact .inl cut
  rcases back.step run step test atTest (by decide) with cut | ⟨e,de,flags,_,_⟩
  · exact .inl cut
  rcases flags.step run step branch atBranch (by split <;> decide) with
    cut | ⟨f,ef,path,jump,fromTest⟩
  · exact .inl cut
  rcases path.walk run walk tail safe with cut | ⟨m,fm,out,_,_⟩
  · exact .inl cut
  refine .inr ⟨m,by omega,out,fun hit =>
    ⟨k+d-1,k+f-1,by omega,by omega,observed hit,arrived,?_,fromTest.trans atTest,?_⟩⟩
  · have reg : dword (r.state (k+d)).cpu 2 = dword b 2 :=
      congrArg (fun word : BitVec 64 => word.setWidth 32) (back.visit.agree.regs.gpr ⟨2,by decide⟩).symm
    rw [show k+d-1+1 = k+d by omega,reg]
    have zero : dword b 2 = 0 ↔ batch = [] := by
      rw [← BitVec.toNat_inj,length]
      exact List.length_eq_zero_iff
    cases batch with
    | nil => exact zero.mpr rfl
    | cons => exact fun bad => List.cons_ne_nil _ _ (zero.mp bad)
  · intro empty
    have eq : batch = [] := by
      cases batch with
      | nil => rfl
      | cons => simp at empty
    rw [ite_eq_left eq] at jump
    exact jump

end Harness.Proofs.ReplyHistory
